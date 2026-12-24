"""The optimisation loop: propose, build, test, prove, measure, keep or reject."""
import hashlib
import json
from pathlib import Path

from . import build, codegen, elf, kernels, peephole, prove

METRICS = ("dynamic", "code_bytes", "memory_accesses")
PEEPHOLE_SIZE = 64      # largest program for one-instruction rewrites
ROUNDS = 6
COMPACT = 100           # code bytes, about the size of the compilers' small loops

FILTERS = {"fir5": ((1, 4, 6, 4, 1), 4, 16)}


def structured(name):
    """Deterministic generators: `(label, source of the idea, assembly or None)`."""
    out = []

    def propose(label, technique, make):
        try:
            text = make()
        except codegen.NoRegisters:
            text = None
        out.append((label, technique, text))
    if name in FILTERS:
        h, k, n = FILTERS[name]
        for mul in (False, True):
            tag = "_mul" if mul else ""
            propose(f"scalar{tag}", "full unrolling, load reuse, " +
                    ("multiplications" if mul else "strength reduction"),
                    lambda: codegen.scalar(name, h, k, n, mul))
            propose(f"packed{tag}", "two samples per word" + (", multiplications" if mul else ""),
                    lambda: codegen.packed(name, h, k, n, multiply=mul))
        propose("cascade", "binomial weights as repeated neighbour sums",
                lambda: codegen.cascade(name, h, k, n))
        propose("factored", "two samples per word, shared pair sums",
                lambda: codegen.packed(name, h, k, n, factor=True))
        propose("funnel", "two samples per word, shared pair sums, multiply-merged shift",
                lambda: codegen.packed(name, h, k, n, funnel=True))
    if name == "mean16":
        propose("scalar", "full unrolling", lambda: codegen.scalar_mean(name, 16, 4))
        propose("packed", "two samples per word, shift fold", lambda: codegen.packed_mean(name, 16, 4))
        propose("packed_mul", "two samples per word, multiply fold",
                lambda: codegen.packed_mean(name, 16, 4, "mul"))
    return out


def dominated(m, others):
    """Another entry is at least as good in every metric."""
    return any(all(o[k] <= m[k] for k in METRICS) for o in others)


class Search:
    def __init__(self, name, work, with_proofs=True, verdicts=None, log=print):
        self.kernel, self.name = kernels.KERNELS[name], name
        self.work = Path(work) / name
        self.with_proofs, self.verdicts, self.log = with_proofs, verdicts, log
        self.word = "verified" if with_proofs else "tested only"
        self.baselines, self.candidates, self.seen = [], [], {}
        self.work.mkdir(parents=True, exist_ok=True)

    def measure(self, path):
        image = elf.read(path)
        digest = hashlib.sha256(image.code).hexdigest()
        m, why = kernels.test(self.kernel, image)
        if m:
            m["memory_accesses"] = m["loads"] + m["stores"]
        return image, digest, m, why

    def prove(self, entries):
        """Attach verdicts to the entries that passed the tests.

        A recorded verdict counts only for the same program, by code digest."""
        todo = [e for e in entries if e["metrics"]]
        if self.verdicts is not None:
            for e in todo:
                e["proof"] = self.verdicts.get((self.name, e["id"], e["code_sha256"]), dict(verdict="NOT_RUN"))
        elif self.with_proofs:
            jobs = [(self.kernel, f"{self.name}_{e['id']}", e["_image"], e["metrics"]["dynamic"]) for e in todo]
            for e, v in zip(todo, prove.check_all(jobs)):
                e["proof"] = v
                self.log(prove.record(self.name, e["id"], e["code_sha256"], v))
        else:
            for e in todo:
                e["proof"] = dict(verdict="NOT_RUN")

    def usable(self, e):
        return e["metrics"] and e["proof"]["verdict"] == ("PROVED" if self.with_proofs else "NOT_RUN")

    def add_baselines(self):
        for compiler in build.COMPILERS:
            for level in build.LEVELS:
                path = self.work / f"{compiler}_{level}.elf"
                build.compile_c(build.ROOT / f"programs/{self.name}.c", self.name, path, compiler, ["-" + level])
                self.baselines.append(self.entry(f"{compiler}_{level}", path, compiler=compiler, level=level))
        self.prove(self.baselines)

    def entry(self, ident, path, **about):
        image, digest, m, why = self.measure(path)
        e = dict(id=ident, **about, elf_sha256=image.sha256, code_sha256=digest, metrics=m)
        if why:
            e["outcome"] = "failed tests"
            e["reason"] = why
        e["_image"], e["_path"] = image, path
        self.seen.setdefault(digest, ident)
        return e

    def propose(self, batch):
        """Build, test and prove `(id, generator, technique, parent, source text)` tuples."""
        fresh = []
        for ident, generator, technique, parent, text, suffix in batch:
            about = dict(generator=generator, technique=technique, parent=parent)
            if text is None:
                self.candidates.append(dict(id=ident, **about, metrics=None, outcome="not applicable"))
                continue
            source = self.work / f"{ident}{suffix}"
            source.write_text(text)
            path = self.work / f"{ident}.elf"
            try:
                if suffix == ".s":
                    build.assemble(source, self.name, path)
                else:
                    compiler, level = ident.rsplit("_", 2)[1:]
                    build.compile_c(source, self.name, path, compiler, ["-" + level])
                digest = hashlib.sha256(elf.read(path).code).hexdigest()
            except (RuntimeError, ValueError) as why:
                self.candidates.append(dict(id=ident, **about, metrics=None, outcome="failed to build",
                                            reason=str(why)[:300]))
                continue
            if digest in self.seen:
                self.candidates.append(dict(id=ident, **about, code_sha256=digest, metrics=None,
                                            outcome="duplicate", of=self.seen[digest]))
                continue
            e = self.entry(ident, path, **about)
            fresh.append(e)
            self.candidates.append(e)
        self.prove(fresh)
        for e in fresh:
            if e["metrics"] and not self.usable(e):
                e["outcome"] = "not proved"
        return [e for e in fresh if self.usable(e)]

    def keep(self, entries):
        """Update the Pareto front of verified programs."""
        for e in entries:
            m = e["metrics"]
            rivals = [f["metrics"] for f in self.front]
            if dominated(m, rivals):
                e["outcome"] = f"{self.word}, no improvement"
                continue
            e["outcome"] = f"{self.word}, kept"
            for f in self.front:
                if all(m[k] <= f["metrics"][k] for k in METRICS) and f in self.candidates:
                    f["outcome"] = f"{self.word}, superseded"
            self.front = [f for f in self.front
                          if not all(m[k] <= f["metrics"][k] for k in METRICS)] + [e]

    def run(self):
        self.add_baselines()
        self.front = []
        for b in self.baselines:
            if not b["metrics"]:
                raise RuntimeError(f"baseline {b['id']} fails the tests: {b}")
            if not dominated(b["metrics"], [f["metrics"] for f in self.front]):
                self.front = [f for f in self.front if not dominated(f["metrics"], [b["metrics"]])] + [b]
        self.keep(self.propose([(i, "structured", t, None, s, ".s") for i, t, s in structured(self.name)]))
        external = sorted((build.ROOT / "candidates").glob(f"{self.name}_*"))
        batch = []
        for f in external:
            ident, first = f.stem[len(self.name) + 1:], f.read_text().splitlines()[0]
            technique = first.strip("/*# ")
            if f.suffix == ".s":
                batch.append((ident, "external", technique, None, f.read_text(), ".s"))
            else:
                batch += [(f"{ident}_{c}_{o}", "external source, recompiled", technique, None, f.read_text(), ".c")
                          for c in build.COMPILERS for o in build.LEVELS[1:]]
        self.keep(self.propose(batch))
        expanded = set()
        for r in range(ROUNDS):
            pool = self.front + ([b for b in self.baselines if b["level"] != "O0"] if r == 0 else [])
            parents = list({f["code_sha256"]: f for f in pool if f["id"] not in expanded
                            and f["metrics"]["static"] <= PEEPHOLE_SIZE}.values())
            if not parents:
                break
            batch = []
            for p in parents:
                expanded.add(p["id"])
                for j, (what, code) in enumerate(peephole.neighbours(peephole.lift(p["_image"]))):
                    batch.append((f"{p['id']}_p{j}", "peephole", what, p["id"],
                                  peephole.assembly(self.name, code), ".s"))
            self.log(f"{self.name}: round {r + 1}, {len(batch)} rewrites of {len(parents)} programs")
            self.keep(self.propose(batch))
        return self

    def origins(self, limit=None):
        """Fewest instructions of a proved program for each way to obtain it.

        `source` is the compiler applied to rewritten C. `machine` is code that no
        compiler produced. The difference between them is the gain below C."""
        by, best = {e["id"]: e for e in self.baselines + self.candidates}, {}
        for e in self.baselines + self.candidates:
            program = by[e["of"]] if "of" in e else e
            if not program["metrics"] or not self.usable(program):
                continue
            if limit and program["metrics"]["code_bytes"] > limit:
                continue
            kind = "plain" if "compiler" in e else "source" if "recompiled" in e["generator"] else "machine"
            if kind not in best or program["metrics"]["dynamic"] < best[kind]["dynamic"]:
                best[kind] = dict(id=e["id"], **{k: program["metrics"][k] for k in METRICS})
        return best

    def report(self):
        clean = lambda e: {k: v for k, v in e.items() if not k.startswith("_")}
        outcomes = {}
        for c in self.candidates:
            outcomes[c["outcome"]] = outcomes.get(c["outcome"], 0) + 1
        return dict(kernel=self.name, title=self.kernel.title, contract=f"VerifiedOpt.{self.kernel.module}.Implements",
                    tools=build.versions(), baselines=[clean(b) for b in self.baselines],
                    candidates=[clean(c) for c in self.candidates],
                    summary=dict(candidates=len(self.candidates), outcomes=dict(sorted(outcomes.items()))),
                    origins=dict(fastest=self.origins(), compact=self.origins(COMPACT)),
                    front=[f["id"] for f in sorted(self.front, key=lambda f: f["metrics"]["dynamic"])])

    def save(self, path):
        path = Path(path)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(self.report(), indent=1) + "\n")
