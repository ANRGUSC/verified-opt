"""Command line: `verified-opt <command>`."""
import argparse
import json
from pathlib import Path
import shutil
import sys

from . import build, elf, kernels, lean, loops, peephole, prove, search

RESULTS, ARTIFACTS, MODULES = (build.ROOT / p for p in ("results", "artifacts", "Binaries"))


def shipped():
    """`(kernel, id, ELF path)` for every committed binary."""
    for name in kernels.KERNELS:
        for path in sorted((ARTIFACTS / name).glob("*.elf")):
            yield kernels.KERNELS[name], path.stem, path


def table(report):
    keys = ("dynamic", "static", "code_bytes", "loads", "stores")
    rows = [(b["id"], "compiler", b) for b in report["baselines"]]
    rows += [(c["id"], c["generator"], c) for c in report["candidates"] if c["id"] in report["front"]]
    print(f"{report['kernel']}: {report['title']}\n  {'program':<16}{'origin':<28}" + "".join(f"{k:>12}" for k in keys) + "  proof")
    for ident, origin, e in sorted(rows, key=lambda r: r[2]["metrics"]["dynamic"]):
        print(f"  {ident:<16}{origin:<28}" + "".join(f"{e['metrics'][k]:>12}" for k in keys) + f"  {e['proof']['verdict']}")
    for size, best in report["origins"].items():
        print(f"  {size}: " + ", ".join(f"{k} {v['dynamic']} ({v['id']}, {v['code_bytes']} bytes)" for k, v in best.items()))
    print("  candidates:", report["summary"]["candidates"], report["summary"]["outcomes"], "\n")


def optimize(args):
    verdicts = prove.recorded(args.verdicts) if args.verdicts else None
    for name in args.kernel or kernels.KERNELS:
        s = search.Search(name, args.work, with_proofs=not args.no_proofs, verdicts=verdicts).run()
        s.save(args.output / f"{name}.json")
        table(s.report())
        if args.ship:
            folder = ARTIFACTS / name
            shutil.rmtree(folder, ignore_errors=True)
            folder.mkdir(parents=True)
            verified = [e for e in s.baselines + s.candidates if s.usable(e)
                        and (e.get("generator") != "peephole" or e in s.front)]
            for e in verified:
                shutil.copy(e["_path"], folder / f"{e['id']}.elf")


def emit(args):
    """Write `Binaries/*.lean` and `artifacts/SHA256SUMS`, or check that they are current."""
    files, sums = {}, []
    for kernel, ident, path in shipped():
        image = elf.read(path)
        m, why = kernels.test(kernel, image)
        if not m:
            sys.exit(f"{path}: {why}")
        name = f"{kernel.name}_{ident}"
        files[MODULES / f"{name}.lean"] = lean.module(kernel, name, image, m["dynamic"])
        sums.append(f"{image.sha256}  {path.relative_to(ARTIFACTS)}\n")
    files[ARTIFACTS / "SHA256SUMS"] = "".join(sums)
    extra = set(MODULES.glob("*.lean")) - set(files)
    if args.check:
        stale = [str(f.relative_to(build.ROOT)) for f, text in files.items() if not f.exists() or f.read_text() != text]
        if stale or extra:
            sys.exit(f"stale: {stale}, unexpected: {sorted(map(str, extra))}")
        print(f"{len(sums)} binaries match their digests and Lean modules")
        return
    for f in extra:
        f.unlink()
    MODULES.mkdir(exist_ok=True)
    for f, text in files.items():
        f.write_text(text)
    print(f"wrote {len(sums)} modules")


def verify(args):
    """Check every committed binary with Lean and audit the axioms."""
    jobs = []
    for kernel, ident, path in shipped():
        image = elf.read(path)
        m, why = kernels.test(kernel, image)
        if not m:
            sys.exit(f"{path}: {why}")
        jobs.append((kernel, f"{kernel.name}_{ident}", image, m["dynamic"]))
    verdicts = prove.check_all(jobs)
    out = [dict(theorem=f"Binaries.{j[1]}.correct", statement=f"VerifiedOpt.{j[0].module}.Implements Binaries.{j[1]}.image {lean.theorem(j[0], j[2], j[3])[0]}",
                elf_sha256=j[2].sha256, **v) for j, v in zip(jobs, verdicts)]
    for o in out:
        print(f"{o['verdict']:<16}{o.get('seconds', 0):>7}s  {o['theorem']}")
        if o["verdict"] != "PROVED":
            print(o.get("message", ""))
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(out, indent=1) + "\n")
    if any(o["verdict"] != "PROVED" for o in out):
        sys.exit(1)


def controls(args):
    """Mutate verified programs. Lean must refuse every mutant that fails a test."""
    jobs = []
    args.work.mkdir(parents=True, exist_ok=True)
    for name, ident in (("mean2", "carryless"), ("mean16", "loop"), ("fir5", "loop"), ("firn", "loop")):
        kernel, image = kernels.KERNELS[name], elf.read(ARTIFACTS / name / f"{ident}.elf")
        steps = kernels.test(kernel, image)[0]["dynamic"]
        plan = loops.infer(image, steps, kernel.length) if kernel.length else None
        for i, (what, code) in enumerate(peephole.neighbours(peephole.lift(image))):
            source, path = args.work / f"{name}_m{i}.s", args.work / f"{name}_m{i}.elf"
            source.write_text(peephole.assembly(name, code))
            build.assemble(source, name, path)
            mutant = elf.read(path)
            if kernels.test(kernel, mutant)[0] is None:
                jobs.append((kernel, f"{name}_m{i}", mutant, steps, plan and plan.u))
    count = {}
    for job, v in zip(jobs, prove.check_all(jobs)):
        count[v["verdict"]] = count.get(v["verdict"], 0) + 1
        if v["verdict"] not in ("CHECKER_REFUSED", "NO_LOOP_PLAN"):
            print(job[1], v)
    print(f"{len(jobs)} wrong mutants: {count}")
    if not count.get("CHECKER_REFUSED") or set(count) - {"CHECKER_REFUSED", "NO_LOOP_PLAN"}:
        sys.exit("a wrong program was accepted, or Lean did not run")


def facts(report):
    """The part of a report that does not depend on Lean or on timing."""
    keep = ("id", "elf_sha256", "code_sha256", "metrics", "of", "reason")
    return {e["id"]: {k: e.get(k) for k in keep} for e in report["baselines"] + report["candidates"]}


def reproduce(args):
    """Rebuild everything, repeat the search without proofs and compare with `results/`."""
    for path in sorted(RESULTS.glob("*.json")):
        old = json.loads(path.read_text())
        new = search.Search(old["kernel"], args.work, with_proofs=False).run().report()
        if old["tools"] != new["tools"]:
            print(f"compiler versions differ: {old['tools']} and {new['tools']}")
        a, b = facts(old), facts(new)
        differ = [k for k in a.keys() | b.keys() if a.get(k) != b.get(k)]
        if differ:
            sys.exit(f"{path.name}: {len(differ)} entries differ, for example {sorted(differ)[:5]}")
        print(f"{path.name}: {len(a)} entries reproduced")


def report(args):
    for path in sorted(args.results.glob("*.json")):
        table(json.loads(path.read_text()))


def main(argv=None):
    p = argparse.ArgumentParser(prog="verified-opt", description=__doc__)
    commands = p.add_subparsers(required=True)
    q = commands.add_parser("optimize", help="run the search loop")
    q.add_argument("kernel", nargs="*")
    q.add_argument("--no-proofs", action="store_true", help="only build, test and measure")
    q.add_argument("--verdicts", type=Path, help="take Lean verdicts from the log of an earlier run")
    q.add_argument("--work", type=Path, default=build.ROOT / "build/search")
    q.add_argument("--output", type=Path, default=RESULTS)
    q.add_argument("--ship", action="store_true", help="copy verified programs to artifacts/")
    q.set_defaults(run=optimize)
    q = commands.add_parser("emit", help="write a Lean module for every committed binary")
    q.add_argument("--check", action="store_true")
    q.set_defaults(run=emit)
    q = commands.add_parser("verify", help="prove every committed binary")
    q.add_argument("--output", type=Path)
    q.set_defaults(run=verify)
    q = commands.add_parser("controls", help="check that Lean refuses wrong mutants of verified programs")
    q.add_argument("--work", type=Path, default=build.ROOT / "build/controls")
    q.set_defaults(run=controls)
    q = commands.add_parser("reproduce", help="repeat the recorded search and compare")
    q.add_argument("--work", type=Path, default=build.ROOT / "build/reproduce")
    q.set_defaults(run=reproduce)
    q = commands.add_parser("report", help="print the recorded results")
    q.add_argument("--results", type=Path, default=RESULTS)
    q.set_defaults(run=report)
    args = p.parse_args(argv)
    args.run(args)


if __name__ == "__main__":
    main()
