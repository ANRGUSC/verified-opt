"""Ask Lean about candidate binaries."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from . import build, lean

AUDIT = """
open Lean in
run_meta do
  let axs ← collectAxioms ``Binaries.{name}.correct
  unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "unexpected axioms: {{axs}}"
"""


def available():
    return shutil.which("lake") is not None


def check(kernel, name, image, steps, u=None, timeout=600):
    """Return the verdict for one binary. `PROVED` needs a clean kernel check of
    the final theorem and an audit of its axioms."""
    if lean.theorem(kernel, image, steps, u) is None:
        return dict(verdict="NO_LOOP_PLAN", message="not a single counted loop that ends in bne")
    text = "import Lean\n" + lean.module(kernel, name, image, steps, u) + AUDIT.format(name=name)
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / f"{name}.lean"
        path.write_text(text)
        begin = time.perf_counter()
        try:
            r = subprocess.run(["lake", "env", "lean", str(path)], cwd=build.ROOT,
                               capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return dict(verdict="TIMEOUT", seconds=timeout)
    seconds = round(time.perf_counter() - begin, 2)
    output = r.stdout + r.stderr
    if r.returncode == 0 and "sorry" not in output:
        return dict(verdict="PROVED", seconds=seconds)
    # The kernel could not confirm `accepts ... = true`. It words this in two ways.
    refused = any(m in output for m in ("evaluated to", "is false", "(kernel) application type mismatch"))
    return dict(verdict="CHECKER_REFUSED" if refused else "LEAN_ERROR", seconds=seconds,
                message=output.replace(d, "")[:600])


def check_all(jobs):
    """`jobs` is a list of `check` argument tuples. Results keep their order."""
    if not available():
        return [dict(verdict="NOT_RUN") for _ in jobs]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return list(pool.map(lambda j: check(*j), jobs))


def record(kernel, ident, digest, verdict):
    """One log line per verdict, so that a CI log is enough to rebuild the results."""
    return "VERDICT " + json.dumps([kernel, ident, digest, verdict])


def recorded(path):
    out = {}
    for line in Path(path).read_text().splitlines():
        if line.startswith("VERDICT "):
            kernel, ident, digest, verdict = json.loads(line[8:])
            out[kernel, ident, digest] = verdict
    return out
