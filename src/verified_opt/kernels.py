"""Kernels: the C source, the Lean contract and an executable test oracle."""
from dataclasses import dataclass
import random
from typing import Callable

from . import rv32

MEMORY = 4096
STACK = 256


@dataclass(frozen=True)
class Kernel:
    name: str
    module: str          # Lean namespace with `Implements` and `prove`
    title: str
    setup: Callable      # fills registers and memory, returns (output ranges, oracle)
    length: int = 0      # block length used for measurements, if the kernel has one

    def check(self, image, rng, profile="random", limit=100000):
        """Run one test. Return the counts, or raise `rv32.Fault` on a wrong result."""
        memory = bytearray(rng.randbytes(MEMORY))
        regs = [rng.getrandbits(32) for _ in range(32)]
        regs[2] = MEMORY - 16 * rng.randrange(8)
        outputs, oracle = self.setup(rng, profile, regs, memory)
        before = bytes(memory)
        after, counts = rv32.execute(image, regs, memory, limit=limit)
        if any(after[r] != regs[r] for r in rv32.CALLEE_SAVED):
            raise rv32.Fault("a callee-saved register changed")
        writable = [*outputs, (regs[2] - STACK, STACK)]
        for i in range(MEMORY):
            if memory[i] != before[i] and not any(p <= i < p + n for p, n in writable):
                raise rv32.Fault(f"byte {i:#x} outside the outputs changed")
        if not oracle(after, memory):
            raise rv32.Fault("wrong result")
        return counts


def halves(memory, p, n):
    return [int.from_bytes(memory[p + 2*i:p + 2*i + 2], "little") for i in range(n)]


def samples(rng, profile, n):
    """12-bit samples. The extremes provoke carries between packed lanes."""
    pick = {"random": lambda i: rng.randrange(4096), "zero": lambda i: 0, "max": lambda i: 4095,
            "even": lambda i: 4095 * (i % 2), "odd": lambda i: 4095 * (1 - i % 2),
            "edges": lambda i: rng.choice((0, 1, 15, 16, 4080, 4094, 4095)),
            MEASURE: lambda i: rng.randrange(4096)}[profile]
    return [pick(i) for i in range(n)]


PROFILES = ("random", "zero", "max", "even", "odd", "edges")
MEASURE = "measure"


def fill(memory, p, xs):
    for i, x in enumerate(xs):
        memory[p + 2*i:p + 2*i + 2] = x.to_bytes(2, "little")


def fir(h, k, xs, n):
    return sum(c * xs[n + i] for i, c in enumerate(h)) >> k


def _mean2(rng, profile, regs, memory):
    a, b = {"zero": (0, 0), "max": (rv32.M, rv32.M), "even": (rv32.M, 1), "odd": (1, rv32.M)}.get(
        profile, (rng.getrandbits(32), rng.getrandbits(32)))
    regs[10], regs[11] = a, b
    return [], lambda x, m: x[10] == (a + b) // 2


def _mean16(rng, profile, regs, memory):
    p = 4 * rng.randrange(1, 64)
    xs = samples(rng, profile, 16)
    fill(memory, p, xs)
    regs[10] = p
    return [], lambda x, m: x[10] == sum(xs) // 16


def block_fir(name, module, title, h, k, n=None, length=0):
    """A filter with `n` outputs, or with a block length in a2 if `n` is `None`."""
    def setup(rng, profile, regs, memory):
        outputs = n or (length if profile == MEASURE else 4 * rng.randrange(1, 17))
        size = outputs + len(h) - 1
        p, q = 4 * rng.randrange(1, 64), 1024 + 4 * rng.randrange(64)
        if rng.random() < .5:
            p, q = q, p
        xs = samples(rng, profile, size)
        fill(memory, p, xs)
        regs[10], regs[11] = p, q
        if n is None:
            regs[12] = outputs
        want = [fir(h, k, xs, i) for i in range(outputs)]
        return [(q, 2 * outputs)], lambda x, m: halves(m, q, outputs) == want
    return Kernel(name, module, title, setup, length)


KERNELS = {k.name: k for k in (
    Kernel("mean2", "Mean2", "33-bit mean of two words", _mean2),
    Kernel("mean16", "Mean16", "mean of 16 samples of 12 bits", _mean16),
    block_fir("fir5", "Fir5", "5-tap binomial filter, 16 outputs", (1, 4, 6, 4, 1), 4, 16),
    block_fir("firn", "FirnBinomial", "5-tap binomial filter, any multiple of 4 outputs, measured at 64",
              (1, 4, 6, 4, 1), 4, length=64),
)}


def test(kernel, image, rounds=60, seed=0):
    """Return `(metrics, None)` or `(None, reason)`."""
    rng, seen = random.Random(seed), set()
    try:
        for i in range(rounds):
            c = kernel.check(image, rng, PROFILES[i % len(PROFILES)])
            seen.add(c.instructions)
        c = kernel.check(image, rng, MEASURE)
    except (rv32.Fault, ValueError) as why:
        return None, str(why)
    if not kernel.length and len(seen) > 1:
        return None, "the instruction count depends on the input"
    return dict(static=len(image.words), code_bytes=len(image.code), dynamic=c.instructions,
                loads=c.loads, stores=c.stores), None
