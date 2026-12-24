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
    setup: Callable      # rng, profile -> (registers, input ranges, output ranges, oracle)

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
            "edges": lambda i: rng.choice((0, 1, 15, 16, 4080, 4094, 4095))}[profile]
    return [pick(i) for i in range(n)]


PROFILES = ("random", "zero", "max", "even", "odd", "edges")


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


def block_fir(name, module, title, h, k, n):
    def setup(rng, profile, regs, memory):
        size = n + len(h) - 1
        p, q = 4 * rng.randrange(1, 64), 1024 + 4 * rng.randrange(64)
        if rng.random() < .5:
            p, q = q, p
        xs = samples(rng, profile, size)
        fill(memory, p, xs)
        regs[10], regs[11] = p, q
        want = [fir(h, k, xs, i) for i in range(n)]
        return [(q, 2 * n)], lambda x, m: halves(m, q, n) == want
    return Kernel(name, module, title, setup)


KERNELS = {k.name: k for k in (
    Kernel("mean2", "Mean2", "33-bit mean of two words", _mean2),
    Kernel("mean16", "Mean16", "mean of 16 samples of 12 bits", _mean16),
    block_fir("fir5", "Fir5", "5-tap binomial filter, 16 outputs", (1, 4, 6, 4, 1), 4, 16),
)}


def test(kernel, image, rounds=60, seed=0):
    """Return `(counts, None)` or `(None, reason)`. The counts are the largest seen."""
    rng, worst, varies = random.Random(seed), None, False
    for i in range(rounds):
        try:
            c = kernel.check(image, rng, PROFILES[i % len(PROFILES)])
        except (rv32.Fault, ValueError) as why:
            return None, str(why)
        varies |= worst is not None and c.instructions != worst.instructions
        if worst is None or c.instructions > worst.instructions:
            worst = c
    return dict(static=len(image.words), code_bytes=len(image.code), dynamic=worst.instructions,
                loads=worst.loads, stores=worst.stores, input_dependent=varies), None
