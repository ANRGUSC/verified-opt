"""Guess the plan of a function with one counted loop. Lean checks the guess."""
from dataclasses import dataclass

from . import peephole, rv32


@dataclass(frozen=True)
class Plan:
    u: int          # outputs per iteration
    head: int       # address of the first loop instruction
    back: int       # address of the backward branch
    pre: int        # instructions before the loop
    body: int       # instructions in the loop, without the branch
    post: int       # instructions after the loop
    live: tuple     # registers read at the head before they are written

    def lean(self):
        return (f"{{ u := {self.u}, head := {self.head:#x}, back := {self.back:#x}, pre := {self.pre}, "
                f"body := {self.body}, post := {self.post}, live := {list(self.live)} }}")

    @property
    def cost(self):
        return f"fun N => {self.pre + self.post} + {self.body + 1} * (N / {self.u})"

    def steps(self, n):
        return self.pre + self.post + (self.body + 1) * (n // self.u)


def upward_exposed(code):
    """Registers that straight-line code reads before writing."""
    written, out = {0}, []
    for op, args in code:
        d, sources = peephole.fields(op, args)
        out += [args[k] for k in sources if args[k] not in written and args[k] not in out]
        written.add(d)
    return out


def infer(image, dynamic, n, u=None):
    """`dynamic` instructions were counted for `n` outputs. A known `u` replaces the count."""
    code = peephole.lift(image)
    jumps = [(i, args[-1]) for i, (op, args) in enumerate(code) if op in rv32.BRANCHES or op == "jal"]
    if len(jumps) != 1 or code[jumps[0][0]][0] != "bne" or jumps[0][1] > jumps[0][0]:
        return None
    back, head = jumps[0]
    body, post = back - head, len(code) - back - 1
    if u is None:
        rounds, rest = divmod(dynamic - head - post, body + 1)
        if rest or not rounds or n % rounds:
            return None
        u = n // rounds
    live = upward_exposed(code[head:back + 1])
    live += [r for r in upward_exposed(code[back + 1:]) if r not in live]
    kept = (1, *rv32.CALLEE_SAVED)
    return Plan(u, image.base + 4 * head, image.base + 4 * back, head, body, post,
                tuple(sorted(r for r in live if r not in kept)))
