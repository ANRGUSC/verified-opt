"""RV32IM decoder and counting emulator.

Both are untrusted. The Lean decoder and semantics decide what a program does.
This emulator discards wrong candidates quickly and counts instructions.
"""
from dataclasses import dataclass, field

M = 0xFFFFFFFF
LOADS = {"lb": 1, "lh": 2, "lw": 4, "lbu": 1, "lhu": 2}
STORES = {"sb": 1, "sh": 2, "sw": 4}
BRANCHES = ("beq", "bne", "blt", "bge", "bltu", "bgeu")
CALLEE_SAVED = (2, 3, 4, 8, 9, *range(18, 28))


def sext(x, bits):
    x &= (1 << bits) - 1
    return x - (1 << bits) if x >> (bits - 1) else x


def decode(w):
    """Return `(name, args)` with the argument order of the Lean `Instr` type."""
    opcode, rd, f3, a, b, f7 = w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25
    imm = sext(w >> 20, 12)
    if opcode in (0x37, 0x17):
        return ("lui" if opcode == 0x37 else "auipc", (rd, w >> 12))
    if opcode == 0x6F:
        x = (w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1
        return ("jal", (rd, sext(x, 21)))
    if opcode == 0x67 and f3 == 0:
        return ("jalr", (rd, a, imm))
    if opcode == 0x63 and f3 not in (2, 3):
        x = (w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1
        return ({0: "beq", 1: "bne", 4: "blt", 5: "bge", 6: "bltu", 7: "bgeu"}[f3], (a, b, sext(x, 13)))
    if opcode == 0x03 and f3 in (0, 1, 2, 4, 5):
        return ({0: "lb", 1: "lh", 2: "lw", 4: "lbu", 5: "lhu"}[f3], (rd, a, imm))
    if opcode == 0x23 and f3 < 3:
        return (("sb", "sh", "sw")[f3], (a, b, sext((w >> 25) << 5 | rd, 12)))
    if opcode == 0x13:
        if f3 == 1 and f7 == 0:
            return ("slli", (rd, a, b))
        if f3 == 5 and f7 in (0, 32):
            return ("srai" if f7 else "srli", (rd, a, b))
        if f3 not in (1, 5):
            return ({0: "addi", 2: "slti", 3: "sltiu", 4: "xori", 6: "ori", 7: "andi"}[f3], (rd, a, imm))
    if opcode == 0x33:
        table = {1: ("mul", "mulh", "mulhsu", "mulhu", "div", "divu", "rem", "remu"),
                 0: ("add", "sll", "slt", "sltu", "xor", "srl", "or", "and"),
                 32: ("sub", None, None, None, None, "sra", None, None)}
        name = table.get(f7, (None,) * 8)[f3]
        if name:
            return (name, (rd, a, b))
    raise ValueError(f"unsupported instruction word {w:#010x}")


class Fault(Exception):
    """The program left the supported behaviour."""


@dataclass
class Counts:
    instructions: int = 0
    loads: int = 0
    stores: int = 0
    trace: list = field(default_factory=list)


def _div(a, b, signed, rem):
    if b == 0:
        return a if rem else M
    if signed:
        a, b = sext(a, 32), sext(b, 32)
    q = abs(a) // abs(b)
    q = -q if (a < 0) != (b < 0) else q
    return (a - q * b if rem else q) & M


def execute(image, regs, memory, ra=0x40000000, limit=100000):
    """Run until a return to `ra`. `memory` is a bytearray that starts at 0."""
    x = [v & M for v in regs]
    x[0], x[1] = 0, ra
    ops = [decode(w) for w in image.words]
    pc, n = image.entry, Counts()
    while pc != ra:
        i = (pc - image.base) >> 2
        if pc & 3 or not 0 <= i < len(ops) or n.instructions >= limit:
            raise Fault(f"pc {pc:#x} after {n.instructions} instructions")
        n.instructions += 1
        op, (d, a, *rest) = ops[i][0], ops[i][1] if len(ops[i][1]) == 3 else (*ops[i][1], 0)
        c, nxt, v = rest[0] if rest else 0, pc + 4, None
        if op in LOADS or op in STORES:
            size = LOADS.get(op) or STORES[op]
            base, off = (a, c) if op in LOADS else (d, c)
            at = (x[base] + off) & M
            if at % size or at + size > len(memory):
                raise Fault(f"access of {size} bytes at {at:#x}")
            if op in LOADS:
                n.loads += 1
                v = int.from_bytes(memory[at:at + size], "little")
                v = sext(v, 8 * size) & M if op in ("lb", "lh") else v
            else:
                n.stores += 1
                memory[at:at + size] = (x[a] & ((1 << 8 * size) - 1)).to_bytes(size, "little")
        elif op in BRANCHES:
            p, q = x[d], x[a]
            if op in ("blt", "bge"):
                p, q = sext(p, 32), sext(q, 32)
            if {"beq": p == q, "bne": p != q, "blt": p < q, "bge": p >= q, "bltu": p < q, "bgeu": p >= q}[op]:
                nxt = (pc + c) & M
        elif op in ("lui", "auipc"):
            v = (a << 12) + (pc if op == "auipc" else 0)
        elif op == "jal":
            v, nxt = pc + 4, (pc + a) & M
        elif op == "jalr":
            v, nxt = pc + 4, (x[a] + c) & M & ~1
        else:
            p = x[a]
            immediate = op.endswith("i") or op == "sltiu"
            q = c & M if immediate else x[c]
            name = {"sltiu": "sltu"}.get(op, op[:-1] if immediate else op)
            if name in ("div", "divu", "rem", "remu"):
                v = _div(p, q, not name.endswith("u"), name.startswith("rem"))
            elif name.startswith("mulh"):
                v = (p if name == "mulhu" else sext(p, 32)) * (sext(q, 32) if name == "mulh" else q) >> 32
            else:
                v = {"add": lambda: p + q, "sub": lambda: p - q, "mul": lambda: p * q,
                     "and": lambda: p & q, "or": lambda: p | q, "xor": lambda: p ^ q,
                     "sll": lambda: p << (q & 31), "srl": lambda: p >> (q & 31),
                     "sra": lambda: sext(p, 32) >> (q & 31), "sltu": lambda: int(p < q),
                     "slt": lambda: int(sext(p, 32) < sext(q, 32))}[name]()
        if v is not None and d:
            x[d] = v & M
        pc = nxt
    return x, n
