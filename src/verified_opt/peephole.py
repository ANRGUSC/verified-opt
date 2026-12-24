"""Local rewrites of machine code: deletion, bypass and register reuse.

Each rewrite is a guess. The emulator discards most of them and Lean decides
about the rest, so no dataflow analysis is needed for soundness.
"""
from . import rv32

ABI = ["zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", *(f"a{i}" for i in range(8)),
       *(f"s{i}" for i in range(2, 12)), "t3", "t4", "t5", "t6"]


def lift(image):
    """Instructions with branch targets as instruction indices."""
    out = []
    for i, w in enumerate(image.words):
        op, args = rv32.decode(w)
        if op in rv32.BRANCHES or op == "jal":
            args = (*args[:-1], i + args[-1] // 4)
        out.append((op, tuple(args)))
    return out


def assembly(name, code):
    targets = {args[-1] for op, args in code if op in rv32.BRANCHES or op == "jal"}
    lines = [f"  .globl {name}", f"{name}:"]
    for i, (op, args) in enumerate(code):
        if i in targets:
            lines.append(f"L{i}:")
        r = [ABI[a] for a in args[:-1]] if args else []
        if op in rv32.BRANCHES:
            text = f"{op} {r[0]}, {r[1]}, L{args[-1]}"
        elif op == "jal":
            text = f"jal {r[0]}, L{args[-1]}"
        elif op in rv32.LOADS or op == "jalr":
            text = f"{op} {r[0]}, {args[2]}({r[1]})"
        elif op in rv32.STORES:
            text = f"{op} {r[1]}, {args[2]}({r[0]})"
        elif op in ("lui", "auipc"):
            text = f"{op} {r[0]}, {args[1]:#x}"
        elif op.endswith("i") or op == "sltiu":
            text = f"{op} {r[0]}, {r[1]}, {args[2]}"
        else:
            text = f"{op} {r[0]}, {r[1]}, {ABI[args[2]]}"
        lines.append("  " + text)
    return "\n".join([*lines, ""])


def fields(op, args):
    """Destination register or `None`, and the positions of the source registers."""
    if op in rv32.BRANCHES or op in rv32.STORES:
        return None, (0, 1)
    if op in ("lui", "auipc", "jal"):
        return args[0], ()
    if op in rv32.LOADS or op == "jalr" or op.endswith("i") or op == "sltiu":
        return args[0], (1,)
    return args[0], (1, 2)


def remove(code, i):
    """Delete instruction `i`. Branches to it now reach its successor."""
    out = []
    for j, (op, args) in enumerate(code):
        if j != i:
            if op in rv32.BRANCHES or op == "jal":
                args = (*args[:-1], args[-1] - (args[-1] > i))
            out.append((op, args))
    return out


def rename(code, i, old, new):
    """Read `new` instead of `old` after `i`, until `old` is written again."""
    out = list(code)
    for j in range(i + 1, len(out)):
        op, args = out[j]
        d, sources = fields(op, args)
        out[j] = (op, tuple(new if k in sources and a == old else a for k, a in enumerate(args)))
        if d == old:
            break
    return out


def retarget(code, i, new):
    """Write the result of `i` to `new` and read it from there."""
    op, args = code[i]
    out = rename(code, i, args[0], new)
    out[i] = (op, (new, *args[1:]))
    return out


def neighbours(code):
    """Yield `(description, rewritten code)` for one local change each."""
    for i, (op, args) in enumerate(code):
        if op in ("jalr", "jal"):
            continue
        yield f"delete {i} ({op})", remove(code, i)
        d, sources = fields(op, args)
        if d is None:
            continue
        for s in dict.fromkeys(args[k] for k in sources):
            if s not in (0, d):
                yield f"bypass {i} ({op}) with {ABI[s]}", remove(rename(code, i, d, s), i)
        # Coalesce a later copy `addi e, d, 0` into this definition.
        for j in range(i + 1, len(code)):
            o, a = code[j]
            if o == "addi" and a[1] == d and a[2] == 0 and a[0] not in (0, d):
                yield f"coalesce {i} with the copy at {j}", remove(retarget(code, i, a[0]), j)
                break
            if fields(o, a)[0] == d:
                break
