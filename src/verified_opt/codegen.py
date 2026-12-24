"""Straight-line code generators for block filters.

A small value graph with hash-consing gives common subexpression elimination
and dead code elimination. A linear scan reuses registers. The output is only a
proposal, so nothing here has to be correct.
"""

# a0 to a7 and t0 to t6. Callee-saved registers stay untouched.
POOL = [f"a{i}" for i in range(8)] + [f"t{i}" for i in range(7)]


class NoRegisters(ValueError):
    pass


class Graph:
    def __init__(self):
        self.nodes, self.seen, self.order = [], {}, []

    def node(self, op, *args):
        key = (op, *args)
        if key not in self.seen:
            self.seen[key] = len(self.nodes)
            self.nodes.append(key)
        return self.seen[key]

    def arg(self, i):
        return self.node("arg", i)

    def const(self, n):
        return self.node("li", n & 0xFFFFFFFF)

    def load(self, op, base, off):
        return self.node(op, base, off)

    def add(self, a, b):
        return self.node("add", *sorted((a, b)))

    def shl(self, a, k):
        return self.node("slli", a, k) if k else a

    def shr(self, a, k):
        return self.node("srli", a, k) if k else a

    def times(self, a, c, multiply=False):
        """Multiply by a constant with shifts and adds, or with one `mul`."""
        bits = [i for i in range(32) if c >> i & 1]
        if multiply and len(bits) > 2:
            return self.node("mul", a, self.const(c))
        parts = [self.shl(a, i) for i in bits]
        return self.total(parts)

    def total(self, parts):
        out = parts[0]
        for p in parts[1:]:
            out = self.add(out, p)
        return out

    def store(self, op, value, base, off):
        self.order.append((op, value, base, off))

    def assembly(self, name, result=None, ret="  ret"):
        """Emit each value just before its first use, then allocate registers."""
        steps, done = [], set()

        def refs(i):
            op, *args = self.nodes[i]
            return args if op in ("add", "and", "mul") else args[:1] if op not in ("arg", "li") else []

        heights = {}

        def height(i):
            if i not in heights:
                heights[i] = 1 + max((height(j) for j in refs(i)), default=0)
            return heights[i]

        def visit(i):
            if i in done:
                return
            for j in sorted(refs(i), key=height, reverse=True):
                visit(j)
            done.add(i)
            if self.nodes[i][0] != "arg":
                steps.append(i)

        for op, value, base, off in self.order:
            visit(value)
            steps.append((op, value, base, off))
        if result is not None:
            visit(result)
            steps.append(("result", result))
        last = {}
        for at, s in enumerate(steps):
            for i in ((s[1], *s[2:3]) if isinstance(s, tuple) else refs(s)):
                last[i] = at
        where = {i: f"a{n[1]}" for i, n in enumerate(self.nodes) if n[0] == "arg" and i in last}
        free = [r for r in POOL if r not in where.values()]
        lines = [f"  .globl {name}", f"{name}:"]
        for at, s in enumerate(steps):
            used = (s[1], *s[2:3]) if isinstance(s, tuple) else refs(s)
            names = {i: where[i] for i in used}
            for i in set(used):
                if last[i] == at:
                    free.insert(0, where.pop(i))
            if isinstance(s, tuple):
                if s[0] == "result":
                    if names[s[1]] != "a0":
                        lines.append(f"  mv a0, {names[s[1]]}")
                else:
                    lines.append(f"  {s[0]} {names[s[1]]}, {s[3]}({names[s[2]]})")
                continue
            if not free:
                raise NoRegisters(name)
            d = where[s] = free.pop(free.index("a0") if s == result and "a0" in free else 0)
            op, *args = self.nodes[s]
            if op == "li":
                lines.append(f"  li {d}, {args[0]:#x}")
            elif op.startswith("l"):
                lines.append(f"  {op} {d}, {args[1]}({names[args[0]]})")
            elif op in ("add", "and", "mul"):
                lines.append(f"  {op} {d}, {names[args[0]]}, {names[args[1]]}")
            else:
                lines.append(f"  {op} {d}, {names[args[0]]}, {args[1]}")
        return "\n".join([*lines, ret, ""])


def scalar(name, h, k, n, multiply=False):
    """One output at a time. Each sample is loaded once."""
    g = Graph()
    x, y = g.arg(0), g.arg(1)
    for i in range(n):
        parts = [g.times(g.load("lhu", x, 2 * (i + j)), c, multiply) for j, c in enumerate(h) if c]
        g.store("sh", g.shr(g.total(parts), k), y, 2 * i)
    return g.assembly(name)


def binomial_order(h):
    """`m` if the weights are the coefficients of `(1 + z)^m`, otherwise `None`."""
    row = [1]
    while len(row) < len(h):
        row = [a + b for a, b in zip([0, *row], [*row, 0])]
    return len(h) - 1 if list(h) == row else None


def cascade(name, h, k, n):
    """Binomial weights as repeated sums of neighbours: one add per stage."""
    order = binomial_order(h)
    if order is None:
        return None
    g = Graph()
    x, y = g.arg(0), g.arg(1)

    def stage(m, i):
        return g.load("lhu", x, 2 * i) if m == 0 else g.add(stage(m - 1, i), stage(m - 1, i + 1))
    for i in range(n):
        g.store("sh", g.shr(stage(order, i), k), y, 2 * i)
    return g.assembly(name)


def lanes_fit(h, peak=4095):
    return sum(h) * peak < 65536


def packed(name, h, k, n, multiply=False, factor=False, funnel=False):
    """Two outputs per word. Each 16-bit lane holds a whole weighted sum.

    With `w[i]` the i-th pair of samples, even taps use `w` directly. Odd taps
    need pairs that straddle two words. Their weighted sum is
    `O[i] >> 16 + O[i+1] << 16`, where `O` is reused by the next pair.
    `factor` splits the weights as `a*(1,1) + 2^s*b` when that saves work.
    `funnel` merges `O << s` and its unshifted copy into one multiplication.
    """
    if n % 2 or not lanes_fit(h):
        return None
    g = Graph()
    x, y = g.arg(0), g.arg(1)
    mask = g.const(((1 << 16 - k) - 1) * 0x10001)

    def w(i):
        return g.load("lw", x, 4 * i)

    def weighted(taps, i):
        parts = [g.times(w(i + j), c, multiply) for j, c in taps if c]
        return g.total(parts) if parts else None

    even = [(j // 2, c) for j, c in enumerate(h) if j % 2 == 0]
    odd = [(j // 2, c) for j, c in enumerate(h) if j % 2 == 1]
    if (factor or funnel) and list(h) != [1, 4, 6, 4, 1]:
        return None
    for i in range(n // 2):
        if factor or funnel:
            # x0 + 4x1 + 6x2 + 4x3 + x4 = U0 + U1 + 4*(w1 + straddle(U)), U0 = w0 + w1
            u0, u1 = g.add(w(i), w(i + 1)), g.add(w(i + 1), w(i + 2))
            if funnel:
                inner = g.shl(g.add(w(i + 1), g.shr(u0, 16)), 2)
                total = g.add(g.add(u0, inner), g.node("mul", u1, g.const(0x40001)))
            else:
                straddle = g.add(g.shr(u0, 16), g.shl(u1, 16))
                total = g.add(g.add(u0, u1), g.shl(g.add(w(i + 1), straddle), 2))
        else:
            parts = [p for p in (weighted(even, i),) if p is not None]
            if any(c for _, c in odd):
                parts += [g.shr(weighted(odd, i), 16), g.shl(weighted(odd, i + 1), 16)]
            total = g.total(parts)
        g.store("sw", g.node("and", *sorted((g.shr(total, k), mask))), y, 4 * i)
    return g.assembly(name)


def packed_mean(name, n, k, fold="shift"):
    """Mean of `n` samples: add packed pairs, then fold the two lanes."""
    if n % 2 or not lanes_fit([1] * n):
        return None
    g = Graph()
    x = g.arg(0)
    s = g.total([g.load("lw", x, 4 * i) for i in range(n // 2)])
    if fold == "shift":
        out = g.shr(g.add(s, g.shl(s, 16)), 16 + k)
    else:
        out = g.shr(g.node("mul", s, g.const(0x10001)), 16 + k)
    return g.assembly(name, result=out)


def scalar_mean(name, n, k):
    g = Graph()
    x = g.arg(0)
    return g.assembly(name, result=g.shr(g.total([g.load("lhu", x, 2 * i) for i in range(n)]), k))
