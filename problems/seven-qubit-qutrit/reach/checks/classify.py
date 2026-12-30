"""Classify small five-qubit error spans, or recognize W on 3 to 10 qubits.

Work over Gaussian rationals and exhibit the invertible local maps. All
commands use the standard library. See README.md for exact input conventions.
"""
import argparse
from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path
import re
import sys

Z = (0, 0)
O = (1, 0)
ID = ((O, Z), (Z, O))
TYPES = ("W", "F22", "S", "D", "F211", "F1111")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def unique(entries):
    d = dict(entries)
    need(len(d) == len(entries), "duplicate JSON key")
    return d


def rat(a):
    if type(a) is int:
        return Fraction(a)
    need(type(a) is str and re.fullmatch(r"-?[0-9]+(/[1-9][0-9]*)?", a),
         "each component must be an integer or a quoted rational")
    return Fraction(a)


def number(a):
    if type(a) is list:
        need(len(a) == 2, "expected [real, imaginary]")
        return rat(a[0]), rat(a[1])
    return rat(a), 0


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a):
    return -a[0], -a[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def mul(a, b):
    if Z in (a, b):
        return Z
    if a == O:
        return b
    if b == O:
        return a
    x, y = a
    u, v = b
    return x*u - y*v, x*v + y*u


def inv(a):
    x, y = a
    d = x*x + y*y
    need(d != 0, "division by zero")
    return Fraction(x, d), Fraction(-y, d)


def det(a, b):
    return sub(mul(a[0], b[1]), mul(a[1], b[0]))


def prod(A, v):
    return tuple(add(mul(a, v[0]), mul(b, v[1])) for a, b in A)


def left(A, B):
    return tuple(zip(*(prod(A, v) for v in zip(*B))))


def basis_change(v, w):
    d = inv(det(v, w))
    return ((mul(d, w[1]), mul(d, minus(w[0]))),
            (mul(d, minus(v[1])), mul(d, v[0])))


def encode(a):
    return [str(a[0]), str(a[1])]


def bits(i, n):
    return format(i, "0"+str(n)+"b")[::-1]


def sparse(x):
    n = len(x).bit_length() - 1
    return {"columns": [{bits(i, n): encode(a) for i, a in enumerate(x) if a != Z}]}


def read(text):
    d = json.loads(text, object_pairs_hook=unique)
    if isinstance(d, list):
        d = {"rows": d}
    need(type(d) is dict, "expected a matrix or object")
    if set(d) == {"columns"}:
        a = d["columns"]
        need(type(a) is list and len(a) == 1 and type(a[0]) is dict and a[0],
             "supply one nonempty sparse column")
        n = len(next(iter(a[0])))
        need(3 <= n <= 10, "expected 3 to 10 qubits")
        x = [Z]*(1 << n)
        for word, z in a[0].items():
            need(len(word) == n and set(word) <= {"0", "1"}, "invalid bit string")
            x[int(word[::-1], 2)] = number(z)
    else:
        need(set(d) == {"rows"} and type(d["rows"]) is list, "expected columns or rows")
        a = d["rows"]
        n = len(a).bit_length() - 1
        need(3 <= n <= 10 and 1 << n == len(a), "expected 2^n rows for 3 to 10 qubits")
        need(all(type(row) is list and len(row) == 1 for row in a), "one entry per row")
        x = [number(row[0]) for row in a]
    need(any(t != Z for t in x), "zero vector")
    return x


def canonical(name, n=5, value=(2, 1)):
    x = [Z]*(1 << n)
    if name == "W":
        for i in range(n):
            x[1 << i] = O
        return x
    need(n == 5 and name in TYPES, "unknown five-qubit form")
    if name == "S":
        for i in (3, 4, 8, 16):
            x[i] = O
    elif name == "D":
        for i in (1, 2, 12, 20, 24):
            x[i] = O
    else:
        e, f, g = (O, Z), (Z, O), (O, O)
        lines = {"F22": (e, e, f, f), "F211": (e, e, f, g),
                 "F1111": (e, f, g, (O, value))}[name]
        for j, (a, b) in enumerate(lines):
            x[1 << j], x[16 + (1 << j)] = a, b
    return x


def echelon(rows):
    """Exact row reduction. The dictionary keys are pivot coordinates."""
    piv = {}
    for v in rows:
        w = list(v)
        for j, a in enumerate(w):
            if a == Z:
                continue
            if j not in piv:
                r = inv(a)
                piv[j] = [mul(r, c) for c in w]
                break
            u = piv[j]
            for k in range(j, len(w)):
                if u[k] != Z:
                    w[k] = sub(w[k], mul(a, u[k]))
    return piv


def complement(rows, m):
    piv = echelon(rows)
    for j in range(m):
        if j in piv:
            continue
        v = [Z]*m
        v[j] = O
        for k in sorted(piv, reverse=True):
            a = Z
            for i in range(k+1, m):
                a = sub(a, mul(piv[k][i], v[i]))
            v[k] = a
        yield v


def pair_rows(x, i, j):
    a, b = 1 << i, 1 << j
    for k in range(len(x)):
        if not k & (a | b):
            yield [x[k], x[k+b], x[k+a], x[k+a+b]]


def single_rank(x, i):
    k = 1 << i
    return len(echelon((x[j], x[j+k]) for j in range(len(x)) if not j & k))


def paulis(x):
    # Using XZ in place of Y only changes a nonzero common scalar.
    for a in range(32):
        for b in range(32):
            if (a | b).bit_count() <= 2:
                yield [minus(x[j ^ a]) if ((j ^ a) & b).bit_count() & 1
                       else x[j ^ a] for j in range(32)]


def quad(v):
    return det(v[:2], v[2:])


def product_kernel(N):
    """Find the unique product line of a rank-three or tangent pair kernel."""
    if len(N) == 1:
        return N[0] if quad(N[0]) == Z else None
    if len(N) != 2:
        return None
    a, b = N
    c0, c2 = quad(a), quad(b)
    c1 = sub(quad(list(map(add, a, b))), add(c0, c2))
    if c2 == Z:
        return b if c1 == Z and c0 != Z else None
    if mul(c1, c1) != mul((4, 0), mul(c0, c2)):
        return None
    t = mul(minus(c1), inv(mul((2, 0), c2)))
    return [add(u, mul(t, v)) for u, v in zip(a, b)]


def factors(v):
    need(quad(v) == Z, "invalid product kernel")
    i = next(k for k, a in enumerate(v) if a != Z)
    return (v[i % 2], v[2+i % 2]), tuple(v[i//2*2:i//2*2+2])


def frame(b):
    """An invertible local matrix whose second row is the specified covector."""
    return ((O, Z) if b[1] != Z else (Z, O), b)


def gate(x, i, M):
    k = 1 << i
    out = list(x)
    for j in range(len(x)):
        if j & k == 0:
            out[j], out[j+k] = prod(M, (x[j], x[j+k]))
    return out


class Change:
    def __init__(self, x, flags):
        self.x = x
        self.maps = [ID]*len(flags)
        for i, v in enumerate(flags):
            if v:
                self.apply(i, frame(v[0]))

    def apply(self, i, M):
        need(det(*M) != Z, "singular local change")
        self.x = gate(self.x, i, M)
        self.maps[i] = left(M, self.maps[i])

    def shear(self, i, q):
        self.apply(i, ((O, q), (Z, O)))

    def scale(self, i, q):
        self.apply(i, ((O, Z), (Z, q)))

    def clear_ground(self, i):
        self.shear(i, mul(minus(self.x[0]), inv(self.x[1 << i])))

    def finish(self, name, order, value=None):
        n = len(order)
        need(sorted(order) == list(range(n)), "site permutation")
        target = canonical(name, n, value)
        for j, t in enumerate(target):
            old = sum(((j >> a) & 1) << k for a, k in enumerate(order))
            need(self.x[old] == t, "changed amplitudes do not match the form")
        return {"orbit": name, "parameter": None if value is None else encode(value),
                "input_site_for_output": order,
                "local_maps": [[[encode(z) for z in row] for row in self.maps[i]]
                               for i in order]}


def W_test(x, flags):
    if any(not v or any(det(v[0], w) != Z for w in v) for v in flags):
        return None
    h = Change(x, flags)
    if any(a != Z and j.bit_count() >= 2 for j, a in enumerate(h.x)):
        return None
    if any(h.x[1 << i] == Z for i in range(len(flags))):
        return None
    h.clear_ground(0)
    for i in range(len(flags)):
        h.scale(i, inv(h.x[1 << i]))
    return h.finish("W", list(range(len(flags))))


def pair_form(x, flags, name, sites):
    i, j, k, l, m = sites
    h = Change(x, flags)
    def amp(*ids):
        return h.x[sum(1 << q for q in ids)]
    if name == "S":
        h.shear(i, mul(minus(amp(j)), inv(amp(i, j))))
        h.shear(j, mul(minus(amp(i)), inv(amp(i, j))))
        h.clear_ground(k)
        h.scale(i, inv(amp(i, j)))
        for b in (k, l, m):
            h.scale(b, inv(amp(b)))
    else:
        a, b, c = amp(k, l), amp(k, m), amp(l, m)
        # Scale the opposite vertices. All three edges now equal abc.
        h.scale(k, c)
        h.scale(l, b)
        h.scale(m, a)
        e = mul(a, mul(b, c))
        h.apply(i, ((inv(e), Z), (Z, inv(e))))
        s = [amp(r) for r in (k, l, m)]
        total = mul((Fraction(1, 2), 0), add(s[0], add(s[1], s[2])))
        for r, value in zip((k, l, m), s):
            h.shear(r, sub(value, total))
        h.clear_ground(i)
        for r in (i, j):
            h.scale(r, inv(amp(r)))
    return h.finish(name, sites)


def hub_form(x, flags, name, center):
    flags = list(flags)
    flags[center] = []
    h = Change(x, flags)
    leaves = [i for i in range(5) if i != center]
    def hub(mask):
        return h.x[mask], h.x[mask | (1 << center)]
    def choices():
        for order in permutations(leaves):
            v = [hub(1 << i) for i in order]
            second = 1 if name == "F1111" else 2
            if det(v[0], v[second]) == Z:
                continue
            M = basis_change(v[0], v[second])
            if second == 2 and prod(M, v[1])[1] != Z:
                continue
            value = None
            if name == "F22":
                if prod(M, v[3])[0] != Z:
                    continue
            else:
                q, r = prod(M, v[2 if second == 1 else 3])
                if Z in (q, r):
                    continue
                M = left(((inv(q), Z), (Z, inv(r))), M)
                if name == "F1111":
                    q, r = prod(M, v[3])
                    if Z in (q, r) or q == r:
                        continue
                    value = mul(r, inv(q))
            yield (value if value is not None else Z), order, M, second, value
    chosen = min(choices(), default=None)
    need(chosen is not None, "no projective frame")
    _, leaves, M, second, value = chosen
    h.apply(center, M)
    for i in leaves:
        a, b = hub(1 << i)
        h.scale(i, inv(a if a != Z else b))
    a, b = hub(0)
    h.shear(leaves[0], minus(a))
    h.shear(leaves[second], minus(b))
    return h.finish(name, [*leaves, center], value)


def classify(x):
    n = len(x).bit_length()-1
    report = {"input": sparse(x), "qubits": n, "orbit": None}
    flags = [[] for _ in range(n)]
    ranks, entangled = {}, 0
    for i, j in combinations(range(n), 2):
        N = list(complement(pair_rows(x, i, j), 4))
        r = 4 - len(N)
        ranks[i, j] = r
        v = product_kernel(N)
        if r == 3 and v is None:
            entangled += 1
        if v is not None:
            a, b = factors(v)
            flags[i].append(a)
            flags[j].append(b)
    if n == 5:
        report["d2"] = len(echelon(paulis(x)))
        report["pair_ranks"] = [ranks[p] for p in sorted(ranks)]
        report["entangled_annihilators"] = entangled
        if min(ranks.values()) < 2 or min(single_rank(x, i) for i in range(5)) < 2:
            report["status"] = "factors across a cut"
            return report
        if report["d2"] > 28:
            report["status"] = "outside the five-qubit classification"
            return report
    low = [p for p in ranks if ranks[p] == 2]
    result = W_test(x, flags) if len(low) == len(ranks) else None
    if result is None and n != 5:
        report["status"] = "outside the W orbit"
        return report
    if result is None:
        need(max(ranks.values()) == 3, "unexpected full pair")
        if (len(low), entangled) in ((4, 0), (1, 3)):
            name = "S" if len(low) == 4 else "D"
            sites = sorted(range(5), key=lambda i: sum(i in p for p in low))
            if name == "D":
                sites = sorted(low[0]) + sorted(set(range(5)) - set(low[0]))
            result = pair_form(x, flags, name, sites)
        else:
            name = {2: "F22", 1: "F211", 0: "F1111"}.get(len(low))
            centers = [i for i, v in enumerate(flags)
                       if v and any(det(v[0], w) != Z for w in v)]
            need(entangled == 0 and len(centers) == 1 and name, "unrecognized small span")
            result = hub_form(x, flags, name, centers[0])
    if n == 5:
        expected = {"W": 26, "F22": 27}.get(result["orbit"], 28)
        need(report["d2"] == expected, "rank mismatch")
    report.update(result)
    report["status"] = "classified"
    return report


def compare(p, q):
    if p["qubits"] != q["qubits"]:
        return "different sizes"
    if p["input"] == q["input"]:
        return "equivalent"
    if p["orbit"] is not None or q["orbit"] is not None:
        return ("equivalent" if p["orbit"] == q["orbit"] and p["parameter"] == q["parameter"]
                else "inequivalent")
    if p["qubits"] == 5:
        if (p["d2"], sorted(p["pair_ranks"]), p["entangled_annihilators"], p["status"]) != (
                q["d2"], sorted(q["pair_ranks"]), q["entangled_annihilators"], q["status"]):
            return "inequivalent"
    return "unresolved"


def summary(p):
    n = p["qubits"]
    lines = [f"{n} qubits. {p['status'].capitalize()}."]
    if n == 5:
        lines.append(f"Errors on at most two sites reach {p['d2']} of 32 dimensions.")
    if p["orbit"]:
        lines.append("Form "+p["orbit"]+".")
        if p["parameter"] is not None:
            a, b = p["parameter"]
            lines.append(f"Canonical fourth point {a} + ({b})i.")
        lines.append("Use --json for the permutation and invertible one-qubit maps.")
    return "\n".join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", nargs="?", help="one JSON state or '-' for standard input")
    p.add_argument("--example", choices=TYPES, help="print a state as input JSON")
    p.add_argument("--compare", help="compare with another input file")
    p.add_argument("--json", action="store_true", help="include the original and exact local maps")
    args = p.parse_args()
    def load(path):
        return read(sys.stdin.read() if path == "-" else Path(path).read_text("utf-8"))
    try:
        if args.example:
            need(not (args.file or args.compare or args.json), "use --example on its own")
            print(json.dumps(sparse(canonical(args.example))))
            return
        need(args.file, "supply an input or request --example")
        need(not (args.file == args.compare == "-"), "standard input can be read only once")
        a = classify(load(args.file))
        if args.compare:
            b = classify(load(args.compare))
            result = compare(a, b)
            print(json.dumps({"first": a, "second": b, "comparison": result})
                  if args.json else summary(a)+"\n"+summary(b)+"\nComparison: "+result+".")
        else:
            print(json.dumps(a) if args.json else summary(a))
    except (ValueError, OSError, ArithmeticError) as err:
        p.error(str(err))


if __name__ == "__main__":
    main()
