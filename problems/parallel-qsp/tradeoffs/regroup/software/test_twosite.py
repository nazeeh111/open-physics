"""Cross-check the two-site solver by labeled count and group enumeration."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from math import prod
from pathlib import Path

from packet_io import read, require, problem
from twosite import optimum, envelope, bracket


def partitions(n, largest):
    if n == 0:
        yield ()
    for b in range(1, min(largest, n) + 1):
        for rest in partitions(n - b, b):
            yield (b,) + rest


def groupings(g, labels):
    if not g:
        yield ()
    else:
        for S in combinations(labels, g[0]):
            for rest in groupings(g[1:], tuple(i for i in labels if i not in S)):
                yield (S,) + rest


def exhaustive():
    cases = assignments = deals = 0
    for z, w in [(Q(0), Q(5, 6)), (Q(-7, 5), Q(1, 4)), (Q(2), Q(3))]:
        @lru_cache(maxsize=None)
        def value(r, s):
            # The only possible positive peak in the gap is at this distance
            # from z. On either outside ray the whole product is monotone.
            u = (w-z) * r / (r+s)
            inside = u**r * (w-z-u)**s if 0 <= z+u <= 1 else Q(0)
            return max(inside, abs(z**r * w**s), abs((1-z)**r * (1-w)**s))**2

        for d, q in product(range(2, 6), range(1, 4)):
            n = d * q
            for g in partitions(d, d-1):
                sets = tuple(groupings(g, tuple(range(d))))
                best = {}
                for assignment in product(range(q+1), repeat=d):
                    count = sum(assignment)
                    # All labeled packets, even if many share the same count.
                    worst = Q(0)
                    for S in sets:
                        rows = [(sum(assignment[i] for i in group), q*len(group))
                                for group in S]
                        v = prod(value(r, size-r) for r, size in rows)
                        worst = max(worst, v)
                    best[count] = min(worst, best.get(count, worst))
                    assignments += 1
                    deals += len(sets)
                for m in range(n+1):
                    roots = [[str(z), "0"]]*m + [[str(w), "0"]]*(n-m)
                    data = {"interval": ["0", "1"],
                            "packets": [roots[i:i+q] for i in range(0, n, q)]}
                    ratio, plan, groups = optimum(data, [g])
                    _, _, packets = problem(plan)
                    require(sorted(a for row in packets for a, _ in row) ==
                            [z]*m + [w]*(n-m), "changed roots")
                    require(groups in sets, "invalid groups")
                    result = Q(1)
                    for group in groups:
                        r = sum(a == z for i in group for a, _ in packets[i])
                        result *= value(r, q*len(group)-r)
                    require(best[m] == ratio*value(m, n-m) == result, "wrong optimum")
                    cases += 1
    print("Distinct inputs and shapes", cases)
    print("Labeled count assignments", assignments, "group partitions tested", deals)


def comparisons():
    case = read(Path(__file__).resolve().parent.parent / "cases" / "cluster.json")
    require(optimum(case)[0] == Q(68719476736, 7119140625), "all binary")
    require(optimum(case, [(2, 2)])[0] == Q(16777216, 9765625), "equal split")
    require(optimum(case, [(1, 3), (2, 2)])[0] == optimum(case)[0], "family")
    # The independent equation in C^2 for n=2 is X^2-34X+1=0, X>1.
    eps = Q(1, 2**64)
    a, b, ps = envelope(2, 1, tolerance=eps)
    require(ps == (1,) and 17 < a and a*a-34*a+1 < 0 < b*b-34*b+1
            and b <= a*(1+eps), "quadratic envelope")
    print("Two linear factors, squared price times 10^12 between",
          a*10**12//1, -(-b*10**12//1))
    checked = 0
    for d, q in product(range(2, 9), range(1, 5)):
        for g in partitions(d, d-1):
            a, b, ps = envelope(d, q, [g], Q(1, 1000))
            sums = {sum(flag*size for flag, size in zip(bits, g))
                    for bits in product((0, 1), repeat=len(g))}
            intervals = {p: envelope(d, q, [(p, d-p)], Q(1, 10**6))[:2]
                         for p in sums if 0 < p <= d//2}
            require(a <= max(x for x, _ in intervals.values()) and
                    max(y for _, y in intervals.values()) <= b <= a*Q(1001,1000)
                    and set(ps) <= set(intervals), "family bracket")
            checked += 1
    print("Family interval refinements", checked)
    invalid = [lambda: optimum(case, [(1, 2)]), lambda: optimum(case, [(4,)]),
               lambda: optimum(case, []), lambda: optimum(case, [(True, 3)]),
               lambda: envelope(1, 1), lambda: envelope(2, 1, tolerance=0.5),
               lambda: envelope(4, 2, [(1, 0, 3)]),
               lambda: bracket(2, 1, 1, 0), lambda: bracket(4, 2, 0, eps),
               lambda: bracket(4, 2, 3, eps),
               lambda: optimum(dict(case, packets=[[["1","0"]],[["0","1"]]])),
               lambda: optimum(dict(case, packets=[[[x,"0"]] for x in "012"]))]
    for callback in invalid:
        try:
            callback()
        except ValueError:
            continue
        raise ValueError("invalid data accepted")
    print("Invalid inputs rejected", len(invalid))


if __name__ == "__main__":
    comparisons()
    exhaustive()
