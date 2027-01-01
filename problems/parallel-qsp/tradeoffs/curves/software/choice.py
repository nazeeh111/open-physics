"""Prove a minimum on the eight-root sample using rational Bernstein bounds.

Omit constant leading factors. All calculations are on squared moduli.
"""
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import combinations
from math import comb, isqrt, prod
from pathlib import Path
import json

from band import read, reject_duplicates


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def multiply(a, b):
    out = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def power(rows, indices):
    # x = 2t-1 maps the interval to the Bernstein parameter t in [0,1].
    poly = [F(1)]
    for i in indices:
        a, q, count = rows[i]
        require(count == 1, "use individual occurrences")
        poly = multiply(poly, [(1+a)**2+q, -4*(1+a), F(4)])
    return poly


def children(b):
    left = [b[0]]
    right = [b[-1]]
    while len(b) > 1:
        b = [(a+c)/2 for a, c in zip(b, b[1:])]
        left.append(b[0])
        right.append(b[-1])
    return tuple(left), tuple(reversed(right))


def maximum(p, bits=60):
    n = len(p)-1
    b = tuple(sum(p[i]*comb(j,i)/comb(n,i) for i in range(j+1))
              for j in range(n+1))
    queue = [(-max(b), b)]
    best = max(b[0], b[-1])
    for _ in range(8192):
        upper = -queue[0][0]
        require(upper >= best >= 0, "invalid rational envelope")
        if upper <= best*(1+F(1,2**bits)):
            return best, upper
        _, c = heappop(queue)
        for half in children(c):
            best = max(best, half[0], half[-1])
            heappush(queue, (-max(half), half))
    raise ArithmeticError("subdivision cap")


def cost(rows, first, fullpoly, norm):
    second = sorted(set(range(len(rows))) - set(first))
    left, right = power(rows, first), power(rows, second)
    require(multiply(left, right) == fullpoly, "identity")
    a, b = maximum(left)
    c, d = maximum(right)
    return a*c/norm[1], b*d/norm[0]


def enclose(interval):
    scale = 10**10
    low, high = (isqrt((scale**2*x.numerator)//x.denominator) for x in interval)
    return f"[{low//scale}.{low%scale:010d}, {(high+1)//scale}.{(high+1)%scale:010d}]"


def trials(interval):
    # log(40) = 5 log(2) + log(5/4), via a positive atanh series.
    def log(x):
        t = (x-1)/(x+1)
        a = 2*sum(t**j/j for j in range(1,81,2))
        return a, a+2*t**81/(81*(1-t*t))

    log2 = log(F(2))
    log5over4 = log(F(5,4))
    bound = [3200*k2**2*(5*l+u) for k2,l,u in zip(interval,log2,log5over4)]
    n, m = (-((-v)//1) for v in bound)
    require(n == m, "insufficient precision for trial bound")
    return n


def single_lift(rows, cases):
    """Compare all allocations when only x = -5/6 is lifted."""
    def envelope(group):
        extra = prod((F(-5,6)-rows[i][0])**2 + rows[i][1] + F(5,24)**2
                     for i in group)
        return tuple(max(extra,t) for t in maximum(power(rows,group)))

    all_ids = tuple(range(len(rows)))
    low, high = envelope(all_ids)
    table = {}
    for _, group in cases:
        a, b = envelope(group)
        c, d = envelope(tuple(i for i in all_ids if i not in group))
        table[group] = (a*c/high,b*d/low)
    winner = (0,2,5,7)
    first = table[winner]
    old = table[cases[0][1]]
    require(all(first[1] < val[0] for ids,val in table.items() if ids != winner),
            "lifted winner not isolated")
    require(F(1570462,10**6)**2 < first[0] < F(1570463,10**6)**2 and
            first[1] < F(1570463,10**6)**2, "new winner")
    require(F(1619695,10**6)**2 < old[0] <= old[1] < F(1619696,10**6)**2, "old winner")
    print("Single lift at -5/6 by 5/24", [i+1 for i in winner], enclose(first),
          "previous optimum now", enclose(old))


def main():
    file = Path(__file__).with_name("band.json")
    data = json.loads(file.read_text(encoding="utf-8"), object_pairs_hook=reject_duplicates)
    rows = read(data)
    require(data.get("k")==2 and data.get("q")==4 and len(rows)==8, "demo widths")
    p = power(rows, range(8))
    norm = maximum(p)
    cases = []
    for ids in combinations(range(1,8),3):
        first = (0,)+ids
        cases.append((cost(rows,first,p,norm),first))
    require(len(cases) == comb(8,4)//2, "coverage")
    cases.sort()
    require(cases[0][0][1]<cases[1][0][0], "winner not isolated")
    print("Assignments up to exchange", len(cases))
    print("Row indices start at one")
    for method, first in (("Optimal",cases[0][1]),("Second",cases[1][1]),
                          ("Alternating",(0,2,4,6)),("Contiguous",(0,1,2,3))):
        value = dict((idx, pair) for pair, idx in cases)[first]
        print(method, [i+1 for i in first], enclose(value), 'trials', trials(value))
        if method == 'Optimal':
            require(first == (0, 3, 4, 7) and trials(value) == 1855059, 'printed result')
    require(cases[1][0][1]<cases[2][0][0], "runner-up not isolated")
    single_lift(rows,cases)


if __name__ == "__main__":
    main()
