"""Exact regression tests for the rank transfer on the first recorded rectangle.

The examples are classical on Bob's side. The third flag has mass zero
at the singular endpoint. All intervals below have rational endpoints.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tiles import need


@lru_cache(None)
def loss(s):
    """Enclose ln(2) times one minus the binary entropy at bias sqrt(s)."""
    need(0 <= s < 1, "invalid squared bias")
    n = 32
    a = sum(s**k/(2*k*(2*k-1)) for k in range(1, n+1))
    return a, a+s**(n+1)/((2*n+2)*(2*n+1)*(1-s))


def log_two():
    # ln(2) = 2 atanh(1/3)
    x = F(1, 3)
    n = 28
    a = 2*sum(x**(2*i+1)/(2*i+1) for i in range(n))
    return a, a+2*x**(2*n+1)/((2*n+1)*(1-x*x))


def bases():
    # The columns of each unnormalized Fourier matrix have Gram matrix n I.
    # The pairs represent u + v omega in the ring with omega^2 = -1-omega.
    def root(n, k):
        if n == 2:
            return (1 if k % 2 == 0 else -1, 0)
        return [(1, 0), (0, 1), (-1, -1)][k % 3]

    for n in (2, 3):
        for i in range(n):
            for j in range(n):
                u, v = root(n, i*j)
                need(F(u*u-u*v+v*v, n) == F(1, n), "squared overlap")
                col = [root(n, r*(j-i)) for r in range(n)]
                need(tuple(map(sum, zip(*col))) == (n if i == j else 0, 0), "Gram entry")


def table(a, b, delta, t):
    """Real qubit blocks in the computational qutrit basis."""
    need(0 <= t <= 1, "mixing parameter")
    q = []
    for j in range(3):
        w = (1-t)/2 if j < 2 else F(0)
        p = w+t/3
        x = w*(a+(1-2*j)*delta)+t*a/3
        # Diagonal entries and off-diagonal entry of an unnormalized qubit block.
        lo, hi, off = p*(1+b)/2, p*(1-b)/2, x/2
        if not p:
            need(j == 2 and not t and lo == hi == off == 0, "zero block")
            continue
        need(p > 0 and lo > 0 and hi > 0 and lo*hi-off*off > 0, "positive block")
        # Q is the real Fourier basis on the qubit and computational on the qutrit.
        plus, minus = (lo+hi+2*off)/2, (lo+hi-2*off)/2
        need(plus > 0 and minus > 0 and plus+minus == p, "Born entries")
        need((lo-hi)/p == b, "second mean")
        q.append((p, (plus-minus)/p))
    need(sum(p for p, _ in q) == 1, "trace")
    need(sum(p*c for p, c in q) == a, "first mean")
    need(2*len(q) == (6 if t > 0 else 4), "rank")
    return q


def gap(a, b, q):
    # R is computational on the qubit and Fourier on the qutrit.
    # Its joint table factors because all three squared overlaps are 1/3.
    # The flag entropy cancels in S(AB)-S(B), including when a block is zero.
    qa, qb = loss(a*a)
    sa, sb = loss(a*a+b*b)
    g, h = qa-sb, qb-sa
    for p, c in q:
        x, y = loss(c*c+b*b)
        u, v = loss(c*c)
        g += p*(x-v)
        h += p*(y-u)
    return g, h


def check(tiles):
    sys.path.insert(0, str(tiles.parent))
    from grams import read_file
    bases()
    record = read_file(tiles / "B01.gz")["rectangles"][0][0]
    need(record == [22641509, 23038914, 30374999, 30833333], "first rectangle")
    left, right, low, high = (F(i, 10**8) for i in record)
    need(right*right+high*high < 1, "disk")
    lower, upper = log_two()
    need(F(69, 100) < lower <= upper < F(70, 100), "ln(2)")
    tiny = F(1, 2**24)
    tests = 0
    min_gap = F(1)
    for a in (left, right, -left, -right):
        for b in (low, high, -low, -high):
            base = None
            for t in (F(0), tiny, F(1, 2), F(1)):
                q = table(a, b, F(1, 8), t)
                g, h = gap(a, b, q)
                need(h-g < F(1, 10**21), "loose entropy interval")
                rho = b*b*sum(p*(x-a)**2 for p, x in q)
                if t == 1:
                    need(all(p == F(1, 3) and c == a for p, c in q), "product factorization")
                    need(rho == 0 and g <= 0 <= h, "product endpoint")
                else:
                    need(g > rho/400000000 > 0, "quantitative bound")
                    if not t:
                        base = (g, h)
                        min_gap = min(min_gap, g/upper)
                    if t == tiny:
                        need(max(abs(g-base[1]), abs(h-base[0]))/lower < F(1, 10**8),
                             "limit at zero flag mass")
                tests += 1
    need(min_gap > F(1, 10000), "strict bit gap")
    try:
        table(left, low, F(1, 8)+1, F(0))
    except ValueError as err:
        need(str(err) == "positive block", "unexpected rejection")
    else:
        raise ValueError("accepted an indefinite block")
    # At the lower-left corner ordinary mixing with I/6 leaves the rectangle.
    need((1-tiny)*left < left and (1-tiny)*low < low, "boundary control")
    print(f"Checked {tests} signed corner and mixture cases with exact trace, positivity and means.")
    print("Rank-four endpoints have gap greater than 1/10000 bit. All 16 product endpoints have gap zero.")
    print("Verified Fourier overlaps, empty columns and the nearby fixed-mean points. Rejected an indefinite block.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tiles", type=Path)
    check(parser.parse_args().tiles.resolve())
