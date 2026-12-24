"""Rational Born-table and spectrum tests at rank-deficient examples."""

if not __debug__:
    raise RuntimeError("Run these tests without Python optimization")

from fractions import Fraction as F
from math import isqrt, lcm


def entropy_ratio(sigma, tau, rho, Q, R):
    # All inputs are probability lists or matrices. Blank events contribute 1.
    totals = lambda table: tuple(sum(row) for row in table)
    flatten = lambda table: tuple(a for row in table for a in row)
    num, den = [rho], [sigma, tau]
    for table in [Q, R]:
        num.extend([totals(table), totals(zip(*table))])
        den.append(flatten(table))
    assert all(sum(a) == 1 and min(a) >= 0 for a in num + den)
    N = lcm(*(p.denominator for a in num + den for p in a))
    assert N <= 10000

    def product(lists):
        out = F(1)
        for dist in lists:
            for p in dist:
                if p:
                    out *= F(p) ** int(N * p)
        return out

    # ratio = 2**(N * G2)
    return product(num) / product(den), N


def root(x):
    t = F(isqrt(x.numerator), isqrt(x.denominator))
    assert t * t == x
    return t


def spectrum(t):
    # t represents [[a,u,0],[u,b,0],[0,0,c]] in the Q basis.
    a, b, c, u = t
    r = root((a - b) ** 2 + 4 * u * u)
    return (a + b + r) / 2, (a + b - r) / 2, c


def block(name, P, N, eq):
    # Joint state block diagonal in Z. P,N are its two qutrit blocks.
    t = tuple(a + b for a, b in zip(P, N))
    A, B = spectrum(P), spectrum(N)
    Q = (P[:3], N[:3])
    # Each Fourier ray gives (1+2u cos(2*pi*k/3))/3, u=t[3].
    # X is fair and independent, even when P,N have coherences.
    R = (((1 + 2 * t[3]) / 6, (1 - t[3]) / 6, (1 - t[3]) / 6),) * 2
    ratio, n = entropy_ratio([sum(A), sum(B)], spectrum(t), A + B, Q, R)
    assert ratio == 1 if eq else ratio > 1
    scores = [(a - b) / (a + b) if a + b else 0 for a, b in zip(*Q)]
    comm = t[3] * (scores[0] - scores[1])
    assert not comm
    match = P[3] - N[3] == t[3] * scores[1]
    assert match == eq
    print(
        name,
        "N",
        n,
        "gap sign",
        int(ratio > 1),
        "Q means",
        scores,
        "R law",
        tuple(2 * p for p in R[0]),
    )
    return Q, R


def schmidt_classical(name, r1, r2, eq):
    # Equal Q weights (1/2,1/2,0). Conditional qubit states are pure.
    # Bloch coordinates in the order X,Y,Z. Fourier readout erases the record.
    assert all(sum(v * v for v in r) == 1 for r in (r1, r2))
    x, y, z = tuple((a + b) * F(1, 2) for a, b in zip(r1, r2))
    k = root(x * x + y * y + z * z)
    Q = [((1 + i * r1[2]) / 4, (1 + i * r2[2]) / 4, 0) for i in [1, -1]]
    R = [((1 + i * x) / 6,) * 3 for i in [1, -1]]
    ratio, n = entropy_ratio(
        [(1 + k) / 2, (1 - k) / 2],
        [F(1, 2), F(1, 2), 0],
        [F(1, 2), F(1, 2), 0, 0, 0, 0],
        Q,
        R,
    )
    assert ratio == 1 if eq else ratio > 1
    print(
        name, "N", n, "gap sign", int(ratio > 1), "Bloch mean", (x, y, z), "radius", k
    )


if __name__ == "__main__":
    # Repeated nonzero scores with coherence inside the repeated eigenspace.
    for weight, e in [(F(1, 2), F(1, 2)), (F(3, 4), F(1))]:

        def part(i):
            a = weight * (1 + i * e) / 4
            return a, a, (1 - weight) * (1 - i * e) / 2, a

        block("coherent repeated record", part(1), part(-1), True)
    # Same singular tau and exactly the same two Born tables, but D gains an
    # off-diagonal entry. The latter is undetectable in Q and cancels in R.
    q = F(1, 8)
    t0 = block("empty Q column", (3 * q, q, 0, F(0)), (q, 3 * q, 0, F(0)), True)
    u = F(3, 32)
    t1 = block("off-diagonal D", (3 * q, q, 0, u), (q, 3 * q, 0, -u), False)
    assert t0 == t1
    a, b = F(3, 5), F(4, 5)
    schmidt_classical("pure marginal", (a, 0, b), (a, 0, b), True)
    schmidt_classical("hidden Y", (0, a, b), (0, a, -b), False)
    schmidt_classical("outer support", (b, 0, a), (F(44, 125), 0, F(117, 125)), False)
    print("PASS")
