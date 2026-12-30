"""Small exact checks for weighted splitting and the quadratic formula.
Run python3 -BSO weighted.py with Python 3.12. No external packages.
The final bisection uses decimals for illustration only.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def identities():
    """A rational family of exact extremizers for Omega(s)=log(1+gamma*s)."""
    used = 0
    for j in (4, 5, 6, 7, 11, 19, 37, 64, 127, 509, 1024, 10**20, 10**100):
        lam = Q(1, j)
        r = 2 * lam**2
        u0 = 2 * lam / (1 + r)
        gamma = (1 - 2 * u0) / u0**2
        require(0 < u0 < Q(1, 2) and gamma > 0, j)
        require(0 < r < Q(1, 5) and r / (1 + r) ** 2 == u0**2 / 2, j)
        t = u0 / (1 - u0)
        weight = (1 - u0) ** 2 / (1 + 2 * gamma * u0)
        require(weight * (1 - t * r) * (t - r) == r, j)
        # Two quadratic polynomials coincide at three points.
        for u in (Q(0), u0, Q(1, 2)):
            f, g = 1 - (1 + r) * u, (1 + r) * u - r
            require(r * (1 + 2 * gamma * u) - f * g == (1 + r) ** 2 * (u - u0) ** 2, j)
        used += 1
    print("Rational extremizers with an exact continuous identity", used)


def asymmetric():
    """Check the endpoint, extremal point and rescue-point lower bound.
    Use W(t) as an admissible lower estimate for W(t/2).
    """
    outcomes = {}
    for r in map(Q, ("1/100000", "1/100", "1/12", "1/6", "17157/100000")):
        for t in (Q(1, 4), Q(1, 2), Q(3, 4), Q(999, 1000), Q(1)):
            if t <= r:
                continue
            w = r / ((1 - t * r) * (t - r))
            if w > (1 + t) ** (-2):
                continue

            def bound(a, b, w=w, t=t):
                return max(
                    b, w * abs(1 - t * a) * abs(t - b), w * abs(1 - t * a / 2) * abs(t / 2 - b)
                )

            e = Q(1, 10**24)
            scales = [Q(i, 8) for i in range(33)] + [Q(10**50), e, 1 - e, 1 + e]
            for a in set(
                z * c for z, c in product((r, t, 1 / t, 1 / t - r, 1 / t + r), scales)
            ):
                for b in (
                    Q(0),
                    r,
                    a,
                    r / 2,
                    r * (1 + e),
                    r * (1 - e),
                    r**2 / a if a else Q(0),
                    r**2 * (1 - e) / a if a else Q(0),
                ):
                    if a < b:
                        continue
                    value = bound(a, b) * bound(b, a)
                    require(value >= r**2, (a, b, r, t))
                    require((value == r**2) == (a == b == r), (a, b, r, t, value))
                    branch = (
                        "AB"
                        if a * b > r**2
                        else "small"
                        if a <= r
                        else "regular"
                        if abs(1 - t * a) >= t * r
                        else "rescue"
                    )
                    outcomes[branch] = outcomes.get(branch, 0) + 1
    require(set(outcomes) == {"AB", "small", "regular", "rescue"}, outcomes)
    print("Exact scalar cases", sorted(outcomes.items()))


def exchange():
    """Check the exchange inequality with constant one at distinct real sites."""

    def vandermonde(x):
        return prod(abs(a - b) for a, b in combinations(x, 2))

    seen = 0
    for roots in combinations(range(-4, 5), 6):

        def score(left, roots=roots):
            right = set(roots).difference(left)
            return vandermonde(left) * vandermonde(right)

        left = max(combinations(roots, 3), key=score)
        right = set(roots).difference(left)

        def ratio(t, left=left, right=right):
            return prod(abs(t - x) for x in left) / prod(abs(t - x) for x in right)

        def z(t, roots=roots):
            return sum(1 / abs(t - x) for x in roots)

        probes = [Q(i, 2) for i in (-13, -3, -1, 1, 3, 15)]
        values = {u: (ratio(u), z(u)) for u in probes}
        for u, v in product(probes, repeat=2):
            f, s = values[u]
            g, t = values[v]
            require(
                f / g <= 1 + len(roots) * abs(u - v) * (s + t) + abs(u - v) ** 2 * s * t,
                (roots, u, v),
            )
            seen += 1
    print("Exact Vandermonde comparisons", seen)


def calculus():
    """Rational controls for vertical log slopes and binary shell summation."""
    derivative = shells = 0
    for i, j in product(range(51), range(101)):
        b, h = Q(i, 50), Q(j, 10000)  # choose d=1
        require((b + h) / (1 + 2 * b * h + h**2) >= b * (1 - 2 * h) >= b * (1 - 4 * h), (b, h))
        derivative += 1
    for x in [Q(0)] + [Q(3, 2**j) for j in range(44)]:
        total = 0
        for j in range(50):
            r = Q(1, 2**j)
            total += r / (x + r) ** 2
            require(total * (r + x) <= 8, (x, j))
            shells += 1
    print("Exact modified-distance slopes", derivative, "and shell sums", shells)


def illustration():
    """Decimal illustration of the asymptotic, independent of the exact tests."""
    with localcontext() as ctx:
        ctx.prec = 60
        zero, one = Decimal(0), Decimal(1)
        a, b = zero, one
        for _ in range(180):
            s = (a + b) / 2
            if s * (1 + s).exp() > 1:
                b = s
            else:
                a = s
        omega = (a + b) / 2
        print("Decimal illustration, Lip(g), cost, correction after the linear term")
        for l in map(Decimal, (0, 1, 10, 100, 10000, 10**10, 10**20)):
            a, b = zero, one / 2
            for _ in range(180):
                s = (a + b) / 2
                if (1 - 2 * s) * (1 + (-2 * l * s).exp()) > 2 * l * s * (1 - s):
                    a = s
                else:
                    b = s
            s = (a + b) / 2
            h = s * (1 - s) / (1 + (2 * l * s).exp())
            cost = (1 - 2 * h + (1 - 4 * h).sqrt()) / (2 * h)
            print(l, f"{cost:.10f}", f"{cost - 2 * l / omega:.10f}")
        print("Expected correction", f"{1 / omega - 1:.10f}")


if __name__ == "__main__":
    identities()
    asymmetric()
    exchange()
    calculus()
    illustration()
