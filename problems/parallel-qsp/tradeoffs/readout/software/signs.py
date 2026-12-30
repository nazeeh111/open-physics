"""Independent finite diagnostics for signs.tex and correction.tex.

Python 3.11+ standard library. Integer enumeration of root allocations is
exhaustive at the stated widths. Decimal tests of function values, local
optimization and Hellinger distances are numerical and use no interval bounds.
"""

from collections import Counter
from decimal import Decimal as R
from decimal import localcontext
from functools import lru_cache
from math import comb, factorial, prod
from random import Random

ZERO, ONE, TWO = R(0), R(1), R(2)


def check(ok, *context):
    if not ok:
        raise ArithmeticError(*context)


def power(x, k):
    return ONE if k == 0 else x**k


@lru_cache(None)
def partitions(k):
    # a is the multiplicity of 1 and b the multiplicity of -1.
    def generate(a, b, slots, first=(0, 0)):
        if slots == 0:
            if a == b == 0:
                yield ()
            return
        for i in range(first[0], a + 1):
            for j in range(first[1] if i == first[0] else 0, b + 1):
                for tail in generate(a - i, b - j, slots - 1, (i, j)):
                    yield ((i, j),) + tail

    return tuple(generate(k // 2, k // 2, k))


def forced(k):
    return ((0, 1),) * (k // 2) + ((1, 0),) * (k // 2)


def free(k):
    return ((0, 0),) * (k // 2) + ((1, 1),) * (k // 2)


class Model:
    def __init__(self, k, q):
        self.k, self.q = k, q
        self.p = (1 - ONE / q) ** (q - 1) / q
        self.w = R(q) ** (1 - k)
        self.Y = (3 + (1 + R(4) / k).sqrt()) / 4
        self.C = (
            (TWO * ONE.exp()) ** k
            * self.Y ** (2 * k - 1)
            * (2 * self.Y - 1)
            * (-2 * k * self.Y).exp()
            / 2
        )

    @lru_cache(None)
    def norm(self, row):
        a, b = row
        if not a * b:
            return TWO ** (a + b)
        q = self.q
        # On the larger half-interval the critical numerator is
        # (q-a-b)+abs(a-b)t-q t^2.
        t = (abs(a - b) + R((a - b) ** 2 + 4 * q * (q - a - b)).sqrt()) / (2 * q)
        return t ** (q - a - b) * (1 - t) ** min(a, b) * (1 + t) ** max(a, b)

    def multiplier(self, config):
        return prod(self.norm(row) ** 2 for row in config) / self.p**self.k

    def tau(self, x):
        return (x ** (2 * self.q - 1) * (1 - x * x) / self.p) ** self.k

    def slope(self, x):
        if x == 0 or x == 1:
            return ZERO
        return self.k * self.tau(x) * ((2 * self.q - 1) / x - 2 * x / (1 - x * x))

    def P(self, y, c):
        s = y / self.q
        return (1 - s) ** self.k + c * s**self.k

    def rate(self, y, c):
        s = y / self.q
        return (1 - s) ** (self.k - 1) - c * s ** (self.k - 1)

    def inverse(self, P, c, initial):
        y = initial
        for _ in range(14):
            diff = self.P(y, c) - P
            if not diff:
                break
            v = y + self.q * diff / (self.k * self.rate(y, c))
            if v == y:
                break
            y = v
        check(abs(self.P(y, c) - P) < R("1e-76"), self.k, self.q, P, c, y)
        return y

    def endpoints(self, y, m):
        # m=0 denotes a limiting diffuse tail.
        k, q = self.k, self.q
        c = R(m) ** (1 - k) if m else ZERO
        v = self.inverse(self.P(y, ONE), c, y)

        def point(y, m):
            s = y / q
            a = self.tau(1 - s)
            h = -self.slope(1 - s)
            if m:
                a += m * self.tau(s / m)
                h += self.slope(s / m)
            return a, h / q

        a, u = point(y, 1)
        b, w = point(v, m)
        return a, b, w * self.rate(y, ONE) / self.rate(v, c) - u

    def diameter(self, m):
        lo, hi = self.Y - R(".3"), self.Y + R(".3")
        check(
            self.endpoints(lo, m)[2] > 0 and self.endpoints(hi, m)[2] < 0,
            self.k,
            self.q,
            m,
            lo,
            hi,
        )
        for _ in range(54):
            y = (lo + hi) / 2
            if self.endpoints(y, m)[2] > 0:
                lo = y
            else:
                hi = y
        y = (lo + hi) / 2
        a, b, _ = self.endpoints(y, m)
        return y, (b - a) / 2

    def state(self, y, z):
        # z lists relative tail masses. Match the single-tail sign mean.
        u = self.inverse(self.P(y, ONE), sum(t**self.k for t in z), y)
        s = u / self.q
        return (1 - s,) + tuple(s * t for t in z)

    def observe(self, config, state):
        k, q = self.k, self.q
        P = sum(t**k for t in state)
        T = sum(self.tau(t) for t in state)
        A = self.multiplier(config)
        weights = []
        for row in config:
            a, b = row
            weights.append(
                [
                    x
                    * (x ** (q - a - b) * power(1 - x, a) * power(1 + x, b) / self.norm(row))
                    ** 2
                    for x in state
                ]
            )
        sums = list(map(sum, weights))
        S = prod(sums)
        V = T / A
        # Sum nonconstant tuples by the position of the first change
        # of label. This avoids subtracting two nearly identical numbers.
        E = ZERO
        for i in range(len(state)):
            for j in range(1, k):
                E += (
                    prod(row[i] for row in weights[:j])
                    * prod(sums[j + 1 :])
                    * sum(weights[j][u] for u in range(len(state)) if u != i)
                )
        check(abs(S - E - V) < R("1e-75"), k, q, S, E, V)
        p = (V + E / 2, E / 2, (1 + P) / 2 - V - E / 2, (1 - P) / 2 - E / 2)
        check(min(p) >= 0 and abs(sum(p) - 1) < R("1e-75"), k, q, p)
        return P, T, A, p


def allocations():
    for k in (2, 4, 6, 8, 10):
        q = 31
        M = Model(k, q)
        tables = partitions(k)
        n = sum(factorial(k) // prod(factorial(l) for l in Counter(t).values()) for t in tables)
        check(n == comb(k + k // 2 - 1, k - 1) ** 2, k, n)
        raw = [M.multiplier(t) for t in tables]
        lower = (TWO / q * (1 - TWO / q) ** ((q - 2) / TWO) / M.p) ** k
        upper = (4 / M.p) ** k
        check(
            abs(min(raw) / lower - 1) < R("1e-70") and abs(max(raw) / upper - 1) < R("1e-70"), k
        )
        check([t for t, v in zip(tables, raw) if abs(v / lower - 1) < R("1e-70")] == [free(k)])
        restricted = [t for t in tables if all(a + b == 1 for a, b in t)]
        check(restricted == [forced(k)], k)
        print(
            f"Allocations k={k}, {len(tables)} orbits and {n} ordered, "
            f"min A={lower:.7g}, max A={upper:.7g}"
        )


def shape_tests():
    rng = Random(44795)
    count = 0
    for k in (2, 4, 6, 8):
        for q in (64, 256, 4096):
            M = Model(k, q)
            for m in (2, 4, 0):
                y, b = M.diameter(m)
                alpha = R(m) ** (1 - k) if m else ZERO
                lead = (1 - alpha) * M.C * M.w
                zeta = 1 / (4 * (2 * M.Y - 1)) + ((1 + alpha) * M.Y / 2 if k == 2 else 0)
                c = q * (b / lead - 1)
                check(b > lead and abs(c - zeta) * q < 250, k, q, m, c, zeta)
                if m in (2, 0):
                    print(
                        f"Shift k={k}, q={q}, dimension={m + 1 if m else 'all'}, "
                        f"b={b:.9E}, q(b/lead-1)={c:.8f}, zeta={zeta:.8f}"
                    )
                mesh = [y, y + R(".01"), y - R(".01")]
                mesh += [R(j) / 20 for j in range(81)]
                mesh += [R(q) * j / 32 for j in range(2, 9)]
                for t in mesh:
                    a, v, _ = M.endpoints(t, m)
                    check(abs(v - a) / 2 <= b * (1 + R("1e-24")), k, q, m, t)
                    z = [R(rng.randint(1, 100)) for _ in range(m if m else 7)]
                    z = [v / sum(z) for v in z]
                    state = M.state(t, z)
                    true = sum(M.tau(x) for x in state)
                    check(abs(true - (a + v) / 2) <= b * (1 + R("1e-24")), k, q, m, t)
                    count += 1
    print("Midpoint diagnostics", count)


def H2(a, b):
    return sum((x.sqrt() - y.sqrt()) ** 2 for x, y in zip(a, b))


def statistical_tests():
    minimum, maximum = R("Infinity"), ZERO
    rows = 0
    # Values much smaller than the nonconstant-label correction E.
    for k in (2, 4, 6):
        for q in (13, 45, 128):
            M = Model(k, q)
            for logstep in (12, 80, 150):
                eps = R(10) ** (-logstep)
                t = R(1) / 4
                state = M.state(M.Y, (t, 1 - t))
                other = M.state(M.Y, (t + eps, 1 - t - eps))
                for config in partitions(k):
                    P, T, A, p = M.observe(config, state)
                    Q, U, _, r = M.observe(config, other)
                    check(abs(P - Q) < R("1e-235"), P, Q)
                    step = abs(T - U)
                    check(step > 0 and R("1e-6") < step / (eps * M.w) < 100, k, q, step)
                    ratio = H2(p, r) * A / step**2
                    check(R(".01") < ratio < 10000, k, q, logstep, ratio)
                    minimum = min(minimum, ratio)
                    maximum = max(maximum, ratio)
                    rows += 1
    print(
        f"Fine fixed sign mean comparisons {rows}, H^2 A/(delta T)^2 in "
        f"[{minimum:.7g},{maximum:.7g}]"
    )
    for k in (2, 4, 6, 8):
        M = Model(k, 1024)
        y, b = M.diameter(2)
        for factor in (R(0), ONE, R(100)):
            A = M.multiplier(forced(k))
            gap = b * (M.q / A).sqrt() * factor
            first = M.state(y + gap, (ONE, ZERO))
            other = M.state(y, (ONE / 2, ONE / 2))
            P, T, A, p = M.observe(forced(k), first)
            Q, U, _, r = M.observe(forced(k), other)
            eta = b + (abs(U - T) - 2 * b) / 4
            I = eta**2 / A + max(eta - b, 0) ** 2 / M.q
            ratio = H2(p, r) / I
            check(R(".001") < ratio < R("1e7"), k, y, factor, ratio)
            if factor:
                check(abs(U - T) > 2 * eta)
            print(
                f"Transition k={k}, q={M.q}, rank=3, shift factor={factor}, H^2/I={ratio:.8g}"
            )
    for k in (2, 4, 6, 8):
        M = Model(k, 1024)
        a = M.state(R(".7"), (ONE,))
        b = M.state(R(".7") + R("1e-100"), (ONE,))
        for config in (forced(k), free(k)):
            P, T, A, p = M.observe(config, a)
            Q, U, _, r = M.observe(config, b)
            ratio = H2(p, r) / ((U - T) ** 2 * (1 / A + ONE / M.q))
            check(R(".0001") < ratio < 10000, k, A, ratio)
    print("Rank-two sign comparisons 8")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 96
        ctx.Emin = -999999999
        allocations()
        shape_tests()
    with localcontext() as ctx:
        ctx.prec = 280
        ctx.Emin = -999999999
        statistical_tests()
