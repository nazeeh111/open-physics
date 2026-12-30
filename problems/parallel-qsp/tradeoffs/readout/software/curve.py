"""Independent high-precision checks for the fixed-table erased readout.

Only the standard library. All calculations start from the slot polynomials,
using only Python standard libraries. These are diagnostics, not proofs.
"""

from collections import Counter
from decimal import Decimal as D
from decimal import localcontext
from math import ceil, log10

S = ((1, 0), (0, 1))
B = ((0, 0), (1, 1))
ZERO, ONE = D(0), D(1)
TOL = D("1e-26")
counts = Counter()


def check(cond, name):
    if not cond:
        raise ArithmeticError(name)
    counts[name] += 1


def slot(t, row, q):
    """Slot with its spectral weight and first two t derivatives."""
    a, b = row
    n = 2 * (q - a - b) + 1
    if t == 0:
        return ZERO, ZERO, ZERO
    y = t**n * (1 - t) ** (2 * a) * (1 + t) ** (2 * b)
    g = n / t - 2 * a / (1 - t) + 2 * b / (1 + t)
    h = -n / t**2 - 2 * a / (1 - t) ** 2 - 2 * b / (1 + t) ** 2
    return y, y * g, y * (g * g + h)


def response(x, q):
    return x ** (2 * q - 1) * (1 - x * x)


class Curve:
    """No analytic expansion of the second moment is used."""

    def __init__(self, q, table):
        self.q = q
        self.table = table
        self.L = D((2 * q) ** (2 * q - (3 if table == S else 5)))
        self.xhat = (D(2 * q - 1) / (2 * q + 1)).sqrt()
        self.uhat = q * (1 - self.xhat)
        self.peak = response(self.xhat, q)
        self.C = D(1).exp().sqrt() / (2 if table == S else 8)

    def G(self, u):
        """Log leading contribution divided by the peak, with derivatives."""
        q = self.q
        x = 1 - u / q
        val = (response(x, q) / self.peak).ln()
        d = 1 / u - (2 * q - 1) / (q - u) - 1 / (2 * q - u)
        dd = -1 / u**2 - (2 * q - 1) / (q - u) ** 2 - 1 / (2 * q - u) ** 2
        return val, d, dd

    def F(self, u, v=ZERO):
        """Log(A*s/tau)/k, u and v derivatives from the raw slot values."""
        q = self.q
        y = u / q
        val = ONE
        du, ddu, dv = ZERO, ZERO, ZERO
        for row in self.table:
            lead = slot(1 - y, row, q)
            mid = slot(y * (1 - v), row, q)
            tail = slot(y * v, row, q)
            w = lead[0] + mid[0] + tail[0]
            d = (-lead[1] + (1 - v) * mid[1] + v * tail[1]) / (q * w)
            du += d
            ddu += (lead[2] + (1 - v) ** 2 * mid[2] + v * v * tail[2]) / (q * q * w) - d * d
            dv += y * (tail[1] - mid[1]) / w
            val *= w
        return (val / self.peak**2).ln() / 2, du / 2, ddu / 2, dv / 2

    def stationary(self):
        u = self.uhat
        for _ in range(8):
            _, du, ddu, _ = self.F(u)
            u -= du / ddu
        check(abs(self.F(u)[1]) * self.L**2 < TOL, "stationary root")
        return u

    def radius(self, u, k):
        if u == self.uhat:
            return ZERO
        r = (-2 * k * self.G(u)[0]).sqrt()
        return r if u > self.uhat else -r

    def level(self, r, k):
        if r == 0:
            return self.uhat
        u = self.uhat + r / (-k * self.G(self.uhat)[2]).sqrt()
        for _ in range(9):
            g, gp, _ = self.G(u)
            u -= (g + r * r / (2 * k)) / gp
        check(abs(self.radius(u, k) - r) < TOL, "radius inversion")
        return u

    def curve_check(self):
        for i in range(40, 61):
            u = D(i) / 100
            r = self.radius(u, ONE)
            _, g, gg = self.G(u)
            _, d, dd, _ = self.F(u)
            rp = -g / r
            rpp = (-gg - rp * rp) / r
            fpp = (dd - d * rpp / rp) / rp**2
            check(-2 <= fpp <= -D("0.5"), "curvature sample")

    def bisect_tail(self, u, k, target):
        """Safeguarded Newton from v=0 on a monotone branch."""
        v = ZERO
        lo, hi = ZERO, D("0.5")
        for _ in range(30):
            f, _, _, dv = self.F(u, v)
            err = k * f - target
            if abs(err) < TOL:
                return v
            if err > 0:
                lo = v
            else:
                hi = v
            p = v - err / (k * dv)
            v = p if lo < p < hi else (lo + hi) / 2
        raise ArithmeticError("tail root")

    def path(self, k, rstar, R):
        g = max(ZERO, rstar - R)
        r0 = min(rstar, R)
        r1 = max(ZERO, r0 - 1 / (1 + g))
        r2 = max(ONE, rstar)
        sig = k * self.F(self.level(r0, k))[0]
        # Work on the log scale to avoid underflow even for tiny eta/tau.
        check(sig > 6, "inflation margin")
        for r in sorted(set([r1, r0, (r1 + r2) / 2, r2, rstar])):
            u = self.level(r, k)
            top = k * self.F(u)[0]
            half = k * self.F(u, D("0.5"))[0]
            check(top >= sig - 3 and half < sig - 4, "bracket common success")
            v = self.bisect_tail(u, k, sig - 4)
            got = k * self.F(u, v)[0]
            check(0 < v < D("0.5") and abs(got - sig + 4) < 2 * TOL, "rank-three equalization")
            # Every smaller eigenvalue contributes to T at most as much
            # per unit weight as their sum y. Check the aggregate ratio.
            y = u / self.q
            bound = (response(y, self.q) / response(1 - y, self.q)).ln() * k
            check(bound < -100 - (1 + g).ln(), "tail below endpoint margin")
        # Compare main contributions after dividing by the greater one.
        advantage = 1 - ((r1 * r1 - r2 * r2) / 2).exp()
        threshold = ((r1 * r1 - R * R) / 2).exp()
        check(advantage > threshold + D("1e-16") / (1 + g), "gap at endpoints")
        return sig


def trials():
    for table in S, B:
        for q in 6, 10, 20:
            with localcontext() as ctx:
                ctx.prec = 100 + ceil(2 * (2 * q - 3) * log10(2 * q))
                ctx.Emin = -100000000
                curve = Curve(q, table)
                curve.curve_check()
                L = curve.L
                ustar = curve.stationary()
                for k in [200 * L] + [
                    2 * D(int(((a * L / q) ** 2) / 2)) for a in (1, 10, 1000)
                ]:
                    rstar = curve.radius(ustar, k)
                    lam = q * k.sqrt() / L
                    check(D("0.15") < rstar / lam < 3, "radius scaling")
                    for R in [D(4), D(28), max(D(4), rstar), max(D(4), rstar - D("1e-8"))]:
                        sigma = curve.path(k, rstar, R)
                        gain = k * curve.F(ustar)[0] - sigma
                        diff = max(ZERO, rstar - R)
                        check(
                            diff**2 / 4 - TOL <= gain <= diff**2 + TOL, "curvature gain bound"
                        )
                        if lam > 900 and R == 4:
                            print(
                                "S" if table == S else "B",
                                f"q={q:2d}",
                                f"r*/lambda={rstar / lam:.9f},",
                                f"gain/lambda^2={gain / lam**2:.9f},",
                                f"limit={2 * curve.C**2:.9f}",
                            )
    for name, n in sorted(counts.items()):
        print(n, name)


if __name__ == "__main__":
    trials()
