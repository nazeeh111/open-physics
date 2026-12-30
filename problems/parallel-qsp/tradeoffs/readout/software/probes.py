"""Diagnostics for changing admissible root allocations.

Run alongside curve.py with Python 3.12, no third-party libraries.
These calculations use Decimal approximations. No output proves an
extremum or covers the infinite parameter range.
"""

from decimal import Decimal as D
from decimal import localcontext
from math import ceil, log10

from curve import ONE, ZERO, B, Curve, check, counts, slot


def sqpeak(row, q):
    """Squared slot maximum via the two stationary points."""
    a, b = row
    if min(row) == 0:
        return D(4) ** (a + b)
    m = q - a - b
    discr = D((a - b) ** 2 + 4 * m * q).sqrt()
    best = ZERO
    for sign in (-1, 1):
        t = (b - a + sign * discr) / (2 * q)
        pure = ONE if m == 0 else t ** (2 * m)
        best = max(best, pure * (1 - t) ** (2 * a) * (1 + t) ** (2 * b))
    return best


def mean(x, v, row, q):
    return sum(slot(z, row, q)[0] for z in (x, (1 - x) * (1 - v), (1 - x) * v))


def scales(q):
    c = Curve(q, B)
    d = sqpeak((1, 1), q)
    b = 1 - D(2).ln()
    gam = b * q / 2 + 3 * D(q).ln()
    return c, d, b, gam


def probes(c, d, k, spec, m):
    """Measure the additional exact table from raw success products."""
    q = c.q
    x, v = spec
    a, b = (q - m + 1) // 2, (q - m) // 2
    j = a - b
    norm = sqpeak((a, b), q)
    x0 = c.xhat
    y0 = 1 - x0
    r0 = (1 - x0 * x0) / (x0 * x0 * d.sqrt())
    bm = (
        y0 ** (2 * m + 1)
        / (norm * x0 ** (2 * q + 1) * r0 ** (q - m))
        * (((1 + x0) ** 2) / (4 * x0 * x0 * r0)) ** j
    )

    def J(t):
        return t ** (2 * m + 1) * (1 - y0 * y0 * t * t) ** (2 * b) * (1 - y0 * t) ** (2 * j)

    u00 = mean(x, v, (0, 0), q)
    u11 = mean(x, v, (1, 1), q) / d
    u01 = mean(x, v, (0, 1), q) / 4
    ratio = mean(x, v, (a, b), q) / norm * u01**j * u00 ** (a - 1 - j) / u11**a
    residual = abs(ratio / bm - J(v) - J(1 - v))
    # The ignored leading-eigenvalue term decays faster than any
    # inverse polynomial, but may exceed L**(-1/2) at small degrees.
    # Remove it ONLY in this diagnostic. Use the raw ratio below.
    lead = slot(x0, (a, b), q)[0] / y0 ** (2 * m + 1)
    remainder = abs(ratio / bm - J(v) - J(1 - v) - lead)
    check(remainder < q**4 / c.L.sqrt(), "probe expansion")
    lo, hi = D("0.5"), ONE
    for _ in range(100):
        t = (lo + hi) / 2
        if J(t) < ratio / bm:
            lo = t
        else:
            hi = t
    err = abs(t - (1 - v))
    check(
        err < 500 * (v ** (2 * m + 1) + residual + D("1e-28")), "largest proportion inversion"
    )
    observed = sum((mean(x, v, row, q) / slot(x, row, q)[0]).ln() for row in B) * k / 2
    predicted = (
        sum((1 + slot(y0 * t, row, q)[0] / slot(x0, row, q)[0]).ln() for row in B) * k / 2
    )
    return residual, abs(predicted - observed)


def all_rows(c, d, k, r, u, v, beta, h):
    """Test both pieces of the square root derivative of every other row."""
    q = c.q
    ur = -r / (k * c.G(u)[1])
    _, fu, _, fv = c.F(u, v)
    vr = -ur * fu / fv
    y = u / q
    x = 1 - y
    xr = -ur / q
    r0 = (1 - x * x) / (x * x * d.sqrt())
    lnprime = -2 * xr / (x * (1 - x * x))
    scale = D(q) ** 2 * h * (beta * q / 2).exp()

    gmax = ZERO
    speed = ZERO
    for a in range(q + 1):
        for b in range(q + 1 - a):
            row = (a, b)
            if row in B:
                continue
            lead = slot(x, row, q)
            mid = slot(y * (1 - v), row, q)
            small = slot(y * v, row, q)
            w = lead[0] + mid[0] + small[0]
            dw = (
                lead[1] * xr + mid[1] * (-xr * (1 - v) - y * vr) + small[1] * (-xr * v + y * vr)
            )
            divisor = sqpeak(row, q) * x ** (2 * q + 1) * r0 ** (a + b)
            g = (w / divisor).sqrt()
            scaled = scale * g * abs(dw / w - (2 * q + 1) * xr / x - (a + b) * lnprime) / 2
            check(g < D("0.99"), "off-table row decay")
            check(scaled < 10, "rescaled square-root derivative")
            gmax = max(gmax, g)
            speed = max(speed, scaled)
    return gmax, speed


def runs():
    for q in 15, 24, 45:
        with localcontext() as ctx:
            ctx.prec = 85 + ceil(2 * (2 * q - 5) * log10(2 * q))
            c, d, beta, gam = scales(q)
            for kap in 56, q * q:
                k = kap * c.L
                alpha = k * c.F(c.uhat)[0]
                h = min(gam, alpha)
                r = D("1.5")
                u = c.level(r, k)
                v = c.bisect_tail(u, k, h - 4)
                check(v < D("0.25"), "minority split")
                gm, sp = all_rows(c, d, k, r, u, v, beta, h)
                print(
                    f"q={q:3d} K={kap:6d} h={h:9.4f} split={v:.5f} max={gm:.5f} speed={sp:.6f}"
                )
                if alpha > gam + 5:
                    for z in gam + 1, 2 * gam + 1:
                        if z >= alpha - 2:
                            continue

                        val = c.bisect_tail(u, k, z)
                        for m in (1, 3):
                            res, bias = probes(c, d, k, (1 - u / q, val), m)
                            print(
                                f"   log Z={z:.4f} m={m} expansion error={res:.2E} inflation bias={bias:.4E}"
                            )
    for name, n in sorted(counts.items()):
        print(n, name)


if __name__ == "__main__":
    runs()
