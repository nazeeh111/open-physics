"""Finite rational inputs from the real and the complex degree-cap families.

Rounding is used only to specify the data. Every subsequent allocation
certificate concerns the resulting rational polynomial directly.
"""

from decimal import Decimal as D
from decimal import localcontext
from math import isqrt


def anchor():
    x = D("0.28")
    for _ in range(18):
        x -= (x.ln() + 1 + x) * x / (1 + x)
    return x


def inputs(power=12, complex_pair=False, index=1):
    """A degree 10**power stress instance with M = sqrt(n)."""
    n = 10**power
    M = isqrt(n)
    p = index
    if power % 2 != 0 or p < 1 or p >= M - 2 or power < 4:
        raise ValueError("expected a positive small index and an even exponent >=4")
    with localcontext() as ctx:
        ctx.prec = 2 * power + 55
        a = D(M)
        L = a.ln()
        d = anchor()
        if not complex_pair:
            N = n - 2 * M - p - 1
            r = a / N
            B = d * (p * d.ln() - L) / (1 + d)
            Y = (B + (p + 1) * r.ln() - p * D(2).ln()) / 2
            q = n - n // ((p + 2) * (2 * p + 3))
            x = Y / N
            y = 1 - d * r + B / N
            z = r * d - 1
            w = D(0)
            right = M + p
        else:
            if p < 3:
                raise ValueError("the complex inputs use p>=3")
            N = n - 2 * M + p
            r = a / N
            q = n - n // (p * p)
            eta = D(1) / (16 * p)
            E = eta / ((2 * eta).exp() - 1)
            u = (E - (1 - eta) / 2) / (E + eta - D("0.5"))
            A = (u + eta - 1) / 2
            B = (1 - (eta - u) ** 2).sqrt() / 2
            H = A * A + B * B
            Y = (H.ln() / 2 - d.ln()) / 2

            def G(point):
                return (
                    N * (point - r * Y).copy_abs().ln()
                    + (M - p - 1) * ((point - 1 + r * A) ** 2 + (r * B) ** 2).ln() / 2
                    + M * (point + 1 - r * d).copy_abs().ln()
                )

            e1 = (G(-1 + r * (1 + d)) - G(-1)) / a
            e2 = (G(1 - r * eta) - G(1) + (a * eta**3).ln()) / a
            e3 = (G(1) - G(-1) - (D(N) * eta**2).ln()) / a
            dd = e1 / (1 + 1 / d)
            dB = -e2 / (B * (1 / ((eta - A) ** 2 + B * B) - 1 / H))
            dY = (e3 - dd / d + B * dB / H) / 2
            x = r * (Y + dY)
            y = 1 - r * A
            w = r * (B + dB)
            z = -1 + r * (d + dd)
            right = M - p - 1

        def show(v):
            return format(v, "." + str(power + 15) + "f")

        return {
            "k": 2,
            "q": q,
            "sites": [
                [show(x), N],
                [show(y), show(w), right] if complex_pair else [show(y), right],
                [show(z), M],
                [1, 1],
            ],
        }
