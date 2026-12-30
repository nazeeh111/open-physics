"""Independent closed formula for the two five-site examples.

Place this script next to factor.py and run python3 -BSO window_check.py,
or supply the path to factor/. Only the final comparison invokes the API.
"""

import sys
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from json import loads
from math import isqrt
from pathlib import Path


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def multiple(t, v):
    a, b = v
    return (t * a, t * b) if t >= 0 else (t * b, t * a)


def add(*rows):
    return tuple(map(sum, zip(*rows, strict=True)))


def scaled_log(x, bits):
    """Outward integer bounds on 2^bits log(x) from atanh."""
    check(x > 0, "logarithm requires a positive input")

    def logcore(u):
        check(1 <= u <= 2, "failed to reduce")
        z = (u - 1) / (u + 1)
        z2 = z * z
        term = ((1 << bits) * z).__floor__()
        n = (bits + 2) // 3
        low = 0
        for i in range(n):
            low += 2 * term // (2 * i + 1)
            term = term * z2.numerator // z2.denominator
        return low, low + 4 * n + 1

    e = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / (Q(2) ** e)
    if y < 1:
        y *= 2
        e -= 1
    return add(logcore(y), multiple(e, logcore(Q(2))))


def costs(k, q):
    check(k >= 2 and k % 2 == 0 and q >= 3, "need positive even k and q>=3")
    p = 200 + (k * q).bit_length()
    unit = 1 << p

    def log(a, b=None):
        if b is None:
            return scaled_log(a, p)
        return scaled_log(a, p)[0], scaled_log(b, p)[1]

    root = isqrt((225 * (q - 1) ** 2 + 64) * unit**2)
    left = Q(17 * (q - 1) * unit + root, 32 * q * unit)
    right = left + Q(1, 32 * q * unit)
    b = Q(1, 16)
    check(b < left <= right < 1, "root outside its interval")
    full = add(
        multiple(q - 2, log(left, right)), log(1 - right, 1 - left), log(left - b, right - b)
    )
    pair = add(
        multiple(q - 2, log(Q(q - 2, q))), multiple(2, log(Q(2, q))), multiple(2, log(1 - b))
    )
    sweep = multiple(4, log(Q(3, 2)))

    def raw(v):
        nums = add(v, multiple(-2, full))
        return tuple(Q(k * t, 4 * unit) for t in nums)

    return raw(pair), raw(sweep)


def main(folder):
    sys.path.insert(0, str(folder))
    import factor

    for key, k, q in (("window", 4, 16), ("wide", 10**128, 10**128)):
        src = folder / "examples" / (key + ".json")
        expected = dict(
            k=k,
            q=q,
            radius="1/2",
            sites=[
                [-1, k // 2],
                ["-1/4", k // 2],
                [0, k * (q - 2)],
                ["1/4", k // 2],
                [1, k // 2],
            ],
        )
        check(loads(src.read_text()) == expected, "wrong inventory")
        exact = costs(k, q)
        pairs = (
            [("five", exact[0]), ("sweep", exact[1])]
            if key == "window"
            else [("wide", exact[0])]
        )
        for name, (lo, hi) in pairs:
            cert = folder / "cases" / (name + ".json")
            with redirect_stdout(StringIO()) as stream:
                rc = factor.main(["verify", str(src), str(cert), "--json"])
            check(rc == 0, "reader failed")
            result = loads(stream.getvalue())
            field = result["log_K"]
            a, b = field["chosen"]
            den = 1 << field["denominator_power"]
            check(Q(a, den) <= lo <= hi <= Q(b, den), "log enclosure misses formula")
            check(hi - lo < Q(1, 1 << 150), "formula too wide")
            check(result["exact_choice"] == (name != "sweep"), "wrong exact status")
            print(
                name,
                "independent log K x 2^150 lies in",
                lo * 2**150 // 1,
                -((-hi * 2**150) // 1),
            )
        check(exact[1][0] > exact[0][1], "comparison lost")
    print("Both allocation formulas and all three released records agree.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent)
