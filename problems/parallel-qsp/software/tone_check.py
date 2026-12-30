#!/usr/bin/env python3
"""One cosine filter, its full-domain accuracy and lower bounds for every allowed mixture."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import isqrt

from circle_check import U, abscissae, transform
from comb_check import appendix_words, eliminate, mass, trials, verify_words, weight
from verify import integer, read, require

B = 1 << 96
G = 1 << 22
Z = 4 * G * B
W = 1 << 32


def diff(c):
    # T_n'=n U_{n-1}. The positive frequencies in U_{n-1} have coefficient 2.
    odd = even = 0
    derivative = [0] * len(c)
    for i in range(len(c) - 1, 0, -1):
        if i % 2:
            odd += i * c[i]
            derivative[i - 1] = (2 if i > 1 else 1) * odd
        else:
            even += i * c[i]
            derivative[i - 1] = 2 * even
    return derivative


def filter_coefficients(w, even):
    """Return F in the T_j basis over Z. Verify the ODE residual independently."""
    require(type(even) is list and len(even) >= 2, "nonconstant C")
    c = [0] * (2 * len(even) - 1)
    c[::2] = [integer(v) for v in even]
    require(
        integer(w, 1) and c[-1] and sum(c[::4]) - sum(c[2::4]) == B, "constant at zero"
    )
    residual = sum(abs(y + w * w * x) for x, y in zip(c, diff(diff(c)), strict=True))
    require(residual * G <= 2 * B, "cosine residual")
    f = [0] * (len(c) + 2)
    for j, a in enumerate(c):
        f[j] += (4 * G - 2) * a
        f[abs(j - 2)] -= a
        f[j + 2] -= a
    require(f[-1] and sum(f[::4]) - sum(f[2::4]) == Z, "damped filter")
    return f, residual


def response(f):
    """Laurent coefficients of F^4 by signed Kronecker substitution."""
    a = f[::2]
    c = list(reversed(a[1:])) + [2 * a[0]] + a[1:]
    height = sum(map(abs, c)) ** 4
    width = (height.bit_length() + 9) // 8
    base = 1 << (8 * width)

    def pos(sign):
        return int.from_bytes(
            b"".join(max(0, sign * v).to_bytes(width, "little") for v in c), "little"
        )

    length = 4 * (len(c) - 1) + 1
    data = ((pos(1) - pos(-1)) ** 4).to_bytes(width * length, "little")
    carry = 0
    out = []
    for i in range(0, len(data), width):
        x = int.from_bytes(data[i : i + width], "little") + carry
        carry = int(2 * x >= base)
        out.append(x - carry * base)
    require(
        not carry
        and out == out[::-1]
        and max(map(abs, out)) <= height
        and out[-1] == a[-1] ** 4,
        "signed radix",
    )
    return out[len(out) // 2 :], (2 * Z) ** 4


def test_values(f, n):
    # Evaluate F(cos(2pi j/n)) at all grid points, including j=0.
    require(U % Z == 0 and len(f) <= n, "transform scale")
    h, e = transform([x * (U // Z) for x in f] + [0] * (n - len(f)))
    out = []
    for (x0, x1), v in zip(abscissae(n), h):
        lo = max(abs(v) - e, 0) ** 4 * x0 // U**4
        hi = -(-(min(abs(v) + e, U) ** 4) * x1 // U**4)
        require(0 <= lo <= hi <= U, "sample enclosure")
        # Rank-three trace error factor is max(2/x - 1, 3).
        fee = max(3 * U, -(-2 * U**2 // x0) - U)
        out.append((lo, hi, fee))
    return out


def prices(n, b, serial_charge, weights):
    """Upper bounds for absolute dual price and squared price per unit charge.

    Both bounds use the integer Fourier transform units U.
    """
    s = serial_charge * b
    q, e = transform([v * (U // W) for v in weights] + [0] * (3 * n // 4))
    require(q[0] == 0, "free offset")
    # L(x T_{2j})=(q[2j-1]+q[2j+1])/2, folded to [0,n/4].
    a = [(abs(q[2 * j - 1] + q[2 * j + 1]) + 1) // 2 + e for j in range(n // 4 + 1)]
    l = s // 2 + 1
    require(3 * s < n // 2, "sum-free residue band")
    outside = max(max(a[:l]), max(a[s + 1 :]))
    bound = (max(a) + outside + 1) // 2
    depth_price = Q(a[0] ** 2)
    max_word = a[0]
    serial = 0
    for d in range(1, b + 1):
        max_word = max(max_word, a[2 * d - 1], a[2 * d])
        serial += 2 * sum(
            (abs(q[i]) + e) ** 2
            for i in range(serial_charge * (d - 1) + 1, serial_charge * d + 1)
        )
        depth_price = max(depth_price, Q(max(min(max_word, bound) ** 2, serial), 1 + d))
    # Unrestricted words deeper than b may see the full array, at a larger price.
    depth_price = max(depth_price, Q(bound**2, b + 2))
    return max(bound, isqrt(serial) + 1), depth_price


def dual(n, b, charge, values, weights):
    require(
        type(weights) is list
        and len(weights) == n // 4
        and all(abs(integer(z)) <= 4 * W for z in weights)
        and sum(weights) == 0,
        "dual weights",
    )
    signal = sum(
        a * (lo if a >= 0 else hi)
        for a, (lo, hi, _) in zip(weights, values, strict=True)
    )
    cost = sum(abs(a) * fee for a, (_, _, fee) in zip(weights, values, strict=True))
    # F^4 differs from cos^4 by at most 8/G. Pay for the full discrepancy
    # even if the comparison was made against the polynomial.
    margin = Q(signal, W) - Q(cost, 1000 * W) - Q(8 * U * sum(map(abs, weights)), G * W)
    require(margin > 0, "no signal margin")
    bound, depth_price = prices(n, b, charge, weights)
    return margin / bound, margin**2 / depth_price


def check(doc, w, baseline=True):
    require(
        doc["format"] == "pqsp-tone-1"
        and integer(doc["frequency"], 1) == integer(w, 1),
        "tone instance",
    )
    n = integer(doc["grid"], 32)
    require(n <= 1 << 20 and n & (n - 1) == 0, "transform length")
    f, residual = filter_coefficients(w, doc["even"])
    b = len(f) - 1
    require(n > 12 * b, "insufficient grid")
    values = test_values(f, n)
    require(len(values) == n // 4, "grid size")
    bands = doc["duals"]
    require(type(bands) is list and len(bands) == 2, "serial budgets")
    out = {
        "frequency": w,
        "b": b,
        "n": n,
        "residual": Q(residual, B),
        "bias": Q(8, G),
        "standard": dual(n, b, 1, values, bands[0]),
        "relaxed": dual(n, b, 2, values, bands[1]),
    }
    if baseline:
        d, z = response(f)
        require(
            len(d) == 2 * b + 1
            and d[0] + 2 * sum(d[j] * (-1) ** j for j in range(1, len(d))) == z,
            "R(0)",
        )
        for key, words in (
            ("fold", eliminate(d, b)),
            ("appendix", appendix_words(d, b)),
        ):
            verify_words(words, b, d)
            out[key] = Q(mass(words), z), weight([words], z)[1]
            require(
                all(
                    out[tag][0] <= out[key][0] and out[tag][1] <= out[key][1]
                    for tag in ("standard", "relaxed")
                ),
                "prices cross",
            )
    return out


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument("proof")
    a.add_argument("frequency", type=int)
    args = a.parse_args()
    info = check(read(args.proof), args.frequency)
    print("Exact direct amplitude 1 at depth", info["b"])
    print("Uniform error at most", info["bias"])
    for tag in ("standard", "relaxed"):
        print(tag, "lower bound for the trial rule", trials(info[tag][0]))
    for tag in ("fold", "appendix"):
        print(tag, "sufficient trials", trials(info[tag][0]))


if __name__ == "__main__":
    main()
