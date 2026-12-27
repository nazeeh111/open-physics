"""Finite evidence for the coefficient-field examples. Standard library only."""

from argparse import ArgumentParser
from csv import DictReader
from fractions import Fraction as Q
from math import factorial, prod
from pathlib import Path
from check import insist, evaluate, multiply, load
from poly import save


HOME = Path(__file__).resolve().parents[1]
FILE = HOME / "relative" / "fields.json"
PRIMES = (5, 7, 11)
A = 1 + prod(PRIMES) * 2**40


def monic(a, p):
    b = [x % p for x in a]
    while b and not b[-1]:
        b.pop()
    if not b:
        return []
    t = pow(b[-1], -1, p)
    return [x * t % p for x in b]


def remainder(a, b, p):
    # Also reduce dividends whose degree is already below the modulus.
    r = [x % p for x in a]
    while len(r) >= len(b):
        c = r[-1] % p
        for j in range(1, len(b) + 1):
            r[-j] = (r[-j] - b[-j] * c) % p
        r.pop()
    while r and not r[-1]:
        r.pop()
    return r


def gcd(a, b, p):
    while b:
        a, b = b, monic(remainder(a, b, p), p)
    return a


def frobenius(t, f, p):
    out = [1]
    for _ in range(p):
        out = remainder(multiply(out, t), f, p)
    return out


def cycle_type(poly, p):
    # In F_p, x^(p^j)-x is squarefree with factors of degrees dividing j.
    # Recover the exact degree counts. A repeated factor would leave a deficit.
    f = monic(poly, p)
    insist(len(f) == len(poly), "leading term modulo p")
    t = [0, 1]
    degrees = []
    for j in range(1, len(f)):
        t = frobenius(t, f, p)
        g = (t + [0, 0])[: max(len(t), 2)]
        g[1] -= 1
        total = len(gcd(f, monic(g, p), p)) - 1
        add, extra = divmod(total - sum(d for d in degrees if j % d == 0), j)
        insist(add >= 0 and extra == 0, "degree count")
        degrees.extend([j] * add)
    return degrees if sum(degrees) == len(f) - 1 else []


def small_modulus(n, p, needed):
    for i in range(1, p**n):
        if i % p:
            a = [(i // p**j) % p for j in range(n)] + [1]
            if cycle_type(a, p) == needed:
                return a
    raise ValueError("pattern unavailable")


def patterns(n):
    return [[n], [1, n - 1], [1, 2, n - 3]]


def baseline(n):
    f = [A]
    for j in range(1, n + 1):
        f = multiply(f, [-j, 9] if n == 8 else [2, 1])
    return f


def generate(n):
    f = baseline(n)
    molds = [small_modulus(n, p, type_) for p, type_ in zip(PRIMES, patterns(n))]
    residues = [
        next(
            c
            for c in range(385)
            if all((c + f[j] - f[-1] * m[j]) % p == 0 for m, p in zip(molds, PRIMES))
        )
        for j in range(n)
    ]
    if n == 16:
        return [c - 385 if j % 2 and c else c for j, c in enumerate(residues)]
    return residues


def certify(n, offsets):
    insist(
        len(offsets) == n and all(type(c) is int and abs(c) < 385 for c in offsets),
        "coefficient offsets",
    )
    f = baseline(n)
    for j, c in enumerate(offsets):
        f[j] += c
    for p, expected in zip(PRIMES, patterns(n)):
        insist(cycle_type(f, p) == expected, "wrong modular degrees")
    if n == 8:
        vals = [evaluate(f, Q(2 * j + 1, 18)) for j in range(9)]
        insist(all(x * y < 0 for x, y in zip(vals, vals[1:])), "real root count")
        return evaluate(f, -1) ** 2
    # On |x+2|=1/2, |x|<=5/2. Rouché, then conjugate pairing.
    insist(sum(abs(c) * Q(5, 2) ** j for j, c in enumerate(offsets)) < Q(A, 2**n), "circle")
    # The center term can vanish only at -2. Throughout the negative
    # real diameter every added monomial is nonnegative.
    insist(offsets[0] > 0 and all(c * (-1) ** i >= 0 for i, c in enumerate(offsets)), "diameter")
    return evaluate(f, 1)


def sizes(k, q, d):
    insist(k * q >= d > q >= 1, "nontrivial split")
    u, v = divmod(d, q)
    b = factorial(q) ** u * factorial(v)
    e = factorial(2 * q) ** u * factorial(2 * v)
    return (
        factorial(2 * d) // (factorial(d) * b),
        factorial(2 * d) // (b * b),
        factorial(2 * d) // e,
        factorial(d) // b,
    )


def reduction_controls():
    insist(remainder([243, -1, 5], [0, 0, 0, 1], 5) == [3, 4], "short dividend")
    f = monic(baseline(16), 5)
    elem = [0, 1]
    for _ in range(16):
        elem = frobenius(elem, f, 5)
        insist(all(0 <= c < 5 for c in elem), "canonical residue")
    insist(cycle_type(baseline(16), 5) == [], "repeated root")
    try:
        certify(16, [0]*16)
    except ValueError as exc:
        insist(str(exc) == "wrong modular degrees", "unexpected rejection")
    else:
        raise ValueError("accepted repeated-power control")


def verify(data):
    reduction_controls()
    for n in (8, 16):
        insist(certify(n, data[str(n)]) > 0, "normalizing value")
    s = sizes(4, 2, 8)
    insist(s == (32432400, 81729648000, 63063000, 2520), "field degrees")
    with (HOME / "matching" / "costs.csv").open() as src:
        pair = next(r for r in DictReader(src) if r["case"] == "wave-8")
    insist(
        Q("0.8084121")
        < Q(pair["over_diagonal_squared_lo"])
        <= Q(pair["over_diagonal_squared_hi"])
        < Q("0.8084122"),
        "field doubling",
    )
    print("S8 and S16 reductions passed. Amplitude, real components, effects, relative", s)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    opts = ap.parse_args()
    if opts.write:
        cases = {str(n): generate(n) for n in (8, 16)}
        print(cases)
        verify(cases)
        save(FILE, cases)
    verify(load(FILE))
