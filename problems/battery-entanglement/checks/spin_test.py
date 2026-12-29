"""Exact checks on actual spinors with integer real and imaginary amplitudes."""

from math import prod
from random import Random

from ordered import require, reversals, verify


def spinor_moments(m, u):
    # Jordan-Wigner generators labelled by their bit flip and sign masks.
    # Relative phases are irrelevant for the squared modulus.
    out = []
    for s in range(1 << m):
        flip = phase = 0
        for i in range(m):
            if (s >> i) & 1:
                flip ^= 1 << (i // 2)
                phase ^= (1 << ((i + 1) // 2)) - 1
        amp = sum(
            ((u[v ^ flip].conjugate() * a) * (-1) ** ((v & phase).bit_count()))
            for v, a in enumerate(u)
        )
        # These small Gaussian integers are exactly representable.
        out.append(int(amp.real) ** 2 + int(amp.imag) ** 2)
    return out


def check_signs(q, m):
    p = [(-1) ** (s.bit_count() // 2) * x for s, x in enumerate(q)]
    for i in range(m):
        for a in range(1 << m):
            if a & (1 << i):
                b = a ^ (1 << i)
                p[b], p[a] = p[b] + p[a], p[b] - p[a]
    require(min(p) >= 0 and sum(p) == (1 << m) * q[0], "sign probabilities")
    require(
        all(not x or (m - 2 * z.bit_count()) % 8 == 0 for z, x in enumerate(p)),
        "quarter turn",
    )


def transform(q, m):
    sums = q.copy()
    for i in range(m):
        for a in range(1 << m):
            if a & (1 << i):
                sums[a] += sums[a ^ (1 << i)]
    d = [
        (q[0] << sum((v >> i) & 3 == 3 for i in range(0, m, 2))) - y
        for v, y in enumerate(sums)
    ]
    for v in range(1 << m):
        for w, sign in reversals(v, m):
            d[w] -= d[v] * sign
    return d


def evaluate_basis(v, x, scale):
    # Eliminate adjacent 10s directly, independently of the stack routine.
    digits = [(x[i], (v >> i) & 1) for i in range(len(x))]
    value = 1
    while True:
        i = next(
            (i for i in range(len(digits) - 1) if digits[i][1] > digits[i + 1][1]), None
        )
        if i is None:
            break
        value *= scale * (digits[i][0] - digits[i + 1][0])
        del digits[i : i + 2]
    return value * prod(a if bit else scale - a for a, bit in digits)


def check(m, rng):
    n = 1 << (m // 2)
    x = sorted((rng.randrange(21) for _ in range(m)), reverse=True)
    g = [evaluate_basis(v, x, 20) for v in range(1 << m)]
    w = [
        prod(a if (v >> i) & 1 else 20 for i, a in enumerate(x)) for v in range(1 << m)
    ]
    bound = prod(400 + a * b for a, b in zip(x[::2], x[1::2]))
    for kind in range(6):
        if kind == 0:
            u = [int(i == 0) for i in range(n)]
        elif kind == 1:
            u = [
                int(i in (0, n - 1)) if (m // 2) % 2 == 0 else int(i in (0, n - 2))
                for i in range(n)
            ]
        else:
            u = [
                complex(rng.randrange(-3, 4), rng.randrange(-3, 4))
                if i.bit_count() % 2 == kind % 2
                else 0
                for i in range(n)
            ]
        q = spinor_moments(m, u)
        require(sum(q) == n * q[0], "word orthogonality")
        check_signs(q, m)
        d = transform(q, m)
        require(min(d) >= 0, "coefficients")
        actual = q[0] * bound - sum(a * b for a, b in zip(w, q))
        require(actual == sum(a * b for a, b in zip(g, d)), "ordered expansion")
        require(actual >= 0 and (kind != 0 or actual == 0), "paired benchmark")
    print(m, "generators, six spinors, integer checks passed")


if __name__ == "__main__":
    rng = Random(208181)
    for m in (4, 6, 8, 10, 12):
        check(m, rng)
    try:
        verify([[2, 3]], [2, 4], 1, [(2, 1)])
    except ArithmeticError:
        print("Corrupted identity rejected")
    else:
        raise ArithmeticError("negative control")
