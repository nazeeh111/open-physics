"""Exact independent diagnostics for the rank-bounded direct-cycle theorem.

Run python3 -BSO rank_check.py. Every inequality is checked with integers or
fractions. For fixed equal-tail count N the polynomial signs are certified
throughout closed intervals by a positive-coefficient substitution.
"""

from fractions import Fraction as F
from itertools import permutations
from math import prod


def need(ok, cause):
    if not ok:
        raise ArithmeticError(cause)


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(p, q, factor=1):
    out = list(p) + [0] * max(0, len(q) - len(p))
    for i, c in enumerate(q):
        out[i] += factor * c
    return trim(out)


def sub(p, q):
    return add(p, q, -1)


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def scale(p, c):
    return trim(c * a for a in p)


def power(p, n):
    out = (1,)
    for _ in range(n):
        out = mul(out, p)
    return out


def value(p, x):
    y = 0
    for a in reversed(p):
        y = y * x + a
    return y


def reduce(p, modulus):
    # Pseudo-remainder. The nonzero scalar paid is harmless for a rank test.
    while len(p) >= len(modulus):
        diff = len(p) - len(modulus)
        p = add(scale(p, modulus[-1]), (0,) * diff + modulus, -p[-1])
    return p


def calibration():
    # Work over the rationals in u=x(1-x) with no evaluation of algebraic roots.
    # For each tested q,k, compute the separated success numerator directly.
    # Its residue modulo s_(2q+1) must span a different line from 1-s_k.
    s = [(2,), (1,)]
    for j in range(2, 44):
        s.append(sub(s[-1], (0,) + s[-2]))
    count = 0
    for q in range(2, 21):
        f = mul(
            add(add(s[2 * q - 1], s[2 * q], -2), s[2 * q + 1]),
            add(add(s[2 * q - 1], s[2 * q], 2), s[2 * q + 1]),
        )
        expected = (0,) * (2 * q - 3) + (-1, 4, 4, -16)
        need(reduce(sub(f, expected), s[2 * q + 1]) == (0,), q)
        w = (1,)
        for m in range(1, 21):
            w = reduce(mul(w, f), s[2 * q + 1])
            z = reduce(sub((1,), s[2 * m]), s[2 * q + 1])
            w = w + (0,) * (q - len(w))
            z = z + (0,) * (q - len(z))
            need(any(w[i] * z[j] != w[j] * z[i] for i in range(q) for j in range(i)), (q, m))
            w = trim(w)
            count += 1
    print("binary calibration residue pairs", count)


# r(z)=z*w_ab(z) at q=2, with 00,10,01,20,11,02 in that order.
sites = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))
rows = {
    s: (0,) * (5 - 2 * sum(s)) + mul(power((1, -1), 2 * s[0]), power((1, 1), 2 * s[1]))
    for s in sites
}


def jacobian():
    matrix = []
    for (a, b), r in rows.items():
        dr = tuple(i * r[i] for i in range(1, len(r)))
        deriv = [10**4 * value(dr, F(i, 10)) for i in range(1, 5)]
        col = 10**5 * sum(value(r, F(i, 10)) for i in range(1, 5))
        row = [v - deriv[-1] for v in deriv[:-1]] + [col, a * col, b * col]
        need(all(x.denominator == 1 for x in row), row)
        matrix.append(list(map(int, row)))
    total = 0
    for perm in permutations(range(6)):
        inversions = sum(perm[i] > perm[j] for i in range(6) for j in range(i + 1, 6))
        total += (-1) ** inversions * prod(matrix[i][v] for i, v in enumerate(perm))
    need(total % 17 == 1, total)
    print("scaled rank-four calibration Jacobian", total, "mod 17", total % 17)


def tables(m):
    # i,j count the rows 20,02, and p counts 11.
    for p in range(m):
        r = m - p
        for i in range(r // 2 + 1):
            for j in range(r // 2 + 1):
                counts = (p + i + j, r - 2 * i, r - 2 * j, i, p, j)
                need(
                    sum(counts) == 2 * m
                    and all(sum(v[s] * c for v, c in zip(sites, counts)) == m for s in (0, 1)),
                    counts,
                )
                yield counts, r


def diag(B, N):
    # x=(a+b*t)/(c*(1+t)), y=(c-a+(c-b)*t)/(c*(1+t)).
    # Every marginal has the same positive denominator N^4*c^5*(1+t)^5.
    a, b, c = B
    x = (a, b)
    y = (c - a, c - b)
    one = (c, c)
    top = {}
    tail = {}
    for index, r in rows.items():
        A = T = (0,)
        for i, coeff in enumerate(r):
            if coeff:
                A = add(A, mul(power(x, i), power(one, 5 - i)), N**4 * coeff)
                T = add(T, mul(power(y, i), power(one, 5 - i)), N ** (5 - i) * coeff)
        top[index], tail[index] = A, T
    return top, tail, power(one, 5)


def signed_marginals(B, N, max_m):
    top, tail, base = diag(B, N)
    R = {i: add(top[i], tail[i]) for i in sites}

    # Raw unscaled numerators. T is the sum over constant words.
    # N^(k-1) times the constant word on the large atom, plus the total tail
    # values multiplied together, clears the remaining 1/N^(k-1) denominator.
    def test(m):
        k = 2 * m
        n = N ** (k - 1)
        signal = add(
            scale(power(mul(top[(0, 0)], top[(1, 1)]), m), n),
            power(mul(tail[(0, 0)], tail[(1, 1)]), m),
        )
        paired = scale(power(mul(R[(0, 0)], R[(1, 1)]), m), n)
        mixed = sub(paired, signal)
        need(len(mixed) == 5 * k + 1 and min(mixed) > 0, (B, N, m, "mixed"))
        # 1/8 upper bound via ordinary product.
        margin = sub(scale(power(base, 2), N**8), scale(mul(R[(0, 0)], R[(1, 1)]), 8))
        need(
            len(margin) == 11 and min(margin) > 0,
            (B, N, "product"),
        )
        for c, r in tables(m):
            competitor = (n,)
            for j, v in enumerate(c):
                if v:
                    competitor = mul(competitor, power(R[sites[j]], v))
            for sign in (-1, 1):
                gap = sub(
                    scale(add(competitor, signal, sign), 4 * 16**r),
                    scale(add(paired, signal, sign), 5),
                )
                need(len(gap) == 5 * k + 1 and min(gap) > 0, (B, N, m, c, sign))
                yield 1

    return sum(sum(test(m)) for m in range(2, max_m + 1))


def derivative(p):
    return trim(i * p[i] for i in range(1, len(p)))


def transform(p):
    # Closed interval [7/10,9/10].
    out = (0,)
    for i, v in enumerate(p):
        out = add(out, mul(power((7, 9), i), power((10, 10), len(p) - 1 - i)), v)
    return out


def maximum(N):
    # N=0 denotes the diffuse limit. Prove strict concavity on this interval.
    eps = F(1, N * N) if N else F(0)
    p = add((0, 0, 0, 0, 0, 1), power((1, -1), 5), eps**2)
    q = add(add(p, (1,)), add((0, 0, 0, 1), power((1, -1), 3), eps), -2)
    D = mul(p, q)
    d = derivative(D)
    a, b = F(7, 10), F(9, 10)
    need(value(d, a) > 0 > value(d, b) and max(transform(derivative(d))) < 0, N)
    for _ in range(120):
        c = (a + b) / 2
        if value(d, c) > 0:
            a = c
        else:
            b = c
    low = value(D, a)
    high = low + value(d, a) * (b - a)
    need(0 < low < high, (N, low, high))
    return a, b, low, high


def correction():
    a, b, lo, hi = maximum(0)
    C0, C1 = 2 * a**5 * (1 - b) ** 3 / hi, 2 * b**5 * (1 - a) ** 3 / lo
    count = 0
    last = 0
    for N in [1, 2, 3, 5, 8, 16, 32, 64, 256, 1024, 4096, 65536]:
        x, y, L, H = maximum(N)
        need(last < L < H < lo and max(abs(x - b), abs(y - a)) * N * N < 1, N)
        last = H
        # 0<r-r²/2 <= log(1+r) <= r for 0<r<1.
        r, t = lo / H - 1, hi / L - 1
        need(
            0 < r < t < 1
            and -1 < N**4 * (r - r * r / 2 - C1 / N**2) < N**4 * (t - C0 / N**2) < 1,
            N,
        )
        count += 1
    print("certified maximizer and per-pair correction cases", count)
    print("floor of 10^12 times leading coefficient", int(C0 * 10**12))
    need(int(C0 * 10**12) == int(C1 * 10**12), "coefficient")


def averaging():
    count = 0
    for d in range(7, 20):
        for head in range((7 * d + 9) // 10, (9 * d) // 10 + 1):
            x = F(head, d)
            if x >= F(9, 10) or x <= F(7, 10):
                continue
            for i in range(d - head + 1):
                for j in range(i + 1, d - head - i + 1):
                    a, b = F(i, d), F(j, d)
                    t = a + b
                    c = t / 2
                    rest = 1 - x - t
                    state = [x, a, b, rest]
                    after = [x, c, c, rest]

                    def moment(v, j):
                        return sum(s**j for s in v)

                    def U(v):
                        u = moment(v, 5)
                        return u * (1 - 2 * moment(v, 3) + u)

                    d3 = moment(state, 3) - moment(after, 3)
                    d5 = moment(state, 5) - moment(after, 5)
                    need(
                        d3 / d5 == 12 / (5 * (2 * t * t + (a - b) ** 2))
                        and U(after) > U(state),
                        state,
                    )

                    def signal(v, m):
                        return sum((s**6 * (1 - s * s) ** 2) ** m for s in v)

                    for m in (1, 2, 5, 8):
                        need(signal(after, m) < signal(state, m), state)
                        count += 1
    print("strict finite averaging checks", count)


if __name__ == "__main__":
    calibration()
    jacobian()
    averaging()
    correction()
    print(
        "continuous signed comparisons",
        sum(signed_marginals((28, 35, 40), N, 8) for N in (1, 2)),
    )
