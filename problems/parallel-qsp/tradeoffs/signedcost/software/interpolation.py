"""Check the Lobatto identities and exceptional assignments over the rationals.

These are finite diagnostics for the proof, independent of the solver.
The averaged powers are evaluated symbolically by a binomial identity.
"""

from fractions import Fraction as F
from math import comb


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def cheb(n):
    a, b = [1], [0, 1]
    for _ in range(1, n):
        c = [0] + [2 * x for x in b]
        for j, x in enumerate(a):
            c[j] -= x
        a, b = b, c
    return b


def h_polys(n):
    # t = z^2.  Evaluate h in descending coefficient order from
    # h_{j-1}(t) + t h_j(t) = 2j c_j.
    c = list(map(abs, cheb(n)[::2]))
    k = n // 2
    h = [[] for _ in range(k + 1)]
    for j in range(k, 0, -1):
        h[j - 1] = [2 * j * c[j]] + [-a for a in h[j]]
    return h


def monomials(n):
    k = n // 2
    h = h_polys(n)
    unit = 4**n
    # The trapezoidal average of (-1)^j z_j^(2r) at the Lobatto nodes
    # selects the two frequencies +n and -n for 0 <= r <= n.
    averages = [
        0 if r < k else 2 * comb(2 * r, r - k) * 4 ** (n - r) for r in range(n + 1)
    ]
    tests = 0
    for m in range(1, k + 1):
        # n L_m = h_{m-1} + h_m. For the derivative term the endpoint
        # multiplier 1-z^2 is zero, so the same formula works there.
        value = [a + b for a, b in zip(h[m - 1], h[m] + [0], strict=True)]
        for ell in range(k + 1):
            want = (-1) ** (k - m) * unit * n if ell == m else 0
            tested = sum(c * averages[ell + j] for j, c in enumerate(value))
            check(tested == want, ("value", n, m, ell))
            tests += 1
            if ell:
                tested = (2 * ell - 1) * sum(
                    c * (averages[ell + j] - averages[ell - 1 + j])
                    for j, c in enumerate(h[m - 1])
                )
                check(tested == (2 * m - 1) * want, ("derivative", n, m, ell))
                tests += 1
    return tests


def row(n, z2):
    h = [sum(v * z2**i for i, v in enumerate(p)) for p in h_polys(n)]
    L = [F(h[j] + h[j + 1], n) for j in range(n // 2)]
    M = [F(h[j], 2 * j + 1) for j in range(n // 2)]
    return L, M


def small(n, z2, shift, g, excess=F(1), bonus=F(0)):
    # shift[j] moves part of load j+1 one place to its left.
    L, M = row(n, z2)
    t = {4: F(5, 8), 6: F(2, 3), 8: F(0)}[n]
    end, _ = row(n, F(1))
    u = t * end[0] / end[1]
    M[0] = (1 - t) * M[0] + u * M[1]
    for j, amount in enumerate(shift):
        check(0 <= amount <= M[j + 1], "transfer too large")
        M[j] += amount
        M[j + 1] -= amount
    check(all(m <= g * l for m, l in zip(M, L, strict=True)), "capacity")
    W = sum(L)
    C = W + max(0, t * L[0] - u * L[1]) * excess
    if z2:
        lhs = g * g * W * W * (1 - z2) + C * C * z2
        check(lhs <= (W + bonus) ** 2, "pair bound")
        if n == 4 and bonus == 0:
            check(lhs < W**2, "strict width-two inequality")
    elif n == 6:
        check(L[-1] - M[-1] >= 9, "insufficient reserve")
    elif n == 8:
        check(L[-1] > M[-1], "no strict spare capacity")


def main():
    count = sum(monomials(n) for n in range(4, 129, 2))
    print(count, "normalized value and derivative identities, widths 2 through 64.")
    small(4, F(0), [F(8, 3)], 1)
    small(4, F(1, 2), [F(11, 3)], F(7, 8), F(2, 3))
    small(4, F(1, 2), [F(11, 3)], F(7, 8), F(1), F(1, 2))
    small(6, F(0), [16, 16], 1)
    small(6, F(1, 4), [4, 9], F(19, 20))
    small(6, F(3, 4), [0, 9], F(19, 20))
    small(8, F(0), [0, 7, 19], 1)
    for n in range(8, 129, 2):
        for d in range(2, n, 2):
            check(d * n * (d + 1) <= (d - 1) * (n * n + d), "interior comparison")
        if n > 8:
            cap = 2 ** (n - 1) * (F(n - 6, 4 * (n - 3)) - F(1, n - 1))
            check(cap >= F(3 * n, 2), "reserve at zero")
    print("Exceptional loads, transfers, pair inequalities and finite reserves passed.")


if __name__ == "__main__":
    main()
