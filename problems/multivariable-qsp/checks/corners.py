"""Independent Gaussian-integer certificate for the Németh et al. entry.

No imports from the factorizer, circuit code, symbolic libraries or test data.
Equations (11)-(12) of arXiv:2312.09072, with x=a^2, y=b^2.
Each entry is multiplied by 25 sqrt(37*493) a^2 b^2.
"""
from collections import defaultdict
from typing import NamedTuple


class G(NamedTuple):
    r: int
    i: int = 0

    def __add__(a, b):
        return G(a.r + b.r, a.i + b.i)

    def __neg__(a):
        return G(-a.r, -a.i)

    def __sub__(a, b):
        return a + -b

    def __mul__(a, b):
        return G(a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r)

    def bar(a):
        return G(a.r, -a.i)


def check():
    z = G(0)
    p = [[G(222), G(724, -496), G(684, 336)],
         [G(-732, -48), G(1384, -719), G(-732, -48)],
         [G(684, 336), G(724, -496), G(222)]]
    h = [[G(-222), G(-724, 836), G(336, 684)],
         [G(732, 396), z, G(-732, -396)],
         [G(-336, -684), G(724, -836), G(222)]]
    det = defaultdict(lambda: z)
    for i in range(3):
        for j in range(3):
            assert p[i][j] == p[2-i][2-j] and h[i][j] == -h[2-i][2-j]
            for k in range(3):
                for l in range(3):
                    det[i+k, j+l] += (p[i][j] * p[k][l].bar()
                                       - h[i][j] * h[k][l].bar())
    assert len(det) == 25
    assert {k: v for k, v in det.items() if v != z} == {(2, 2): G(625*37*493)}

    # h/2 = (u y^2 + C y - B) x^2 + A (1 - y^2) x + B y^2 - C y - u.
    u, A, B, C = G(111), G(366, 198), G(168, 342), G(362, -418)
    assert h == [[G(2)*v for v in row] for row in [[-u, -C, B], [A, z, -A], [-B, C, u]]]
    assert A != z and u+C-B != z and u-C-B != z  # primitive over C[y]
    d = [z for _ in range(5)]
    for i in range(3):
        for j in range(3):
            d[i+j] += (h[1][i]*h[1][j] - G(4)*h[2][i]*h[0][j])
    assert all(t.r % 4 == t.i % 4 == 0 for t in d)
    d = [G(t.r//4, t.i//4) for t in d]
    assert d == d[::-1] and d[0] != z and d[1] != z
    defect = G(4)*d[0]*(d[2]-G(2)*d[0]) - d[1]*d[1]
    assert defect == G(-353922048000, -586548144000)
    # A square root of this reciprocal quartic would be reciprocal or
    # anti-reciprocal. These alternatives force defect = 0 or d[1] = 0.
    assert h[2][2] == h[2][2].bar() == p[2][2] != z
    for i, j in [(2, 0), (0, 2)]:
        assert h[i][j] != h[i][j].bar()  # distinct monic factors
        assert p[i][j] not in (h[i][j], h[i][j].bar())
        ratio_numerator = p[i][j] * p[2][2].bar()
        assert ratio_numerator.r and ratio_numerator.i
    print('All 25 determinant coefficients pass. Discriminant', d, 'defect', defect)
    print('Both conjugate factors fail on both faces. Both corner ratios have two nonzero parts.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    check()
