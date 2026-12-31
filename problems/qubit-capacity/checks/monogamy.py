"""Exact coefficient checks of the two-copy swap and determinant identities."""
from collections import Counter
from itertools import permutations, product


def swap(col, mask):
    x, y = divmod(col, 8)
    change = (x ^ y) & mask
    return (x ^ change)*8 + (y ^ change)


def multiply(a, b, coefficient, out, hermitian):
    for i, v in a.items():
        for j, w in b.items():
            if hermitian:
                key = (i, j)
            else:
                key = tuple(sorted((i//8, i%8+8, j//8, j%8+8)))
            out[key] += v*w*coefficient


# Each coordinate has coefficients in the x_i y_j basis.
if not __debug__:
    raise RuntimeError("run with assertions enabled")
pairs = list(product(range(4), repeat=2))
L = {(i, j): Counter() for i, j in pairs}
J = Counter()
eps = ((0, 1), (-1, 0))
for i, j in pairs:
    J[i, j] = eps[i//2][j//2]*eps[i%2][j%2]
    for a in (0, 1):
        col = 8*(4*a+i)+4*(1-a)+j
        L[i, j][col] += 1-2*a
        L[j, i][col] += 1-2*a
z = Counter(L[0, 3])
z.subtract(L[1, 2])
assert all(sum(J[k]*L[k][i] for k in pairs) == 2*z[i] for i in range(64))

# Compare 2 (I-S_A) (S_B+S_C) with L*L - 2 z*z.
out = Counter()
for col in range(64):
    for mask, weight in ((2, 2), (1, 2), (6, -2), (5, -2)):
        out[swap(col, mask), col] += weight
assert sum(bool(v) for v in out.values()) == 112
for u in L.values():
    multiply(u, u, -1, out, True)
multiply(z, z, 2, out, True)
assert all(out[i, j] == 0 for i in range(64) for j in range(64))
print("Two-copy swap identity verified on all 4096 entries")

out = Counter()
for a, b, c, d in product(range(4), repeat=4):
    if (s := J[b, c]*J[d, a]):
        multiply(L[a, b], L[c, d], s, out, False)
multiply(z, z, -2, out, False)
assert sum(bool(v) for v in out.values()) == 36
for keep_b in (True, False):
    for perm in permutations(range(4)):
        term = []
        for row, col in enumerate(perm):
            a, u = divmod(row, 2)
            i, v = divmod(col, 2)
            b, c = (u, v) if keep_b else (v, u)
            term.append(8*i+4*a+2*b+c)
        parity = sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])
        out[tuple(sorted(term))] -= 4*(-1)**parity
    if keep_b:
        assert any(out.values())  # omitting the second determinant must fail
assert not any(out.values())
print("Two determinants verified as a polynomial in 16 commuting variables")
