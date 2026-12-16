"""Check (4) of the dyadic rotation proof from its integer rows."""

from math import factorial, isqrt

from axes import RHO, C
from witness import ONE, Q, add, exact, height, neg, scale, times

UNIT = 10**15
ZERO = (0, 0)


def harmonics(z, r):
    # Differentiate the Legendre recurrence, then normalize.
    tab = [[ONE]]
    y = [ONE]
    for j in range(1, 22):
        row = []
        for k in range(j + 1):
            v = times(z, tab[j - 1][k]) if k < j else ZERO
            if k:
                v = add(v, scale(tab[j - 1][k - 1], k))
            u = tab[j - 2][k] if k + 1 < j else ZERO
            row.append(scale(add(scale(v, 2 * j - 1), scale(u, 1 - j)), 1, j))
        tab.append(row)
        y.append(neg(times(y[-1], r)))
    for l in range(1, 22, 2):
        for k in range(l + 1):
            n = (2 * l + 1) * (1 + int(k > 0)) * factorial(l - k)
            base = isqrt(n * Q**2 // factorial(l + k))
            yield (l, k), times(times(tab[l][k], y[k]), (base, base + 1))


def verify(archive):
    lines = archive.read("rows142.txt").splitlines()
    assert len(lines) == 143
    basis = [(l, k) for l in range(1, 22, 2) for k in range(l + 1)]
    sin_index = {b: i + len(basis) for i, b in enumerate(b for b in basis if b[1])}
    assert len(basis) + len(sin_index) == 253
    data = [list(map(int, row.split())) for row in lines[1:]]
    cost = 0
    rows = [[ZERO] * 253 for _ in range(35)]
    for j, a, b, c, *u in data:
        assert 0 <= j < 35 and a * a + b * b == c * c and c > 0 and len(u) == 253
        cost += 1 + isqrt(sum(v * v for v in u))
        # Multiplication by the exact complex conjugate phase.
        phi = [(1, 0, UNIT)]
        for _ in range(21):
            x, y, d = phi[-1]
            phi.append((x * a + y * b, y * a - x * b, d * c))
        for i, key in enumerate(basis):
            x, y, d = phi[key[1]]
            t = u[sin_index[key]] if key[1] else 0
            rows[j][i] = add(rows[j][i], scale(ONE, x * u[i] - y * t, d))
            if key[1]:
                k = sin_index[key]
                rows[j][k] = add(rows[j][k], scale(ONE, y * u[i] + x * t, d))
    assert cost < 4 * UNIT
    data = [height(70, j) for j in range(35)]
    assert all(a[0][1] < b[0][0] for a, b in zip(data, data[1:]))
    root = data[-1][0]
    ax = add(
        exact(RHO),
        (
            int((1 - RHO) * Q**3 / root[1] ** 2),
            1 + int((1 - RHO) * Q**3 / root[0] ** 2),
        ),
    )
    for row, (z, r, w) in zip(rows, data, strict=True):
        for i, (key, val) in enumerate(harmonics(z, r)):
            l, k = key
            assert key == basis[i]
            if l == 1:
                multiplier = ax if k == 0 else exact(RHO)
            else:
                multiplier = exact(C[(l - 3) // 2])
            target = times(scale(w, 140), times(val, multiplier))
            row[i] = add(row[i], neg(target))
    error = sum(max(abs(a), abs(b)) for row in rows for a, b in row)
    assert error * 10**12 < 6 * Q
    print("Meridian error scaled up by 10^18", -(-error * 10**18 // Q))
    print("Sum of row norms scaled up by 10^15", cost)
