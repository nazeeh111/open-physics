"""Select a short, low-energy block with small centered slope sum."""

from fractions import Fraction as F


def choose(n, m, masses, counts, slopes):
    """Return expanded indices, or None to use the scalar algorithm."""
    if any(v is None for v in masses):
        return None
    u = sum(v * c for v, c in zip(masses, counts))
    if not 0 < u < F(1, 144):
        return None
    alpha = F(m, n)
    r = F(1)
    while (r / 2) ** 3 >= alpha * u:
        r /= 2
    if 64 * alpha >= r:
        return None
    mean = sum(s * c for s, c in zip(slopes, counts)) / n
    small = []
    pos, neg = [], []
    energy = []
    y = []
    for w, mass, copies in zip(slopes, masses, counts):
        i = len(y)
        t = w - mean
        ids = range(i, i + copies)
        energy.extend([mass] * copies)
        y.extend([t] * copies)
        if abs(t) * m <= r * r and mass * m <= r * r:
            small.extend(ids)
            if len(small) >= m:
                return small[:m]
        if mass <= 64 * r * r:
            (pos if t >= 0 else neg).extend(ids)
    path = []
    total = F()
    while pos or neg:
        if total == 0:
            group = pos if pos else neg
        else:
            group = neg if total > 0 else pos
        if not group:
            break
        j = group.pop()
        path.append(j)
        total += y[j]
    if 2 * len(path) <= n:
        raise ArithmeticError("short walk")
    length = int(1 / r) * m
    start = min(
        range(0, len(path) - length + 1, length),
        key=lambda j: sum(energy[i] for i in path[j : j + length]),
    )
    sums = [(F(), start)]
    total = F()
    for j in range(start, start + length, m):
        total += sum(y[i] for i in path[j : j + m])
        sums.append((total, j + m))
    sums.sort()
    _, i, j = min((t - s, i, j) for (s, i), (t, j) in zip(sums, sums[1:]))
    return path[min(i, j) : max(i, j)]
