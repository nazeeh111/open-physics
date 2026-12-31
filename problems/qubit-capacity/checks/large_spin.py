"""Exact extensions on six symmetric input spaces.

Reconstruct every pole probability. Only integer and rational operations
are needed, with no SDP solver or floating-point computation.
"""
import json
from fractions import Fraction
from math import comb, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")

CASES = {8: (31, 169), 9: (31, 169), 14: (61, 339), 15: (61, 339),
         17: (3, 17), 18: (3, 17)}


def unpack(tag):
    """Return output spins doubled, ancilla size, singlet count, amplitudes."""
    b, c, d, k, *extra = tag
    if isinstance(k, list):
        h, = extra
        assert 0 <= h <= c and d >= 0
        lo, hi = max(0, d-c+h), min(d, b-h)
        assert len(k) == hi-lo+1 and k and all(type(a) is int for a in k)
        return b, c, d, h, list(enumerate(k, lo))
    if extra:
        z, = extra
        assert 0 <= d <= c and 0 < k < z
        return b, c, d, 0, [(u, comb(d, u)*k**u*(z-k)**(d-u)) for u in range(d+1)]
    assert 0 <= d <= b and 0 <= k <= c
    return b, c, d+k, 0, [(d, 1)]


def column(n, labels, tag):
    b, c, d, h, coeff = unpack(tag)
    assert 0 <= c <= b <= n and (n-b) % 2 == (n-c) % 2 == 0
    assert 0 <= b+c-d-2*h <= n
    assert all(0 <= u <= b-h and 0 <= d-u <= c-h for u, _ in coeff)
    data = dict.fromkeys(labels, Fraction(0))
    for i in range(b+1):
        for j in range(c+1):
            if not 0 <= i+j-h <= d:
                continue
            amp = sum((-1)**r * comb(h, r) * w * comb(u, i-r) * comb(d-u, j-h+r)
                      for u, w in coeff if w
                      for r in range(max(0, h-j), min(h, i)+1))
            mass = Fraction(amp**2, comb(b, i)*comb(c, j)*comb(d, i+j-h))
            data[b, i] += mass
            data[c, j] += mass
    scale = lcm(*(v.denominator for v in data.values()))
    return [int(data[x]*scale) for x in labels]


def mixture(columns, target):
    """Bareiss elimination with exact divisibility and an independent residual."""
    size = len(target)
    assert size == len(columns) and all(len(x) == size for x in columns)
    rows = list(map(list, zip(*columns, target)))
    den = 1
    for i in range(size):
        k = next(j for j in range(i, size) if rows[j][i])
        rows[i], rows[k] = rows[k], rows[i]
        pivot = rows[i][i]
        for j in range(i+1, size):
            for h in range(i+1, size+1):
                value = rows[j][h]*pivot - rows[j][i]*rows[i][h]
                rows[j][h], remainder = divmod(value, den)
                assert remainder == 0
        den = pivot
    weights = [Fraction(0)]*size
    for i in reversed(range(size)):
        term = sum(rows[i][j]*weights[j] for j in range(i+1, size))
        weights[i] = (Fraction(rows[i][-1])-term)/rows[i][i]
    assert all(w > 0 for w in weights)
    for row, expected in zip(zip(*columns), target):
        assert sum(c*w for c, w in zip(row, weights)) == expected
    return weights


def verify(n, tags):
    x, y = CASES[n]
    labels = [(b, i) for b in range(n, -1, -2) for i in range(b+1)]
    target = []
    for b, i in labels:
        k = (n-b)//2
        multiplicity = comb(n, k) - (comb(n, k-1) if k else 0)
        target.append(multiplicity*x**(k+i)*y**(n-k-i))
    assert sum(target) == (x+y)**n
    weights = mixture([column(n, labels, tag) for tag in tags], target)
    print(f"n={n}, t={Fraction(y-x, x+y)}, {len(weights)} positive weights, zero residual",
          flush=True)


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("spin_columns.json").read_text())
    assert set(data) == {str(n) for n in CASES}
    for n in CASES:
        verify(n, data[str(n)])
