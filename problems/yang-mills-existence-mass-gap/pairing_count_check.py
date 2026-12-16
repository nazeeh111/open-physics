"""Finite center spectra with two internal levels and exact disk normalization."""
from fractions import Fraction as Q


def run(q, k):
    # P=(1-e)I+e*constant on q labels, tensored with a two-state
    # positive transfer having second eigenvalue 1-g.
    e = Q(1, 2**(k+8))
    g = Q(1, 2**k)
    disk = 1-e+e/q
    full = sorted([Q(1), 1-g]+[1-e, (1-e)*(1-g)]*(q-1), reverse=True)
    assert sum(v > 1-g/2 for v in full) == q
    assert sum(v == 1 for v in full) == 1
    assert disk > 1-g/2 > disk*(1-g)
    assert 1-disk*(1-g)/disk == g
    assert all(abs(x-y) <= e for x, y in zip(full, [disk]*q+[disk*(1-g)]*q))
    # If the energy hierarchy is reversed, the exact count need not hold.
    failed = sorted([Q(1), 1-e]+[1-g, (1-e)*(1-g)]*(q-1), reverse=True)
    assert sum(v > 1-e/2 for v in failed) != q
    return q


if __name__ == "__main__":
    total = sum(run(q, k) for q in range(2, 13) for k in (2, 8, 16, 32))
    print(f"44 disk normalizations, {total} slow levels, 44 rejected scale reversals")
