#!/usr/bin/env python3
"""Exact checks of a binary path tree and a weighted polynomial with nested scales."""
from fractions import Fraction as F
from examples import logarithm, plus, times, require


def binary(d):
    """Prefix intervals certify all joins and the first eligible node on each path."""
    require(d >= 4 and d % 2 == 0)
    size = 1 << d
    r = size + 1
    B = r**10
    m = 4*r*r
    T = 2*(m*size + 2) + 1
    require(T >= r**3 and T % 2 == 1 and 5*r > 4*r + 1)
    require(F(5, 4) + F(B, 4*(B-1)) < 2-F(1, 10*r))
    key = int('01' * (d//2), 2)
    q = [0] * size
    increases = [0] * size
    changes = 0
    # A path starts at the root or at a prefix ending in digit one.
    for level in range(d-1):
        n = level+1
        spacing = F(1, 4*B**level)
        tail = sum(F(1, 4*B**j) for j in range(n, d))
        gap = spacing-tail
        v = F(8, B**n)
        require(tail < v < gap)
        # H_C² is at most the larger of one and the second term below.
        H2 = max(F(1), F(m+2, T) / gap**2)
        require(m*r**40 >= T*v*v*H2)
        starts = [0] if level == 0 else range(1, 1 << level, 2)
        for prefix in starts:
            first = prefix << (d-level)
            last = first + (1 << (d-n)) - 1
            a = key if first <= key <= last else last
            b = first
            require(a != b and 0 <= a < size and 0 <= b < size)
            q[a] += 2
            q[b] -= 2
            increases[a] += 1
            changes += 1
    require(sum(q) == 0 and changes == size//4)
    require(all(x % 2 == 0 and abs(x) * 2 <= m for x in q))
    require(increases[key] == max(increases) == d//2 and q[key] == d)
    print('binary', d, r, T, changes, increases[key], q[key])


def round_bits(log_value):
    """Round a natural logarithm enclosure, converted to bits, to three decimals."""
    quotients = [F(x, y) for x in log_value for y in logarithm(2)]
    lo = (min(quotients)*1000+F(1, 2)) // 1
    hi = (max(quotients)*1000+F(1, 2)) // 1
    require(lo == hi)
    return ('-' if lo < 0 else '') + f'{abs(lo)//1000}.{abs(lo)%1000:03d}'


def shells(k):
    r = 2*k+1
    B = r**10
    first = 4*r*12**(k-1)
    b = 1024*first
    T = b + 2*((12*first - 4*r)//11) + 1
    require(T % 2 == 1 and T >= r**3)
    # All nonzero roots in [7/10,7/5], with the required radial margins.
    require(F(7, 10)+F(1, 10*r) < F(3*b, 4*T))
    require(F(5*b, 4*T) < F(7, 5)-F(1, 10*r))
    j = 1
    while 15*b*B > 28*T*4**(j+1):
        j += 1
    require(1 < j < k)
    depth = 0
    while 10*b*B**depth <= 28*T*4**k:
        depth += 1
    # At level one the connected central block consists of indices j through k.
    # On either side the nearest gap to shell i<j is 3b/(T*4^(i+1)).
    # The left carrier has multiplicity h_j+2. The exterior maximum at each shell
    # has multiplicity h_i. The two innermost exponents are h_k-1 and h_k.
    mass = first // 12**(j-1)
    require(4*r-1 >= r and mass+2 < 12*mass-1)
    capacity = (mass+2)*r**40*B**2
    require(capacity >= 64*T)
    outside = mass
    for i in range(j-1, 0, -1):
        outside *= 12
        require(capacity * 900*b*b >= 64*49*outside*16**(i+1)*T*T)
    require(outside == first)
    # The correction from zero is +1 after the first sign and parity change.
    # A transfer from the outer carrier to the left inner site changes the
    # signed log by exactly -4(k-j) bits.
    before2 = plus(logarithm(T), times(-2, logarithm(b)), times(4*(k-1), logarithm(2)))
    after2 = plus(before2, times(-8*(k-j), logarithm(2)))
    require(before2[0] > 0 and after2[1] < 0)
    # The innermost pair alone bounds curvature / T from below.
    require(2*(4*r)*T*16**k*1000*3**k > 4**k*b*b)
    require(T < 1027*first)
    before = round_bits((before2[0]//2, -((-before2[1])//2)))
    after = round_bits((after2[0]//2, -((-after2[1])//2)))
    print('shells', k, r, depth, j, k, before, after)


if __name__ == '__main__':
    print('family d sites population changes max-increases special-deficit')
    for d in range(4, 17, 2):
        binary(d)
    print('family k sites depth increase-shell decrease-shell before-bits after-bits')
    for k in (64, 128, 256, 512, 1024, 2048):
        shells(k)
