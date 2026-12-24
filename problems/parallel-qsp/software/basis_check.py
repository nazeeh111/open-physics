"""Independent signed-dictionary certificates. No simplex or solver imports."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt, lcm

from verify import convolution, integer, require


@lru_cache(maxsize=8192)
def packing(word, k):
    """Try makespans in order, depth-first packing, prune interchangeable loads."""
    if not word:
        return 0
    if len(word) <= k:
        return max(word)
    start = max(max(word), (sum(word)+k-1)//k)
    if max(word) == 1:
        return start

    def feasible(j, slots):
        if j < 0:
            return True
        if word[j] == 1:
            return sum(slots) >= j+1
        used = set()
        for i, room in enumerate(slots):
            if room >= word[j] and room not in used:
                updated = list(slots)
                updated[i] -= word[j]
                if feasible(j-1, updated):
                    return True
                used.add(room)
        return False

    for load in range(start, sum(word)+1):
        if feasible(len(word)-1, [load]*k):
            return load
    raise ArithmeticError("no packing")


def legal_masks(k, h):
    """Feasible loads. For three bins the second load uses radix 2*h+1."""
    masks = [0]*(k*h+1)
    stride = 2*h+1
    for a in range(h+1):
        for b in range(h+1 if k == 3 else 1):
            bit = 1 << (a+stride*b)
            for c in range(h+1):
                masks[a+b+c] |= bit
    return masks


@lru_cache(maxsize=128)
def all_words(k, h, vec, den, scale):
    """Check the dual on every packable word by exact integer convolution.

    For a partial multiset with sum s and length l, keep the relevant
    coefficients of Y(X) * prod(1+X^a)^2, centered at degree k*h+s.
    The initial symmetric Y has middle weight 2*vec[0] and paired weights
    vec[j]. Shift each by offset for nonnegativity. Digits cannot carry
    since every step multiplies their maximum by at most 4 and l <= k*h.
    """
    n = k*h
    row = list(reversed(vec[1:]))+[2*vec[0]]+list(vec[1:])
    offset = max(map(abs, row))
    bits = max(1, (2*offset).bit_length()+2*n)
    encoded = sum((x+offset) << (bits*i) for i, x in enumerate(row))
    masks = [(1 << ((2*j+1)*bits))-1 for j in range(n+1)]
    price = [isqrt((1+d)*scale**2) if scale > 1 else 1 for d in range(h+1)]
    legal = legal_masks(k, h) if k in (2, 3) else None

    def visit(word, room, value, possible, mass):
        # Every feasible word occurs once, formed by appending letters
        # in descending order. Any prefix of a feasible word also fits.
        if legal is None and packing(word, k) > h:
            return 0
        digit = (value >> (room*bits)) & masks[0]
        dot = abs(digit - mass*offset)
        low = max(word[-1] if word else 0, h-room//k)
        if dot > 2*den*mass*price[low]:
            require(dot <= 2*den*mass*price[packing(word, k)], "infeasible full dual")
        count = 1
        for a in range(1, min(room, word[0] if word else h)+1):
            feasible = possible
            if legal is not None:
                feasible |= possible << a
                if k == 3:
                    feasible |= possible << ((2*h+1)*a)
                feasible &= legal[n-room+a]
                if not feasible:
                    continue
            # Multiply by (1+X^a)^2 and retain only reachable digits.
            jump = bits*a
            child = (value+(value << (jump+1))+(value << (2*jump))) >> (2*jump)
            count += visit((a,)+word, room-a, child & masks[room-a], feasible, 4*mass)
        return count
    return visit((), n, encoded, 1, 1)


@lru_cache(maxsize=32768)
def frequencies(word):
    """Autocorrelation of a subset-count table, unlike the solver's random walk."""
    # prod (1+z^j)(1+z^-j) = 4^length prod T_j(cos(theta))^2, z=exp(2i theta).
    a = [1]
    for j in word:
        a = [b+c for b, c in zip(a+[0]*j, [0]*j+a)]
    return tuple(sum(x*y for x, y in zip(a, a[i:])) for i in range(len(a)))


@lru_cache(maxsize=512)
def square(j):
    """T_j^2 = (T_{2j}+1)/2 by the polynomial recurrence."""
    a, b = [1], [0, 1]
    for _ in range(2*j):
        c = [0]+[2*v for v in b]
        for i, v in enumerate(a):
            c[i] -= v
        a, b = b, c
    a[0] += 1
    return [x//2 for x in a]


def identity(poly, k, data):
    """Replay the primal in ordinary power coordinates."""
    total, depth, norm, support = [Q(0)], 0, Q(0), {}
    for letters, c in data:
        w = tuple(integer(x, 1) for x in letters)
        require(tuple(sorted(w)) == w and w not in support, "inconsistent word")
        a = Q(c)
        require(a != 0, "zero column")
        support[w] = a
        p = [1]
        for j in w:
            p = convolution(p, square(j))
        total.extend([Q(0)]*max(0, len(p)-len(total)))
        for j, coef in enumerate(p):
            total[j] += a*coef
        norm += abs(a)
        depth = max(depth, packing(w, k))
    while len(total) > 1 and total[-1] == 0:
        total.pop()
    require(total == poly, "signed polynomial identity failed")
    return support, norm, depth


def weighted_cost(support, k):
    """Outward rational brackets for the optimal net cost of this mixture."""
    unit = 1 << 40
    lower = upper = 0
    for w, coef in support.items():
        t = (1+packing(w, k))*unit**2
        a = isqrt(t)
        lower += abs(coef)*a
        upper += abs(coef)*(a+int(a*a != t))
    return (lower/unit)**2, (upper/unit)**2


def verify_lp(poly, k, h, weighted, proof):
    require(proof["weighted"] is weighted and integer(proof["depth"]) == h,
            "incorrect cost or dictionary")
    support, norm, depth = identity(poly, k, proof["coefficients"])
    require(depth <= h, "invalid primal depth")
    y = list(map(Q, proof["dual"]))
    require(len(y) == h*k+1, "incorrect dual dimension")
    den = lcm(*(a.denominator for a in y))
    vec = [int(a*den) for a in y]
    scale = 2**24 if weighted else 1
    # Strong duality checked via signed tightness on every nonzero coefficient.
    count = all_words(k, h, tuple(vec), den, scale)
    for w in support:
        c = isqrt((1+packing(w, k))*scale**2) if weighted else 1
        rhs = den*c*4**len(w)
        dot = sum(u*v for u, v in zip(frequencies(w), vec))
        require(dot == (rhs if support[w] > 0 else -rhs), "primal and dual disagree")
    if weighted:
        lower = sum((abs(c)*isqrt((1+packing(w, k))*scale**2)
                     for w, c in support.items()), Q(0))/scale
        return (lower**2, weighted_cost(support, k)[1]), depth, count
    return (norm, norm), depth, count
