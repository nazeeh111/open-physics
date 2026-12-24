"""Independent angle and sector checks. Run with Python 3.11 or later."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import gzip
import json

if not __debug__:
    raise SystemExit("Use Python without -O")

N = 10**7
D = 128  # denominator of the rectangle grid
bits = range(2)
addr = range(4)
truth = tuple(t for t in product(bits, repeat=4) if sum(t) == 2)
assert ["".join(map(str, t)) for t in truth] == ["0011", "0101", "0110", "1001", "1010", "1100"]
parity = (2, 2)
all_pairs = set(product(range(len(truth)), repeat=2))


def paired(fg, x):
    return 2 * truth[fg[0]][x] + truth[fg[1]][x]


def permute(fg, perm):
    # Transform both the address and the ordered pair of outputs.
    mapped = [None] * 4
    for x in addr:
        mapped[perm[x]] = perm[paired(fg, x)]
    return tuple(truth.index(tuple((v >> shift) & 1 for v in mapped)) for shift in (1, 0))


shifts = [tuple(x ^ h for x in addr) for h in addr]
group = shifts + [tuple(p[x] for x in (0, 2, 1, 3)) for p in shifts]
assert len(set(group)) == 8
assert all(tuple(a[b[x]] for x in addr) in group for a in group for b in group)
orbits = defaultdict(set)
for fg in all_pairs:
    orbits[min(permute(fg, p) for p in group)].add(fg)
assert len(orbits) == 11 and orbits[parity] == set(product((2, 3), repeat=2))
for a, b in product(all_pairs, repeat=2):
    if a in orbits[parity] and b in orbits[parity]:
        shift, = [p for p in shifts if permute(a, p) == parity]
        assert (permute(b, shift) == parity) == (a == b)
    else:
        # Player interchange with question complement keeps the two-bit
        # order. Apply the same eight reindexings to the new Alice.
        relevant = a if a not in orbits[parity] else b
        assert min(permute(relevant, p) for p in group) in orbits.keys() - {parity}


@cache
def domain(uv):
    return tuple((y, k // 2, k % 2) for y in addr for k in addr if uv is None or paired(uv, y) == k)


@cache
def edges(fg, uv):
    # Every sector has one referee address per branch. Pair coincident
    # addresses, then sort the resulting edge set once for the data stream.
    result = []
    for x in addr:
        a, c = divmod(paired(fg, x), 2)
        for y, b, d in domain(uv):
            positions = (x, 2 * a + d, 2 * b + c, y)
            for r, s in combinations(addr, 2):
                if positions[r] == positions[s]:
                    result.append((positions[r], x, y, b, d, r, s))
    return tuple(sorted(result))


def charges(fg, uv, ns, fault=None):
    costs = Counter()
    for (_, x, y, b, d, r, s), n in zip(edges(fg, uv), ns, strict=True):
        assert type(n) is int and n > 0
        quotient, residue = divmod(N * N, n)
        m = quotient + int(residue != 0 and fault != "floor")
        assert (m - 1) * n < N * N <= m * n, ("price product", m * n, N * N)
        if fault == "reverse":
            n, m = m, n
        costs[r, x, y, b, d] += n
        costs[s, x, y, b, d] += m
    return costs


def endpoint(costs, uv, cap):
    for y, b, d in domain(uv):
        gap = cap - sum(costs[0, x, y, b, d] for x in addr)
        assert gap > 0, ("endpoint 0", y, b, d, gap)
        yield gap
    for x in addr:
        gap = cap - sum(max(costs[3, x, z, b, d] for z, b, d in domain(uv) if z == y) for y in addr)
        assert gap > 0, ("endpoint 3", x, gap)
        yield gap


def tilecover(rows):
    # The certificates have endpoints in (1/128) Z. Mark each open atomic
    # cell of each square exactly once. Every covered rectangle is closed.
    raster = {fg: bytearray(4 * D * D) for fg in orbits}
    intervals = []
    for f, g, left, right, low, high, *_ in rows:
        box = [Fraction(w) * D for w in (left, right, low, high)]
        assert all(x.denominator == 1 for x in box)
        a, b, c, d = map(int, box)
        assert -D <= a < b <= D and -D <= c < d <= D
        intervals.append(((a, b), (c, d)))
        for i in range(a + D, b + D):
            for j in range(c + D, d + D):
                raster[f, g][2 * D * i + j] += 1
    for fg, grid in raster.items():
        assert set(grid) == {1}, (fg, Counter(grid))
    return intervals


def robust(H, p, q, interval):
    """Direct two by two test with exact rational interval enclosure.

    Diagonalize the reflection with larger absolute coefficient. Adjust
    both reflection signs to make the new coefficients e >= f >= 0.
    Up to phase, the other reflection has first row (u,sqrt(1-u^2))
    and second diagonal entry -u. Its signed cosine u is +/-t.
    For u in [a/M,b/M], independently bound the squared diagonal shift
    and squared off-diagonal modulus. Subdivide any inconclusive interval.
    This proof never cancels u^2 across terms or samples the angle.
    """
    assert H > 0
    e, f = sorted((abs(p), abs(q)), reverse=True)
    a, b = interval
    if p * q < 0:
        a, b = -b, -a
    pieces = [(a, b, D)]
    count = depth = 0
    while pieces:
        a, b, M = pieces.pop()
        # e+fu is nonnegative throughout. The off-diagonal bound uses
        # the point closest to zero in the entire current interval.
        near = max(0, a, -b)
        diag = e * M + f * b
        off2 = f * f * (M * M - near * near)
        sq = diag * diag + off2
        if H * H * M * M <= sq:
            assert M < D << 48, ("unresolved mixed comparison", H, p, q, a, b, M)
            pieces.extend(((2 * a, a + b, 2 * M), (a + b, 2 * b, 2 * M)))
            continue
        count += 1
        depth = max(depth, M.bit_length() - D.bit_length())
    # Only after the independent interval proof, use the text's affine
    # calculation to reproduce both endpoint tests and quantify the gap.
    strict_slack = H
    for t in interval:
        sq = (p*p + q*q) * D + 2*p*q*t
        assert H*H*D > sq >= 0
        strict_slack = min(strict_slack, H - isqrt(sq // D) - 1)
    return count, depth, strict_slack


def mixed(costs, fg, penalty, box, cap, fault=None):
    assert len(penalty) == 6 and all(type(n) is int for n in penalty)
    for branch in (1, 2):
        k = branch - 1
        w, u, v = penalty[3*k:3*k+3]
        for y, j, free in product(addr, bits, bits):
            # Keep y and the unused original measured bit. In q, Alice's
            # tested value is the SECOND referee bit, Bob's the first.
            b, d = (free, j) if branch == 1 else (j, free)
            if fault == "swap-bd-in-q" and branch == 2:
                b, d = d, b
            sign = 1 - 2 * j
            H, coeff = cap + 2 * sign * w, [2 * sign * u, 2 * sign * v]
            ordering = [1, 1]
            for x in addr:
                i = truth[fg[k]][x]
                amount = costs[branch, x, y, b, d]
                H -= amount
                coeff[i] -= ordering[i] * amount
                ordering[i] *= -1
            yield robust(H, *coeff, box[k])


def opposite(costs, uv, penalty, cap):
    assert len(penalty) == 16 and all(type(n) is int for n in penalty)
    for branch in (1, 2):
        k = branch - 1
        for x, y in product(addr, repeat=2):
            i = x.bit_count() % 2
            b, d = divmod(paired(uv, y), 2)
            j = d if branch == 1 else b
            correction = (1 - 2*j) * penalty[8*k + x] + (1 - 2*i) * penalty[8*k + 4 + y]
            gap = cap - 4 * (costs[branch, x, y, b, d] - correction)
            assert gap > 0, ("fixed", branch, x, y, gap)
            yield gap


def check(data, fault=None):
    assert set(data) == {"angles", "opposite"}
    rows, fixed = data["angles"], data["opposite"]
    counts = Counter((f, g) for f, g, *_ in rows)
    assert counts == {fg: 356 if fg == parity else 1 for fg in orbits}
    assert Counter((u, v) for u, v, *_ in fixed) == {fg: 1 for fg in orbits[parity] - {parity}}
    boxes = tilecover(rows)
    ends, matrices, scalars = [], [], []
    # Test stricter caps for the two kinds of angle tables. Endpoints
    # may have equality at the reduced cap, which suffices for <=.
    savings = {True: 111, False: 6245}
    limiting = {}
    for index, (row, box) in enumerate(zip(rows, boxes, strict=True)):
        f, g, *_, penalty, ns = row
        fg = f, g
        cap = 16 * (5723 if fg == parity else 5704) * (N // 10000) - 4 * N
        assert cap == (51568000 if fg == parity else 51264000)
        c = charges(fg, None, ns, fault)
        gaps = list(endpoint(c, None, cap))
        ends.extend(gaps)
        key = fg == parity
        reserve = savings[key]
        assert min(gaps) >= reserve
        checks = list(mixed(c, fg, penalty, box, cap - reserve, fault))
        matrices.extend(checks)
        for kind, gap in (("end", min(gaps)), ("mixed", reserve + min(g for _, _, g in checks))):
            entry = (gap, index, fg)
            limiting[key, kind] = min(limiting.get((key, kind), entry), entry)
    for u, v, penalty, ns in fixed:
        uv = u, v
        cap = 51264000
        c = charges(parity, uv, ns, fault)
        gaps, checks = list(endpoint(c, uv, cap)), list(opposite(c, uv, penalty, cap))
        assert min(gaps + checks) >= savings[False]
        ends.extend(gaps)
        scalars.extend(checks)
    if fault is None:
        print("orbit sizes", sorted((k, len(v)) for k,v in orbits.items()))
        print("atomic cells", 4 * D**2 * len(orbits))
        print("price pairs", sum(len(row[-1]) for row in rows), sum(len(row[-1]) for row in fixed))
        print("endpoints", len(ends), "min slack (in 1/N)", min(ends))
        print("fixed comparisons", len(scalars), "min slack (in 1/N of s)", min(scalars))
        print("operator comparisons", len(matrices), "intervals at reduced caps", sum(n for n, _, _ in matrices),
              "max depth", max(depth for _, depth, _ in matrices))
        print("minimum slack (inclusive endpoint, strict mixed), zero-based row and functions", limiting)
        for key, cap in ((True, 51568000), (False, 51264000)):
            score = Fraction(4*N + cap - savings[key], 16*N)
            print("parity" if key else "non-parity", "<=", score, "=", float(score))
        assert (len(ends), len(matrices), len(scalars)) == (7344, 11712, 96)


if __name__ == "__main__":
    raw = Path(__file__).with_name("qubit.json.gz").read_bytes()
    assert sha256(raw).hexdigest() == "c4de601cfe2a59c3c60cd7cb857b44db0e0aeaf8b7c8ff3eb7c74a0212c395e0"
    plain = gzip.decompress(raw)
    assert sha256(plain).hexdigest() == "6a510b99804c12a608797432e2b03e4d18f138f8f0f0c2aedba2adcfc32606c6"
    check(json.loads(plain))
    for fault in ("floor", "reverse", "swap-bd-in-q", "hole", "fixed-m"):
        data = json.loads(plain)
        if fault == "hole":
            data["angles"][0][3] = "127/128"
        if fault == "fixed-m":
            data["opposite"][0][2][0] -= 4 * N
        try:
            check(data, fault)
        except AssertionError as exc:
            print("rejected", fault, str(exc)[:120])
        else:
            raise AssertionError(("missed mutation", fault))
