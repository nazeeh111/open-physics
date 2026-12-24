"""Near-unit optimization by screening complete bins before combining them.

For divisible degree only. The general DFS handles the capacity slack case.
The final cover is verified from its abscissae, independent of this search.
"""
from itertools import combinations
from math import prod
from norms import ceil_div


def screens(data, anchor):
    """Dyadic offsets, sharp enough to catch small slopes around the common peak."""
    points = [data.B, -data.B]
    for level in [9, 5, 2, 1, 3, 4, 6, 7, 8]+list(range(10, 23)):
        for sign in (-1, 1):
            t = anchor+sign*(data.B >> level)
            if -data.B <= t <= data.B:
                points.append(t)
    return list(dict.fromkeys(points))


def search(data, job, radius_bits=20, limit=4096):
    n, k = data.n, job["k"]
    if n < k or n % k:
        raise ValueError("equal nonempty bins required")
    m = n//k
    Q = 1 << 64
    anchor = job["whole"][2]
    points = screens(data, anchor)
    base = data.values(anchor)
    if min(base) <= 0:
        raise ArithmeticError("anchor too close to a root")
    ratios = [[a*Q//b for a, b in zip(data.values(t), base)] for t in points]
    H = (data.S**(n-1)*job["whole"][1])*(2**radius_bits+1)
    D = prod(base)*2**radius_bits
    threshold = ceil_div(H*Q**m, D)

    def masks(indices, count):
        for group in combinations(indices, count):
            yield sum(1 << i for i in group), [prod(row[i] for i in group) for row in ratios]

    mid, scores = n//2, {}
    for t in range(m+1):
        right = list(masks(range(mid, n), m-t))
        for left, v in masks(range(mid), t):
            for part, u in right:
                # The first four rows are endpoints and two close points.
                if any(v[i]*u[i] >= threshold for i in (2, 3, 0, 1)):
                    continue
                value = max(Q**m, max(a*b for a, b in zip(u, v)))
                if value < threshold:
                    scores[left+part] = value
                    if len(scores) > limit:
                        return False

    full, best = (1 << n)-1, data.score(job["best"]["bins"])
    chosen = []
    possible = [sorted(mask for mask in scores if mask & (1 << i)) for i in range(n)]
    candidates = []

    def visit(rem, cost):
        if cost*D >= H*Q**(m*len(chosen)):
            return
        if len(chosen)+1 == k:
            if rem in scores and cost*scores[rem]*D < H*Q**n:
                candidates.append((cost*scores[rem], chosen+[rem]))
            return
        i = (rem & -rem).bit_length()-1
        for mask in possible[i]:
            if mask & rem == mask:
                chosen.append(mask)
                visit(rem-mask, cost*scores[mask])
                chosen.pop()

    visit(full, 1)
    extra = set()
    for _, part in sorted(candidates):
        groups = [[i for i in range(n) if mask & (1 << i)] for mask in part]
        w = data.witness(groups)
        extra.update(b[2] for b in w["norms"])
        value = prod(b[1] for b in w["norms"])
        if value < best:
            job["best"], best = w, value
    # The bound comparison uses the actual incumbent, not the exploratory threshold.
    g = 1 << job["gap"]
    if g*best*data.S**(n-k)*2**radius_bits > (g+1)*H:
        return False
    job["cover"] = points+sorted(extra-set(points))
    return True
