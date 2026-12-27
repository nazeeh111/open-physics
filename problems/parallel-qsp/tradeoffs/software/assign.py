"""Propose partitions. The proof checker uses none of these scores."""
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict
from math import sqrt, acos, pi, cos, log
from random import Random
import cmath


def disk(pt):
    """Stable inner branch of the inverse Joukowski map, up to reflection."""
    x, y, _ = pt
    z = complex(float(x), float(y))
    w = cmath.sqrt(z-1)*cmath.sqrt(z+1)
    v = 1/max((z-w, z+w), key=abs)
    return complex(v.real, abs(v.imag))


def pivot(cols):
    """Return a rational direction preserving the five harmonic moments."""
    a = [list(map(Q, row)) for row in zip(*cols)]
    basis = []
    for j in range(6):
        i = len(basis)
        t = next((s for s in range(i, 5) if a[s][j]), None)
        if t is None:
            x = [Q(0)]*6
            x[j] = Q(1)
            for s, b in enumerate(basis):
                x[b] = -a[s][j]
            return x
        a[i], a[t] = a[t], a[i]
        a[i] = [r/a[i][j] for r in a[i]]
        for s in range(5):
            if s != i and a[s][j]:
                a[s] = [u-a[s][j]*v for u, v in zip(a[s], a[i])]
        basis.append(j)
    raise ArithmeticError("rank exceeded dimension")


def rounded(w, jobs, sizes):
    """Five-moment variant on a snapped disk, for exact bin sizes."""
    depth = min(48, max(12, (128*len(w)**2).bit_length()))
    width = 1 << depth
    mesh = [(min(width-1, max(0, int((v.real+1)*width/2))),
             min(width-1, max(0, int((v.imag+1)*width/2)))) for v in w]
    h = [(1, a, b, a*a-b*b, 2*a*b) for a, b in mesh]

    def rec(ids, caps):
        if len(caps) == 1:
            return [list(ids)]
        half = len(caps)//2
        goal = sum(caps[:half])
        if goal in (0, len(ids)):
            return rec(ids[:goal], caps[:half])+rec(ids[goal:], caps[half:])
        target = Q(goal, len(ids))
        labels = {i: target for i in ids}
        cells = defaultdict(list)
        for i in ids:
            cells[mesh[i]].append(i)
        for _ in range(depth+1):
            parent = defaultdict(list)
            for (a, b), free in sorted(cells.items()):
                while len(free) > 5:
                    six, free = free[-6:], free[:-6]
                    direction = pivot([h[j] for j in six])
                    scale = min(((1 if u > 0 else 0)-labels[j])/u
                                for j, u in zip(six, direction) if u)
                    for j, u in zip(six, direction):
                        labels[j] += scale*u
                        if 0 < labels[j] < 1:
                            free.append(j)
                parent[(a//2, b//2)].extend(free)
            cells = parent
        free = sorted((i for i in ids if 0 < labels[i] < 1), key=lambda i: -labels[i])
        needed = goal-sum(t == 1 for t in labels.values())
        if sum(labels[j] for j in free) != needed:
            raise ArithmeticError("mass was lost")
        for j, i in enumerate(free):
            labels[i] = int(j < needed)
        return (rec([i for i in ids if labels[i]], caps[:half])+
                rec([i for i in ids if not labels[i]], caps[half:]))
    return rec(jobs, sizes)


def _round_sum(v, target):
    from math import floor
    b = [floor(x) for x in v]
    order = sorted(range(len(v)), key=lambda i: b[i]-v[i])
    if not 0 <= target-sum(b) <= len(v):
        raise ArithmeticError("inconsistent rounded total")
    for i in order[:target-sum(b)]:
        b[i] += 1
    return b


def reserve(w, k, blocks, L=1):
    """Try the two-cluster compensation rule with a small empirical reserve.

    Uses the integrated Poisson series. This heuristic may reject its chosen
    block count. Its output is subject to the same exact norm tests as all
    other proposals. No asymptotic constants are assumed at finite size.
    """
    if len(w) % k or not blocks or 2*k*blocks*L > len(w):
        return None
    h = pi/blocks
    pool = set(range(len(w)))
    clusters = []
    for i in range(blocks):
        pair = []
        for shift in (0.25, 0.75):
            anchor = cmath.exp(1j*h*(i+shift))
            select = sorted(pool, key=lambda j: (abs(w[j]-anchor), j))[:L*k]
            pool.difference_update(select)
            pair.append(select)
        clusters.append(pair)
    parts = rounded(w, sorted(pool), [len(pool)//k]*k)
    # A reflected pair contributes 2 Re(w^l) to the l-th complex moment.
    moments = []
    order = int(40/h)+1
    damp = cmath.exp(-h).real
    for row in parts:
        moments.append([2*sum((damp*w[i])**m for i in row).real for m in range(1, order+1)])
    for c in range(order):
        avg = sum(row[c] for row in moments)/k
        for row in moments:
            row[c] -= avg

    def integral(row, t):
        return sum(b*cmath.sin(m*t).real/(m*pi) for m, b in enumerate(row, 1))

    def twice(row, t):
        return sum(b*(1-cos(m*t))/(m*m*pi) for m, b in enumerate(row, 1))

    counts, offsets = [0]*k, [0.0]*k
    for j, (left, right) in enumerate(clusters):
        end = h*(j+1)
        target = [(j+1)*2*L-integral(row, end) for row in moments]
        cum = _round_sum(target, (j+1)*2*L*k)
        needs = [x-y for x, y in zip(cum, counts)]
        diff = [offsets[t]+twice(moments[t], end)/h+(counts[t]-2*L*j)
                +(needs[t]-2*L)/4 for t in range(k)]
        first = _round_sum([L-2*u for u in diff], L*k)
        second = [n-m for n, m in zip(needs, first)]
        if min(first+second) < 0 or max(first+second) > 2*L:
            return None
        offsets = [offsets[t]+counts[t]-2*L*j for t in range(k)]
        for group, nums in ((left, first), (right, second)):
            deviations = [(end-cmath.phase(w[i]))/h for i in group]
            cut = 0
            for t, n in enumerate(nums):
                offsets[t] += sum(deviations[cut:cut+n])-sum(deviations)/k
                parts[t].extend(group[cut:cut+n])
                cut += n
        counts = cum
    return parts


def proposals(points, k, q, seed=19043, samples=40):
    """Baselines and a max-norm pair exchange search with optional slack."""
    import numpy as np
    n = len(points)
    sizes = [n//k + (i < n % k) for i in range(k)]
    w = [disk(pt) for pt in points]
    ix = list(range(n))
    phase = sorted(ix, key=lambda i: (cmath.phase(w[i]), abs(w[i]), i))
    by_x = sorted(ix, key=lambda i: points[i])
    rng = Random(seed)
    out = {}

    def cut(ids):
        cuts = [sum(sizes[:i]) for i in range(k+1)]
        return [ids[l:r] for l, r in zip(cuts, cuts[1:])]

    out["contiguous"] = cut(by_x)
    out["stride"] = [by_x[i::k] for i in range(k)]
    out["moment"] = rounded(w, ix, sizes)
    snake = [[] for _ in range(k)]
    for j, i in enumerate(phase):
        snake[j % k if (j//k) % 2 == 0 else k-1-j % k].append(i)
    out["snake"] = snake
    if n == k*q:
        for m in sorted({2, 3, q//6, q//4}):
            if m >= 2:
                group = reserve(w, k, m)
                if group is not None:
                    out["reserve-"+str(m)] = group
    grid = np.cos(np.linspace(0, pi, max(129, 16*q+1)))
    table = np.zeros((n, len(grid)))
    for i, (x, y, _) in enumerate(points):
        # A row-dependent constant is immaterial to partition comparisons.
        z = complex(float(x), float(y))
        row = np.abs(grid-z)
        table[i] = np.log(np.maximum(row/row.max(), 1e-120))
    def value(gs):
        return sum(float(table[g].sum(axis=0).max()) for g in gs)
    if samples:
        candidates = []
        for _ in range(samples):
            rng.shuffle(ix)
            candidates.append(cut(ix))
        out["sample"] = min(candidates, key=value)

    def exchange(start):
        g = [list(row) for row in start]
        values = [table[row].sum(axis=0) for row in g]
        for _ in range(min(80, 3*n)):
            best = None
            gain = 1e-10
            for j, t in combinations(range(k), 2):
                pair = values[j].max()+values[t].max()
                for x in g[j]+([None] if len(g[j]) < q else []):
                    for y in g[t]+([None] if len(g[t]) < q else []):
                        if x is None and y is None:
                            continue
                        delta = (table[x] if x is not None else 0)-(table[y] if y is not None else 0)
                        score = pair-(values[j]-delta).max()-(values[t]+delta).max()
                        if score > gain:
                            best, gain = (j, t, x, y, delta), score
            if best is None:
                break
            j, t, x, y, delta = best
            values[j] -= delta
            values[t] += delta
            if x is not None:
                g[j].remove(x)
                g[t].append(x)
            if y is not None:
                g[t].remove(y)
                g[j].append(y)
        return g
    out["exchange"] = min((exchange(g) for g in sorted(out.values(), key=value)[:3]), key=value)
    return {label: sorted(sorted(s) for s in gs) for label, gs in out.items()}

