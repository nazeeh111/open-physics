#!/usr/bin/env python3
"""Independent integer replay for two-sided approximation certificates.

The replicated argument has three parts. Enclose every logarithm, ensure
each color extension is present with its stated error, and minimize the
joined path score in reverse order. No solver code is imported.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache

from verify import certify_layers, check, coefficients, integer, read, require


def half_log_series(x, y, length, unit):
    """Enclose unit * log(x/y)/2 for 1 <= x/y <= 2."""
    require(y <= x <= 2*y and y > 0, "log range")
    a, b = x-y, x+y
    u, v, low = a, b, 0
    for j in range(length):
        low += unit*u//((2*j+1)*v)
        u *= a*a
        v *= b*b
    # One rounding unit per term, and the atanh tail is <= 9^-length.
    return low, low+length+unit//9**length+1


@lru_cache(maxsize=2048)
def half_log_two(length, unit):
    return half_log_series(2, 1, length, unit)


def log_check(proposed, x, y, scale):
    integer(proposed)
    require(min(x, y) > 0, "nonpositive log arguments")
    j = x.bit_length()-y.bit_length()
    x <<= max(0, -j)
    y <<= max(0, j)
    if x < y:
        x *= 2
        j -= 1
    length = scale.bit_length()+abs(j).bit_length()+4
    unit = 16*scale*(length+2)*(1+abs(j))
    a, b = half_log_series(x, y, length, unit)
    c, d = half_log_two(length, unit)
    low = a+min(j*c, j*d)
    high = b+max(j*c, j*d)
    require((proposed-1)*unit <= scale*low and scale*high <= (proposed+1)*unit,
            "uncertified logarithm")


def verify_side(side, backward, rows, k, blocks, tolerance):
    n = len(rows)
    m = (n+k-1)//k
    words, edges = side["words"], side["edges"]
    require(len(words) == n+1 and len(edges) == n and words[n if backward else 0] == [[]],
            "state layers")
    fields, loads = [], []
    for i, layer in enumerate(words):
        f, count = [], []
        r = range(i, n) if backward else range(i)
        for w in layer:
            require(len(w) == len(r) and all(integer(c, 0) < k for c in w), "color list")
            groups = [[j for j, t in zip(r, w) if t == c] for c in range(k)]
            used = tuple(map(len, groups))
            require(max(used) <= m, "representative over capacity")
            count.append(used)
            f.append([[sum(rows[j][t] for j in g) for t in range(len(blocks))]
                      for g in groups])
        fields.append(f)
        loads.append(count)
    for j, layer in enumerate(edges):
        a, b = (j+1, j) if backward else (j, j+1)
        keep = [t for t, u in enumerate(blocks) if (u <= b if backward else u >= b)]
        require(len(layer) == len(words[a]), "missing transition row")
        for i, choices in enumerate(layer):
            require(len(choices) == k, "wrong transition arity")
            for color, to in enumerate(choices):
                integer(to, -1)
                used = list(loads[a][i])
                if used[color] == m:
                    require(to == -1, "transition over capacity")
                    continue
                used[color] += 1
                require(0 <= to < len(words[b]) and tuple(used) == loads[b][to],
                        "extension missing or wrong loads")
                for c in range(k):
                    left = fields[a][i][c]
                    right = fields[b][to][c]
                    require(all(abs(left[p]+(rows[j][p] if c == color else 0)-right[p])
                                <= tolerance for p in keep), "excess transition error")
    return fields


def verify_paths(proof, k, levels, left, right):
    n = len(left)-1
    forward, reverse = proof["left"]["edges"], proof["right"]["edges"]
    word = proof["word"]
    require(len(word) == n and all(integer(x, 0) < k for x in word), "wrong assignment")
    f, g = [0], [0]
    for i, x in enumerate(word):
        f.append(forward[i][f[-1]][x])
        require(f[-1] >= 0, "forward witness path")
    for j in reversed(range(n)):
        g.append(reverse[j][g[-1]][word[j]])
        require(g[-1] >= 0, "backward witness path")
    g.reverse()

    empty = (None,)*k
    witness = empty
    next_layer = None
    for i in reversed(range(n+1)):
        ids = [p for p, t in enumerate(levels) if t == i]
        values = {}

        def merge(a, b, later):
            if not ids:
                return later
            if (a, b) not in values:
                values[a, b] = tuple(max(left[i][a][c][t]+right[i][b][c][t]
                                         for t in ids) for c in range(k))
            score = values[a, b]
            return score if later == empty else tuple(max(q, r) for q, r in zip(score, later))
        witness = merge(f[i], g[i], witness)
        if i == n:
            next_layer = {(a, 0): {merge(a, 0, empty)} for a in range(len(left[i]))}
            continue
        current = {}
        for a, edges in enumerate(forward[i]):
            for c, dest in enumerate(edges):
                if dest < 0:
                    continue
                for suffix, back in enumerate(reverse[i]):
                    if back[c] < 0 or (dest, suffix) not in next_layer:
                        continue
                    scores = current.setdefault((a, back[c]), set())
                    for vector in next_layer[dest, suffix]:
                        scores.add(merge(a, back[c], vector))
        next_layer = current
    minimum = min(sum(v) for scores in next_layer.values() for v in scores)
    require(integer(proof["score"]) == sum(witness) == minimum, "path optimality")


def score_interval(score, scale, rows, eps):
    """Rational interval from the logarithmic path score alone.

    The paper gives |log(optimal K^2) - 2(G-U)| <= eps/4.
    Put t = max(0,2(G-U)-eps/4). For x=t/m <= 1, the degree-d
    Taylor polynomial underestimates exp(x) by <= 3/(d+1)!.
    Its mth power thus loses <= eps/16 in the log. The total
    log gap is <= 9 eps/16 <= log(1+eps).
    """
    eps = Q(eps)
    require(0 < eps <= 1, "score epsilon")
    full = max(map(sum, zip(*rows)))
    center = Q(2*(score-full), scale)
    t = max(Q(0), center-eps/4)
    m = max(1, -((-t)//1))
    x = t/m
    d, factor, term, partial = 0, 1, Q(1), Q(1)
    while factor*(d+1)*eps < 48*m:
        d += 1
        factor *= d
        term *= x/d
        partial += term
    lower = partial**m
    return lower, (1+eps)*lower


def audit(record, proof, expected=None, threads=None, epsilon=None):
    require(proof["format"] == "pqsp-sweep-1", "bad sweep format")
    k = integer(proof["k"], 2)
    require(integer(record["job"]["k"]) == k, "wrong width")
    eps = Q(proof["epsilon"])
    require(0 < eps <= 1 and (epsilon is None or Q(epsilon) == eps), "sweep epsilon")
    B, z = certify_layers(coefficients(record["polynomial"]), record["roots"])
    order = sorted(range(len(z)), key=lambda i: z[i])
    n = len(order)
    require(n >= k, "use singletons above the number of objects")
    h = eps/(64*n*n)
    delta = eps/(64*n*k)
    scale = 1
    while delta*scale < 64*n:
        scale *= 2
    require(h*B >= 4*scale, "disk radius")
    N = 1
    while eps*N*N < 64*n*n:
        N += 1
    probes = [Q(N*N-j*j, N*N+j*j) for j in range(N+1)]
    probes = [-x for x in probes[:-1]]+probes[::-1]
    levels = [sum(a <= x*B for a, _ in z) for x in probes]
    rows = proof["matrix"]
    require(len(rows) == n, "matrix height")
    for row, index in zip(rows, order):
        require(len(row) == len(probes), "matrix width")
        a, b = z[index]
        for t, x in zip(row, probes):
            num = (x-Q(a, B))**2+(h+Q(b, B))**2
            den = Q(a, B)**2+(1+Q(b, B))**2
            ratio = num/den
            log_check(t, ratio.numerator, ratio.denominator, scale)
    left = verify_side(proof["left"], False, rows, k, levels, delta*scale//1)
    right = verify_side(proof["right"], True, rows, k, levels, delta*scale//1)
    verify_paths(proof, k, levels, left, right)
    target = [sorted(i for i, c in zip(order, proof["word"]) if c == t) for t in range(k)]
    require(target == proof["witness"]["bins"], "witness allocation")
    job = dict(k=k, accuracy=record["job"]["accuracy"], gap=1, order=list(range(n)),
               best=proof["witness"], baselines={}, cuts=[], actions=[], nodes=0,
               whole=record["job"]["whole"])
    lo, hi = check(dict(record, job=job), expected, threads)["achieved_squared"]
    require(eps/32+Q(2*n, scale)+k*n*delta <= eps/16, "insufficient error margin")
    lower, upper = score_interval(proof["score"], scale, rows, eps)
    # The winning path also has achieved cost <= exp(eps/4) * optimum.
    # exp(eps/4) <= 1/(1-eps/4) <= 1+eps/3.
    lower, upper = max(lower, lo/(1+eps/3)), min(upper, hi)
    require(lower <= upper <= (1+eps)*lower, "inconsistent score and norm bounds")
    return dict(bounds=(lower, upper), achieved=(lo, hi),
                states=sum(map(len, left+right)), probes=len(probes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots")
    parser.add_argument("proof")
    parser.add_argument("--input")
    parser.add_argument("--threads", type=int)
    parser.add_argument("--epsilon")
    args = parser.parse_args()
    ans = audit(read(args.roots), read(args.proof), read(args.input) if args.input is not None else None,
                args.threads, args.epsilon)
    print("states", ans["states"], "probes", ans["probes"])
    for key in ["bounds", "achieved"]:
        print(key, "K^2 (rounded)", *map(float, ans[key]))
