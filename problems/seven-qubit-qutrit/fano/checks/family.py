"""Test a quantum code or a family of possible words in exact arithmetic.

All calculations are in memory. Supply one JSON file or '-' for standard
input. A bare matrix uses the row-number convention of candidate.py.
See README.md for examples and the two different extension questions.
"""
import argparse
import json
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, lcm
from pathlib import Path
import re
import sys

ZERO = (0, 0)


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def mul(x, y):
    return x[0]*y[0]-x[1]*y[1], x[1]*y[0]+x[0]*y[1]


def realnum(x):
    if type(x) is int:
        return Fraction(x)
    if type(x) is str and re.fullmatch(r"[+-]?[0-9]+(?:/[1-9][0-9]*)?", x):
        return Fraction(x)
    raise ValueError("use an integer or an exact quoted fraction such as \"-2/3\"")


def number(x):
    if type(x) is list:
        need(len(x) == 2, "complex entries require [real, imaginary]")
        return tuple(map(realnum, x))
    return realnum(x), Fraction(0)


def integers(values):
    # Only rescale whole columns, by positive rationals.
    v = {i: z for i, z in values.items() if z != ZERO}
    need(v, "zero column")
    d = lcm(*(a.denominator for z in v.values() for a in z))
    w = {j: tuple(int(d*t) for t in z) for j, z in v.items()}
    g = gcd(*(a for z in w.values() for a in z))
    return {j: (a//g, b//g) for j, (a, b) in w.items()}


def payload(x):
    # A label always starts at physical site 0, the low bit of a row number.
    if type(x) is list:
        x = {"rows": x}
    need(type(x) is dict and set(x) in ({"rows"}, {"columns"}), "expected rows or columns")
    if "rows" in x:
        data = x["rows"]
        need(type(data) is list and len(data) >= 2 and len(data).bit_count() == 1,
             "row count must be a positive power of two, at least two")
        n = len(data).bit_length()-1
        need(all(type(row) is list and row and len(row) == len(data[0]) for row in data),
             "nonempty rectangular matrix required")
        W = [integers({i: number(z) for i, z in enumerate(col)})
             for col in zip(*data, strict=True)]
    else:
        data = x["columns"]
        need(type(data) is list and data and all(type(r) is dict and r for r in data),
             "columns must be a nonempty array of nonempty bit-string maps")
        n = len(next(iter(data[0])))
        need(n > 0 and all(len(k) == n and set(k) <= set("01") for c in data for k in c),
             "use bit strings of one common positive length")
        W = [integers({int(k[::-1], 2): number(z) for k, z in c.items()}) for c in data]
    need(len(W) <= 1 << n, "more vectors than physical dimensions")
    return n, W


def object_pairs(seq):
    r = {}
    for key, value in seq:
        need(key not in r, "duplicate JSON key")
        r[key] = value
    return r


def read(text):
    return payload(json.loads(text, object_pairs_hook=object_pairs))


def inner(x, y):
    a = b = 0
    for j, (u, v) in x.items():
        r, s = y.get(j, ZERO)
        a += u*r + v*s
        b += u*s - v*r
    return a, b


def gram(W):
    return [[inner(x, y) for y in W] for x in W]


def independent(G):
    # Fraction-free Hermitian elimination with positive leading pivots.
    h = [r[:] for r in G]
    for i in range(len(h)):
        a, b = h[i][i]
        if a <= 0 or b:
            return False
        for j in range(i+1, len(h)):
            for k in range(i+1, len(h)):
                u, v = h[j][k]
                r, s = mul(h[j][i], h[i][k])
                h[j][k] = a*u-r, a*v-s
        if i+1 < len(h):
            g = gcd(*(z for row in h[i+1:] for t in row[i+1:] for z in t))
            if not g:
                return False
            for j in range(i+1, len(h)):
                for k in range(i+1, len(h)):
                    u, v = h[j][k]
                    h[j][k] = u//g, v//g
    return True


def words(n, d):
    for w in range(d):
        for positions in combinations(range(n), w):
            for ops in product("XYZ", repeat=w):
                yield tuple(zip(positions, ops))


def action(v, op):
    f = sum(1 << i for i, a in op if a in "XY")
    s = sum(1 << i for i, a in op if a in "ZY")
    phase = ((1, 0), (0, 1), (-1, 0), (0, -1))[sum(a == "Y" for _, a in op) % 4]
    out = {}
    for x, z in v.items():
        a, b = mul(z, phase)
        out[x ^ f] = (-a, -b) if (x & s).bit_count() % 2 else (a, b)
    return out


def label(n, op):
    m = ["I"]*n
    for i, p in op:
        m[i] = p
    return "".join(m)


def fixed(n, W, d):
    need(type(d) is int and 1 <= d <= n+1, "distance must be between 1 and n+1")
    G = gram(W)
    need(independent(G), "dependent generators")
    N = G[0][0][0]
    bad = {}
    means = {}
    for op in words(n, d):
        if not op:
            continue
        name = label(n, op)
        V = [action(v, op) for v in W]
        M = [[inner(x, y) for y in V] for x in W]
        b, imag = M[0][0]
        need(imag == 0, "non-Hermitian Pauli")
        if any((N*x, N*y) != (b*r, b*s)
               for K, L in zip(M, G) for (x, y), (r, s) in zip(K, L)):
            bad[name] = M
        else:
            means[name] = str(Fraction(b, N))
    return G, means, bad


def standard(n, W, d):
    G, means, bad = fixed(n, W, d)
    count = sum(comb(n, w)*3**w for w in range(1, d))
    need(len(means)+len(bad) == count, "wrong number of Pauli tests")
    return {"gram": G, "scalar": means, "nonscalar": bad, "tests": count,
            "valid_subspace": not bad,
            "orthogonal_columns": all(G[i][j] == ZERO for i in range(len(W))
                                      for j in range(i))}


def normal_row(v):
    # Divide out all common real factors after making the first coefficient real.
    if not v:
        return {}
    a, b = v[min(v)]
    if b:
        v = {i: mul(z, (a, -b)) for i, z in v.items()}
    g = gcd(*(a for z in v.values() for a in z))
    return {i: (r//g, s//g) for i, (r, s) in v.items()}


def orthogonal_complement(n, W, d):
    # Row equations <E w | y> = 0, with exact Gaussian-integer elimination.
    piv = {}
    for op in words(n, d):
        for w in W:
            row = {i: (x, -y) for i, (x, y) in action(w, op).items()}
            while row:
                i = min(row)
                if i not in piv:
                    piv[i] = normal_row(row)
                    break
                u = piv[i]
                t = row[i]
                f, b = u[i]
                need(not b, "non-real pivot")
                row = {k: (f*r, f*s) for k, (r, s) in row.items()}
                for k, z in u.items():
                    r, s = row.get(k, ZERO)
                    a, b = mul(t, z)
                    if (r, s) == (a, b):
                        row.pop(k, None)
                    else:
                        row[k] = r-a, s-b
                if row:
                    row = normal_row(row)
            if len(piv) == 1 << n:
                return []
    free = sorted(set(range(1 << n))-piv.keys())
    T = []
    for j in free:
        x = {j: (1, 0)}
        for i in sorted(piv, reverse=True):
            row = piv[i]
            a, b = ZERO
            for k in row.keys() & x.keys():
                u, v = mul(row[k], x[k])
                a += u
                b += v
            if a or b:
                x[i] = Fraction(-a, row[i][0]), Fraction(-b, row[i][0])
        T.append(integers(x))
    return T


def solve_affine(rows, n):
    # Solve rows of n real coefficients followed by the right-hand side.
    piv = {}
    for line in rows:
        u = list(map(Fraction, line))
        for i, v in sorted(piv.items()):
            if u[i]:
                u = [x-u[i]*y for x, y in zip(u, v)]
        j = next((k for k in range(n) if u[k]), None)
        if j is None:
            if u[-1]:
                return None
            continue
        r = [x/u[j] for x in u]
        for i, v in piv.items():
            if v[j]:
                piv[i] = [x-v[j]*y for x, y in zip(v, r)]
        piv[j] = r
    base = [piv[i][-1] if i in piv else Fraction(0) for i in range(n)]
    dirs = [[-piv[i][j] if i in piv else Fraction(int(i == j)) for i in range(n)]
            for j in range(n) if j not in piv]
    return base, dirs


def bilinear(x, y):
    # Twice the polarized determinant of a 2 by 2 Hermitian matrix.
    a, b, c, d = x
    p, q, r, s = y
    return a*q+b*p-2*(c*r+d*s)


def column_combination(T, v):
    x, y = T
    a, b, c, h = v
    # Both columns of the unnormalized physical density factor T M.
    out = []
    for u, w in [((a, 0), (c, -h)), ((c, h), (b, 0))]:
        z = {i: plus(mul(x.get(i, ZERO), u), mul(y.get(i, ZERO), w))
             for i in x.keys() | y.keys()}
        out.append({i: val for i, val in z.items() if val != ZERO})
    return out


def two_dimensional(n, T, d, means):
    # A trace-one density T M T* has coordinates M=[[a,c+ih],[c-ih,b]].
    rows = []
    for op in words(n, d):
        u, v = [action(w, op) for w in T]
        a = inner(T[0], u)[0]
        b = inner(T[1], v)[0]
        c, h = inner(T[0], v)
        r = Fraction(means[label(n, op)]) if op else Fraction(1)
        rows.append([a, b, 2*c, 2*h, r])
    sol = solve_affine(rows, 4)
    if sol is None:
        return None, "inconsistent linear equations on the two remaining directions"
    base, dirs = sol
    center = base[:]
    if dirs:
        equations = [[bilinear(x, y) for y in dirs]+[-bilinear(base, x)] for x in dirs]
        answer = solve_affine(equations, len(dirs))
        need(answer is not None and not answer[1], "determinant center")
        for t, x in zip(answer[0], dirs):
            center = [a+t*b for a, b in zip(center, x)]
    value = bilinear(center, center)
    if value < 0:
        return None, "maximum determinant is negative"
    if value and not dirs:
        return None, "unique solution has rank two"
    axis = [Fraction(0)]*4 if not value else dirs[0]
    s = -value/bilinear(axis, axis) if value else Fraction(0)
    need(s >= 0 and not bilinear(center, axis), "square root")
    need(all(sum(x*y for x, y in zip(line, center)) == line[-1] and
             not sum(x*y for x, y in zip(line, axis)) for line in rows), "density constraints")
    C = column_combination(T, center)
    D = column_combination(T, axis)
    # A positive diagonal of the center stays positive for at least
    # one choice of sign. Pick the sign that makes it nondecreasing.
    i = 0 if center[0] > 0 else 1
    need(center[i] > 0, "trace-one determinant center")
    v = D[i] if axis[i] >= 0 else {j: (-a, -b) for j, (a, b) in D[i].items()}
    return (C[i], v, s), "rank-one solution of the two-direction equations"


def verify_vector(n, W, d, means, triple):
    # Verify y=C+sqrt(s) D directly, even if the radical is redundant.
    C, D, s = triple
    need(C and s >= 0, "empty solution")
    n0 = inner(C, C)[0]+s*inner(D, D)[0]
    n1 = 2*inner(C, D)[0]
    need(n0 > 0 and (n1 >= 0 or n0*n0 > s*n1*n1), "zero output norm")
    for op in words(n, d):
        a = Fraction(means[label(n, op)]) if op else Fraction(1)
        u, v = action(C, op), action(D, op)
        need(all(inner(w, u) == inner(w, v) == ZERO for w in W), "transition")
        need(inner(C, u)[0]+s*inner(D, v)[0] == n0*a, "constant mean")
        need(not s or 2*inner(C, v)[0] == n1*a, "radical mean")
    return n0, n1


def encoded(v, n):
    return {format(j, f"0{n}b")[::-1]: [str(a), str(b)] for j, (a, b) in sorted(v.items())}


def complete(n, W, d, K, f):
    """Extension of the fixed span, separate from the test on projective lines."""
    k = len(W)
    need(f["valid_subspace"] and k < K, "extension hypotheses")
    m = K-k
    T = orthogonal_complement(n, W, d)
    result = {"remaining_dimension": len(T)}

    def stop(status, reason):
        return {**result, "verdict": status, "reason": reason}

    if len(T) < m:
        return stop("excluded", "too few orthogonal error-free directions")
    if m >= 2:
        # If low-degree characters interpolate the entire coordinate
        # support of T, rank-one selectors there cannot compress to
        # a scalar on two or more companion dimensions.
        S = sorted(set().union(*(v.keys() for v in T)))
        if len(S) <= sum(comb(n, w) for w in range(d)):
            masks = [sum(1 << i for i in pos) for w in range(d)
                     for pos in combinations(range(n), w)]
            rows = [[1-2*((u & j).bit_count() % 2) for j in S]+[0] for u in masks]
            if not solve_affine(rows, len(S))[1]:
                result["selector_support"] = S
                return stop("excluded", "low-weight diagonal operators isolate every remaining row")
    if len(T) == m or len(T) == 1:
        if not standard(n, W+T, d)["valid_subspace"]:
            return stop("excluded", "the only enlarged span fails scalar compression")
        result["added_basis"] = frame_data(T, n)
        return stop("constructed", "full remaining span verified")
    if m == 1 and len(T) == 2:
        z, reason = two_dimensional(n, T, d, f["scalar"])
        if z is None:
            return stop("excluded", reason)
        norm = verify_vector(n, W, d, f["scalar"], z)
        C, D, s = z
        result["added_vector"] = {"constant": encoded(C, n), "radical": encoded(D, n),
                                  "radicand": str(s), "squared_norm": list(map(str, norm))}
        return stop("constructed", reason)
    if m == 1:
        points = diagonal_problem(n, T, d, f["scalar"])
        if points == []:
            return stop("excluded", "no nonnegative solution of the diagonal equations")
        if points:
            result["added_superposition"] = points
            return stop("constructed", "nonnegative weights on mutually separated directions")
    return stop("unresolved", "the remaining nonlinear constraints have not been decided")


def rational_point(rows, k):
    """Feasibility in the nonnegative orthant, by a rational phase-I simplex.

    An artificial identity starts the basis. The first possible entering
    column and lowest indexed leaving variable implement Bland's rule.
    """
    table = []
    piv = {}
    # Remove redundant equalities before adding the artificial columns.
    for data in rows:
        x = list(map(Fraction, data))
        for j, q in sorted(piv.items()):
            if x[j]:
                x = [u-x[j]*v for u, v in zip(x, q)]
        lead = next((i for i in range(k) if x[i]), None)
        if lead is None:
            if x[-1]:
                return None
            continue
        piv[lead] = [h/x[lead] for h in x]
    r = len(piv)
    for i, row in enumerate(piv.values()):
        s = 1 if row[-1] >= 0 else -1
        table.append([s*x for x in row[:-1]]+[Fraction(j == i) for j in range(r)]
                     +[s*row[-1]])
    basics = [k+i for i in range(r)]
    while True:
        ent = next((j for j in range(k+r) if j not in basics and
                    sum(t[j] for t, b in zip(table, basics) if b >= k) > int(j >= k)), None)
        if ent is None:
            if any(t[-1] for t, b in zip(table, basics) if b >= k):
                return None
            a = [Fraction(0)]*k
            for t, b in zip(table, basics):
                if b < k:
                    a[b] = t[-1]
            need(all(x >= 0 for x in a), "phase-I sign")
            need(all(sum(s*x for s, x in zip(t, a)) == t[-1] for t in rows), "phase-I equations")
            return a
        candidates = [(x[-1]/x[ent], basics[i], i)
                      for i, x in enumerate(table) if x[ent] > 0]
        need(candidates, "unbounded artificial objective")
        _, _, j = min(candidates)
        q = [z/table[j][ent] for z in table[j]]
        for i, x in enumerate(table):
            if i != j and x[ent]:
                table[i] = [a-x[ent]*b for a, b in zip(x, q)]
        table[j] = q
        basics[j] = ent


def diagonal_problem(n, T, d, means):
    """Find one vector when the remaining basis has no mutual transitions."""
    rows = []
    for op in words(n, d):
        images = [action(w, op) for w in T]
        if any(inner(T[i], images[j]) != ZERO for i in range(len(T)) for j in range(i)):
            return None
        row = [inner(v, u)[0] for v, u in zip(T, images)]
        rows.append(row+[Fraction(means[label(n, op)]) if op else Fraction(1)])
    sol = rational_point(rows, len(T))
    if sol is None:
        return []
    return [{"vector": encoded(t, n), "squared_coefficient": str(c)}
            for t, c in zip(T, sol) if c]


def orthogonalize(V):
    frame = []
    for v in V:
        w = v.copy()
        for u in frame:
            m = inner(u, u)[0]
            a, b = inner(u, w)
            if a or b:
                w = integers({i: plus(mul(w.get(i, ZERO), (m, 0)),
                                      mul(u.get(i, ZERO), (-a, -b))) for i in w.keys() | u.keys()})
        need(w and not any(inner(u, w) != ZERO for u in frame), "orthogonalization")
        frame.append(w)
    return frame


def frame_data(W, n):
    return [{"vector": encoded(w, n), "squared_norm": str(inner(w, w)[0])}
            for w in orthogonalize(W)]


def modular_field(p):
    need(type(p) is int and 2 <= p <= 65537 and all(p % i for i in range(2, int(p**.5)+1)),
         "choose a prime at most 65537")
    root = next((i for i in range(1, p) if (1+i*i) % p == 0), None)
    need(root is not None, "the prime must be 2 or congruent to 1 modulo 4")
    return root


def monomials(k, d):
    return list(combinations_with_replacement(range(k), d))


def lift_shape(n, k, d, e):
    return ((1 << n)*comb(e+k-1, e),
            comb(e+k-2, e-1)*sum(comb(n, w)*3**w for w in range(d)))


def column_offsets(k, n, e):
    idx = {m: j << n for j, m in enumerate(monomials(k, e))}
    for u in monomials(k, e-1):
        yield [idx[tuple(sorted((*u, i)))] for i in range(k)]


def binary_rank(n, W, d, e):
    # At 2 the ordinary Pauli basis degenerates. The single-site list
    # I, |1><1|, |0><1|, |1><0| spans in both characteristics.
    N = 1 << n
    vectors = [sum(((a+b) & 1) << j for j, (a, b) in w.items()) for w in W]
    one = [sum(1 << j for j in range(N) if (j >> i) & 1) for i in range(n)]

    def local(v, op):
        for i, a in op:
            if a == "Z":
                v &= one[i]
            elif a == "X":
                v = (v & one[i]) >> (1 << i)
            else:
                v = (v & ~one[i]) << (1 << i)
        return v

    directions = [[local(v, op) for v in vectors] for op in words(n, d)]
    slots = {}
    for offsets in column_offsets(len(W), n, e):
        for v in directions:
            x = sum(b << o for b, o in zip(v, offsets))
            while x:
                i = x.bit_length()-1
                if i not in slots:
                    slots[i] = x
                    break
                x ^= slots[i]
    return len(slots)


def odd_rank(n, W, d, e, p, root):
    pivots = {}
    cols = []
    for op in words(n, d):
        v = []
        for j, col in enumerate(W):
            for i, (a, b) in action(col, op).items():
                m = (a+b*root) % p
                if m:
                    v.append((j, i, m))
        cols.append(v)
    for offsets in column_offsets(len(W), n, e):
        for v in cols:
            row = {i+offsets[j]: x for j, i, x in v}
            while row:
                i = min(row)
                if i not in pivots:
                    t = pow(row[i], -1, p)
                    pivots[i] = {a: b*t % p for a, b in row.items()}
                    break
                s = row[i]
                for a, b in pivots[i].items():
                    t = (row.get(a, 0)-s*b) % p
                    if t:
                        row[a] = t
                    else:
                        row.pop(a, None)
    return len(pivots)


def evaluate(n, W, d=3, K=3, e=1, p=2, limit=9000, solve=True):
    need(type(K) is int and 2 <= K <= (1 << n), "target dimension outside 2..2^n")
    need(type(e) is int and 1 <= e <= limit, "degree must be positive and at most the size limit")
    root = modular_field(p)
    k = len(W)
    need(k >= 1 and n >= 1, "nonempty family required")
    need(type(d) is int and 1 <= d <= n+1, "distance must be between 1 and n+1")
    need((1 << n) <= limit, "input Hilbert dimension exceeds --limit")
    m, c = lift_shape(n, k, d, e)
    need(limit > 0 and max(m, c, 1 << n) <= limit,
         f"lift is {m} by {c}, over size limit {limit}. Use a smaller degree or raise --limit.")
    results = standard(n, W, d)
    rank = binary_rank(n, W, d, e) if p == 2 else odd_rank(n, W, d, e, p, root)
    delta = m-rank
    if results["valid_subspace"]:
        forced = k*comb(k+e-1, e) - comb(k+e-2, e-1)
        # Projecting every translate to the code gives x times a scalar.
        # Remove only the forced directions when bounding extra companions.
        capacity = delta-forced
        need(capacity >= 0, "contradiction with forced nullity")
    else:
        capacity = None
    raw_cap = delta//(K-1)
    bounded = raw_cap if raw_cap < e+1 else None
    if k == 1:
        bounded = min(1, raw_cap)
    r = {"qubits": n, "generators": k, "distance_at_least": d, "target": K,
         "coordinate_order": "leftmost printed site is bit 0",
         "primitive_columns_sha256": sha256(json.dumps(
             [sorted(v.items()) for v in W], separators=(",", ":")).encode()).hexdigest(),
         "fixed": results,
         "lift": {"degree": e, "prime": p, "imaginary_unit": root, "rows": m,
                  "columns": c, "rank_mod_prime": rank, "defect_bound": delta},
         "family": {"max_candidate_lines": bounded,
                    "excludes_all_lines_after_local_filters": bounded == 0}}
    if not results["valid_subspace"]:
        ext = {"verdict": "excluded", "reason": "input span fails a scalar test"}
    elif K <= k:
        ext = {"verdict": "already reaches target", "reason": "all tests passed"}
    elif capacity < (K-k)*comb(k+e-1, e):
        ext = {"verdict": "excluded", "reason": "too few independent functionals in the lift"}
    elif solve:
        ext = complete(n, W, d, K, results)
    else:
        ext = {"verdict": "unresolved", "reason": "only the lift was requested"}
    if results["valid_subspace"]:
        r["orthogonal_frame"] = frame_data(W, n)
    r["extension"] = {**ext, "extra_defect_bound": capacity}
    return r


def summary(r):
    k = r["generators"]
    f, m, g = r["fixed"], r["lift"], r["family"]
    bad = f["nonscalar"]
    lines = [
        f'{r["qubits"]} qubits, {k} independent vectors, distance target {r["distance_at_least"]}.',
        f'Scalar Pauli tests passed {len(f["scalar"])} of {f["tests"]}.',
    ]
    if bad:
        lines.append("First nonscalar Pauli "+next(iter(bad))+".")
    if k == 1:
        lines.append("Every one-dimensional subspace has scalar compressions.")
    if not f["orthogonal_columns"] and f["valid_subspace"]:
        lines.append("The input is a basis. Orthonormalize its span to obtain an isometry.")
    lines.append(f'Degree {m["degree"]} lift has shape {m["rows"]} by {m["columns"]}. '
                 f'Rank modulo {m["prime"]} is {m["rank_mod_prime"]}.')
    if g["excludes_all_lines_after_local_filters"]:
        lines.append(f'No nonzero superposition, even after invertible local filters, '
                     f'can belong to a code of dimension {r["target"]}.')
    elif g["max_candidate_lines"] is not None and k > 1:
        lines.append(f'At most {g["max_candidate_lines"]} original lines could occur in '
                     f'such a code, even allowing invertible local filters.')
    else:
        lines.append("Intersection with the family remains possible by this rank test.")
    ext = r["extension"]
    if "remaining_dimension" in ext:
        lines.append(f'Orthogonal directions left by the full error span: {ext["remaining_dimension"]}.')
    lines.append(f'Fixed span, target {r["target"]}: {ext["verdict"]} ({ext["reason"]}).')
    if ext["verdict"] == "constructed":
        lines.append("Use --json for the new basis vectors and the exact input Gram matrix.")
    if f["valid_subspace"] and k >= r["target"]:
        lines.append("Use --json for orthogonal columns and their normalizations.")
    return "\n".join(lines)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("file", help="a JSON matrix or - for standard input")
    ap.add_argument("-d", "--distance", type=int, default=3)
    ap.add_argument("-K", "--target", type=int, default=3,
                    help="minimum code dimension (a larger valid input span is retained)")
    ap.add_argument("-e", "--degree", type=int, default=1)
    ap.add_argument("-p", "--prime", type=int, default=2)
    ap.add_argument("--limit", type=int, default=9000, help="maximum lift dimension")
    ap.add_argument("--json", action="store_true", help="emit all exact compression data")
    ap.add_argument("--lift-only", action="store_true", help="skip exact complement search")
    args = ap.parse_args(argv)
    try:
        text = sys.stdin.read() if args.file == "-" else Path(args.file).read_text("utf-8")
        n, W = read(text)
        r = evaluate(n, W, args.distance, args.target, args.degree, args.prime, args.limit, not args.lift_only)
    except (ValueError, OSError, OverflowError) as err:
        ap.error(str(err))
    print(json.dumps(r, sort_keys=True) if args.json else summary(r))


if __name__ == "__main__":
    main()
