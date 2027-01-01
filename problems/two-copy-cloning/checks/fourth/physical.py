"""A direct fourth derivative of the two physical Bell insertions.

All jets store derivatives, so products use binomial coefficients. The
private matrices are arbitrary Hermitian indeterminates H[a]. Alice's
matrices are written in H[a]^T, Bob's in H[a]. Matrix multiplication for
each physical inverse acts in its actual input and output coordinates.
The final trace is complex. Only cyclic permutations are identified.
No products are commuted, and reversal is used only for a matrix
transpose, adjoint, or explicit Pauli calculation.

Usage with Python 3.10 or later: python3 -IB physical.py quadratic.json.gz
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path
import gzip
import hashlib
import json
import sys

# Integer coefficients in 1,s,s², reduced with s³=2s²+17s−2.
ZERO = (0, 0, 0)
ONE = (1, 0, 0)
S = (0, 1, 0)
T = (17, 2, -1)   # 2/s
ORDER = range(5)
DIGITS = range(2)
ADDR = range(4)
SLOTS = range(8)
SCALE = 16**2


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def plus(x, y):
    return (x[0]+y[0], x[1]+y[1], x[2]+y[2])


@lru_cache(maxsize=8192)
def times(x, y):
    if x == ONE:
        return y
    if y == ONE:
        return x
    a, b, c = x
    u, v, w = y
    k, l = b*w+c*v, c*w
    # s⁴ = −4 + 32s + 21s².
    return (a*u-2*k-4*l, a*v+b*u+17*k+32*l, a*w+b*v+c*u+2*k+21*l)


def mul(n, x):
    return (n*x[0], n*x[1], n*x[2])


def ratio(x, n):
    check(n and not any(t % n for t in x), ("nonintegral rescaling", x, n))
    return tuple(t//n for t in x)


def add(out, k, x):
    if x == ZERO:
        return
    if k in out:
        x = plus(out[k], x)
        if x == ZERO:
            del out[k]
            return
    out[k] = x


def put(out, ij, word, x=ONE):
    add(out.setdefault(ij, {}), word, x)


def merge(out, src, n=1):
    for ij, v in src.items():
        for w, x in v.items():
            put(out, ij, w, mul(n, x))


def product_matrix(left, right, out, n=1):
    rows = defaultdict(list)
    for (j, k), words in right.items():
        rows[j].append((k, words))
    for (i, j), a in left.items():
        for k, b in rows[j]:
            c = out.setdefault((i, k), {})
            for u, x in a.items():
                for v, y in b.items():
                    add(c, u+v, mul(n, times(x, y)))


def jet_product(left, right):
    out = [{} for _ in ORDER]
    for n in ORDER:
        for j in range(n+1):
            product_matrix(left[j], right[n-j], out[n], comb(n, j))
    return out


def exponential(generator, weight=1):
    out = [{} for _ in ORDER]
    for k in SLOTS:
        put(out[0], (k, k), ())
    for n in range(weight, 5, weight):
        # n!/(n/weight)! divided by its value at n−weight.
        c = factorial(n)//(factorial(n-weight)*(n//weight))
        product_matrix(generator, out[n-weight], out[n], c)
    return out


# Input index j=4*k+l, physical index 4*r+2*s+e.
def route(wire, j):
    k, l = divmod(j, 4)
    if l < 2:
        tested, other, e = k, l, l
    elif l == 2:
        tested, other, e = 1-k, k, 1-k
    else:
        tested, other, e = k, k, 1-k
    return (4*tested+2*other+e) if wire == 0 else (2*tested+4*other+e)


def weight(j):
    return (ONE, ONE, T, ZERO)[j % 4]


def canonical(wire, alice):
    m = {}
    for j in SLOTS:
        put(m, (route(wire, j), j), (), weight(j) if alice else ONE)
    check({route(wire, j) for j in SLOTS} == set(SLOTS), "not a permutation")
    return [m, {}, {}, {}, {}]


# Labels 0..5 carry scalar phases i^p. 0 is the Hermitian
# first-order change of private weight, the rest use X, Y, Z, X, Y.
PHASE = [0, 1, 0, 1, 1, 0]
EDGES = list(combinations(range(6), 2))


def address_order(i, a, v):
    return (a//2, i, v//4, v % 4, a % 2)


def tangent_basis(i, p):
    """Build a basis by disjoint constraints, no general kernel solver.

    The six occupied columns of the base matrix are mutually orthogonal.
    Each real variable therefore occurs in at most one independent equation.
    Coordinate order fixes a common comparison convention for free columns.
    The coefficients returned are 2W, the derivative of order two.
    """
    dependent = {}
    constraints = []
    for k, l in product(DIGITS, ADDR):
        for m in ADDR:
            if k and m < l:
                continue
            h = {}
            pairs = [(l, 4+m, 1)] if k == 0 else [(l, m, 1), (4+l, 4+m, -1)]
            for u, v, sign in pairs:
                add(h, (route(i, v), u), mul(sign, weight(v)))
                add(h, (route(i, u), v), mul(sign*(-1)**p, weight(u)))
            if not h:
                continue
            check(not dependent.keys() & h.keys(), "Gram equations overlap")
            pivot = min(h, key=lambda x: address_order(i, *x))
            beta = h[pivot]
            for u in h:
                if u == pivot:
                    dependent[u] = None
                    continue
                j = next(j for j in SLOTS if route(i, j) == pivot[0])
                w = weight(j)
                sign = next(n for n in (-2, -1, 1, 2) if mul(n, w) == beta)
                value = mul(-2, h[u]) if w == ONE else times(mul(-1, h[u]), S)
                value = ratio(value, sign)
                check(plus(times(beta, value), mul(2, h[u])) == ZERO, "pivot")
                dependent[u] = (pivot, value)
            constraints.append(h)
    vectors = []
    for uv in product(SLOTS, repeat=2):
        if uv in dependent and dependent[uv] is None:
            continue
        spec = {uv: mul(2, ONE)}
        if uv in dependent:
            j, val = dependent[uv]
            spec[j] = val
        for eq in constraints:
            s = ZERO
            for j in eq.keys() & spec.keys():
                s = plus(s, times(spec[j], eq[j]))
            check(s == ZERO, "wrong kernel")
        vectors.append((address_order(i, *uv), spec))
    check(len(vectors) == (43 if p else 40), "tangent dimension")
    return vectors


def tangents():
    out = [{}, {}]
    for p in DIGITS:
        directions = []
        for i in DIGITS:
            directions.extend(tangent_basis(i, p))
        for key, v in sorted(directions):
            for ij, x in v.items():
                put(out[key[1]], ij, (len(PHASE),), x)
            PHASE.append(p)
    check(len(PHASE) == 172, "wrong number of tangent variables")
    return out


def skew():
    out = [{}, {}]
    for m in out:
        for j in SLOTS:
            put(m, (j, j), (len(PHASE),))
            PHASE.append(1)
        for i, j in combinations(SLOTS, 2):
            for p in DIGITS:
                put(m, (i, j), (len(PHASE),))
                put(m, (j, i), (len(PHASE),), mul(-1 if not p else 1, ONE))
                PHASE.append(p)
    check(len(PHASE) == 300, "wrong number of skew variables")
    return out


def generator(wire=None):
    """Rotation on the first two bits, or the selected inserted bit."""
    out = {}
    for j, op in enumerate("XYZXY", 1):
        target = 0 if j <= 3 else 1
        if wire is not None and wire != target:
            continue
        step = 2 if wire is None and target == 1 else 4
        for c in SLOTS:
            b = (c//step) % 2
            r = c if op == "Z" else c ^ step
            t = {"X": 1, "Y": 2*b-1, "Z": 1-2*b}[op]
            put(out, (r, c), (j,), mul(t, ONE))
    return out


def negative(a):
    v = {}
    merge(v, a, -1)
    return v


def gates(i, outs, correction, normal):
    # On Alice's side the canonical map includes its weak-column weight.
    # All her private factors are transposed. No physical factor is.
    a = jet_product(outs, canonical(i, True))
    a = jet_product(a, exponential(negative(generator(i))))
    for j in reversed(range(1, 5)):
        for ij, row in a[j-1].items():
            for w, val in row.items():
                put(a[j], ij, w+(0,), mul(j, val))
    merge(a[2], correction)
    # Bob applies the weight-two skew first, then the inverse inserted-bit
    # rotation, the base gate, and the common address rotation.
    b = jet_product(canonical(1-i, False), exponential(negative(generator(1-i))))
    b = jet_product(outs, b)
    return a, jet_product(b, exponential(normal, 2))


def transpose(m):
    return {(j, i): {w[::-1]: x for w, x in row.items()}
            for (i, j), row in m.items()}


def charge(i):
    """Four times the metric 2I+D₀ and its first correction."""
    s = (8, 2, 0)
    alpha, beta = (-50, -5, 3), (-18, -1, 1)
    h = {}
    for bit in DIGITS:
        for slot in ADDR:
            j = 4*bit+slot
            c = (1-2*bit)*(1-2*slot) if slot < 2 else 0
            put(h, (j, j), (), plus(s, mul(c, alpha)))
    for k, l in [(0, 7), (3, 5)]:
        put(h, (k, l), (), beta)
        put(h, (l, k), (), beta)
    c = {(u, v): {w: mul((-1)**PHASE[w[0]], a) for w, a in row.items()}
         for (u, v), row in generator(i).items()}
    h1 = {}
    product_matrix(c, h, h1)
    product_matrix(h, c, h1, -1)
    for m, order in ((h, 0), (h1, 1)):
        for u, v in product(ADDR, repeat=2):
            tr = {}
            for bit in DIGITS:
                for w, x in m.get((4*bit+u, 4*bit+v), {}).items():
                    add(tr, w, x)
            target = {(): mul(2, s)} if not order and u == v else {}
            check(tr == target, "partial trace")
    return [transpose(h), transpose(h1), {}, {}, {}]


def cycle(w):
    if len(w) < 2:
        return w
    return min(w[i:]+w[:i] for i in range(len(w)))


def trace(out, u, v, phase, x):
    if x == ZERO:
        return
    key = cycle(u+v)
    add(out, (phase % 2, key), mul(-1 if phase % 4 >= 2 else 1, x))


@lru_cache(maxsize=8192)
def imag(w):
    return sum(PHASE[j] for j in w)


def pair(out, left, right, c=ONE, transposed=False):
    """The exact complex trace of a Hilbert-Schmidt inner product."""
    for u, a in left.items():
        x = times(a, c)
        for v, b in right.items():
            if transposed:
                trace(out, v[::-1], u, imag(v)-imag(u), times(x, b))
            else:
                trace(out, u[::-1], v, imag(v)-imag(u), times(x, b))


def denominator(result, i, gate):
    """In A's coordinates the denominator is Tr A* A Dᵀ."""
    charged = jet_product(gate, charge(i))
    for d in ORDER:
        for j in range(d+1):
            c = mul(comb(d, j)*SCALE//4, ONE)
            for ij, v in charged[d-j].items():
                a = gate[j].get(ij)
                if a:
                    pair(result[d], a, v, c, True)


def amplitudes(gates, d, u, v, a, b):
    """Derivative d at referee bits u,v and local output coordinates a,b."""
    row = {}
    for i, (alice, bob) in enumerate(gates):
        k, p = (u, v) if i == 0 else (v, u)
        for l in ADDR:
            for j in range(d+1):
                coefficient = comb(d, j)
                left = alice[j].get((a, 4*k+l))
                right = bob[d-j].get((b, 4*p+l))
                if left and right:
                    for x, t in left.items():
                        for y, s in right.items():
                            add(row, y+x[::-1], mul(coefficient, times(s, t)))
    return row


def physical(gates, d):
    """Stream all 256 physical rows. The private word is in Bob's order."""
    for u, v, a, b in product(DIGITS, DIGITS, SLOTS, SLOTS):
        terms = amplitudes(gates, d, u, v, a, b)
        if terms:
            yield (2*u+v, a, b), terms


def accumulate(out, terms, c):
    for w, v in terms.items():
        add(out, w, times(v, c))


def endpoints(gates, d):
    # L,R maximize the original four-column expression after scaling away
    # the two Bell factors. Store 16L and 16R to keep the full jet integral.
    left, right = {}, {}
    p, q = (-2, 1, 0), (-16, -2, 1)
    check(times(S, p) == plus(q, (16, 0, 0)) and times(S, q) == p, "endpoint inverse")
    for (r, a, b), row in physical(gates, d):
        if r == a//2:
            k = (a % 2, b % 2, b//2)
            accumulate(left.setdefault(k, {}), row, p)
            accumulate(right.setdefault(k, {}), row, q)
        if r == b//2:
            k = (a % 2, b % 2, a//2)
            accumulate(left.setdefault(k, {}), row, q)
            accumulate(right.setdefault(k, {}), row, p)
    return left, right


def sum_four(gates, sources, d, r, a, b):
    # 16 times the physical sum of the four columns before the factor 1/2.
    row = {}
    if r == a//2:
        accumulate(row, sources[d][0].get((a % 2, b % 2, b//2), {}), ONE)
    if r == b//2:
        accumulate(row, sources[d][1].get((a % 2, b % 2, a//2), {}), ONE)
    u, v = divmod(r, 2)
    accumulate(row, amplitudes(gates, d, u, v, a, b), (16, 0, 0))
    return row


def norm_series(result, vectors, sign):
    for d in ORDER:
        for i in range(d+1):
            if vectors[i] and vectors[d-i]:
                pair(result[d], vectors[i], vectors[d-i], mul(comb(d, i), sign))


def raw_cost(gates):
    # The order-d answer is d! 16² times the unnormalized slack.
    result = [{} for _ in ORDER]
    for i, (a, _) in enumerate(gates):
        denominator(result, i, a)
    print("Denominator", [len(r) for r in result], flush=True)
    sources = [endpoints(gates, d) for d in ORDER]
    for e, f, a, m in product(DIGITS, DIGITS, ADDR, DIGITS):
        norm_series(result, [sources[d][m].get((e, f, a), {}) for d in ORDER], (4, 1, 0))
    for r, a, b in product(ADDR, SLOTS, SLOTS):
        rows = [sum_four(gates, sources, d, r, a, b) for d in ORDER]
        norm_series(result, rows, (-1, 0, 0))
    print("Derivative support", [len(r) for r in result], flush=True)
    return result


def signed_rows(path):
    data, n = json.loads(gzip.decompress(path.read_bytes()))
    check(n == 294 and len(data) == n+15, "matrix size")
    for i, row in enumerate(data):
        visited = set()
        for j, a, b, c, den in row:
            check(i <= j < len(data) and j not in visited and den > 0, "matrix format")
            visited.add(j)
            yield i, j, ratio(mul(factorial(4)*SCALE*(1 if i == j else 2), (a, b, c)), den)


def argument(i):
    if i < 294:
        return [((i+6,), 0, 1)]
    a, b = EDGES[i-294]
    # (H_a H_b − H_b H_a)/(2i), with the factor 2 applied separately.
    return [((a, b), -1, 1), ((b, a), -1, -1)]


def expected(path):
    rows = list(signed_rows(path))
    out = {}
    counts = Counter()
    for i, j, value in rows:
        a = argument(i)
        b = argument(j)
        counts[(i >= 294)+(j >= 294)] += 1
        x = ratio(value, len(a)*len(b))
        for u, p, k in a:
            for v, q, l in b:
                trace(out, u, v, p+q, mul(k*l, x))
    print("Matrix supports", sorted(counts.items()), "oriented cyclic coefficients", len(out))
    return out


def compare(actual, wanted):
    for k in sorted(set(actual) | set(wanted)):
        if actual.get(k, ZERO) != wanted.get(k, ZERO):
            print("First difference", k, actual.get(k), wanted.get(k), flush=True)
            raise ArithmeticError("trace comparison failed")


# A separate replay expands the original bilinear endpoint formula on
# multiplicity two. Gaussian entries are pairs of cubic integers. Only
# the individual normal basis directions are shared with the word replay.
Z = (ZERO, ZERO)
CONE = (ONE, ZERO)


def cadd(a, b):
    return plus(a[0], b[0]), plus(a[1], b[1])


def cscale(n, a):
    return mul(n, a[0]), mul(n, a[1])


def negi(a):
    return a[1], mul(-1, a[0])


def bar(a):
    return a[0], mul(-1, a[1])


def cmul(a, b):
    r = times(a[0], b[0])
    if b[1] == ZERO:
        return r, times(a[1], b[0])
    if a[1] == ZERO:
        return r, times(a[0], b[1])
    return plus(r, mul(-1, times(a[1], b[1]))), plus(times(a[0], b[1]), times(a[1], b[0]))


def cput(out, key, x):
    if x != Z:
        x = cadd(out.get(key, Z), x)
        if x == Z:
            del out[key]
        else:
            out[key] = x


def cmerge(out, src, n=1):
    for k, x in src.items():
        cput(out, k, cscale(n, x))


def ctranspose(a, adjoint=False):
    return {(j, i): bar(x) if adjoint else x for (i, j), x in a.items()}


def cprod(a, b, n=1):
    right, out = defaultdict(list), {}
    for (j, k), y in b.items():
        right[j].append((k, y))
    for (i, j), x in a.items():
        for k, y in right[j]:
            cput(out, (i, k), cscale(n, cmul(x, y)))
    return out


def csum(measure):
    out = {}
    for a in measure:
        cmerge(out, a)
    return out


def ccompose(a, b):
    return [csum(cprod(a[i], b[d-i], comb(d, i)) for i in range(d+1)) for d in ORDER]


ID16 = {(j, j): CONE for j in range(16)}


def cexp(a, order):
    check(ctranspose(a, True) == {k: cscale(-1, v) for k, v in a.items()}, "skew")
    xx = cprod(a, a)
    if order == 1:
        return [ID16, a, xx, cprod(a, xx), cprod(xx, xx)]
    return [ID16, {}, {k: cscale(2, x) for k, x in a.items()}, {}, cprod(a, a, 12)]


def pauli(coords, transposed=False):
    t, x, y, z = coords
    if transposed:
        y = -y
    return [[(mul(t+z, ONE), ZERO), (mul(x, ONE), mul(-y, ONE))],
            [(mul(x, ONE), mul(y, ONE)), (mul(t-z, ONE), ZERO)]]


def evaluate(src, private, alice):
    """Materialize only the linear generators and the constant matrices."""
    out = {}
    for (a, b), row in src.items():
        for w, value in row.items():
            check(len(w) <= 1, "nonlinear input")
            h = pauli(private[w[0]] if w else (1, 0, 0, 0), alice)
            for u, v in product(DIGITS, repeat=2):
                z = cmul((ZERO, value) if imag(w) else (value, ZERO), h[u][v])
                cput(out, (2*a+u, 2*b+v), z)
    return out


def cangle(private, alice, wire=None):
    # i(X⊗H₁ + Y⊗H₂ + Z⊗H₃) and i(X⊗H₄ + Y⊗H₅).
    out = {}
    for index in (0, 1):
        if wire is not None and wire != index:
            continue
        step = 2 if wire is None and index == 1 else 4
        shift = 1 if index == 0 else 4
        x, y, z = [pauli(private[j] if j <= 5 else (0, 0, 0, 0), alice)
                   for j in range(shift, shift+3)]
        for j, u, v in product(SLOTS, DIGITS, DIGITS):
            b = (j//step) % 2
            off = cadd(cscale(-1, negi(x[u][v])), cscale(2*b-1, y[u][v]))
            diag = cscale(2*b-1, negi(z[u][v]))
            cput(out, (2*(j ^ step)+u, 2*j+v), off)
            cput(out, (2*j+u, 2*j+v), diag)
    return out


def gram(coefficients):
    return ccompose([ctranspose(a, True) for a in coefficients], coefficients)


def concrete(i, private, tangent, normal):
    # Explicit 16 by 16 complex gates, with all private and physical
    # tensor factors represented at once.
    coord = {(j, j): {(0,): ONE} for j in SLOTS}
    a = evaluate(canonical(i, True)[0], private, True)
    b = evaluate(canonical(1-i, False)[0], private, False)
    k = cangle(private, True, i)
    h = cangle(private, False, 1-i)
    alice = ccompose(cexp(ctranspose(k, True), 1), [ID16, evaluate(coord, private, True), {}, {}, {}])
    alice = ccompose([a, {}, {}, {}, {}], alice)
    alice = ccompose(cexp(cangle(private, True), 1), alice)
    cmerge(alice[2], evaluate(tangent, private, True))
    bob = cexp(evaluate(normal, private, False), 2)
    bob = ccompose(cexp(ctranspose(h, True), 1), bob)
    bob = ccompose([b, {}, {}, {}, {}], bob)
    bob = ccompose(cexp(cangle(private, False), 1), bob)
    check(gram(bob) == [ID16, {}, {}, {}, {}], "unitary jet")
    g = gram(alice)
    for row in g[:3]:
        for u, v in product(SLOTS, repeat=2):
            check(row.get((u, v), Z) == row.get((u+8, v+8), Z), "unequal bit marginal")
            check((u, v+8) not in row and (u+8, v) not in row, "cross bit marginal")
    # D1 is computed after materializing physical coordinates. Its
    # partial trace over the inserted bit is zero. Any subsequent
    # traceless corrections vanish by the preceding marginal checks.
    metric = evaluate(charge(i)[0], private, False)
    conj = {uv: bar(kij) for uv, kij in k.items()}
    correction = cprod(conj, metric)
    cmerge(correction, cprod(metric, conj), -1)
    for u, v in product(SLOTS, repeat=2):
        check(cadd(correction.get((u, v), Z), correction.get((u+8, v+8), Z)) == Z,
              "charge trace")
    return alice, bob, g, metric, correction


def cinner(a, b, conjugate=True):
    r = Z
    for ij in a.keys() & b.keys():
        r = cadd(r, cmul(bar(a[ij]) if conjugate else a[ij], b[ij]))
    return r


def contract(data):
    # Original mixed physical sum and both Bell endpoint contractions.
    mixed = [{} for _ in ORDER]
    x, y = [{} for _ in ORDER], [{} for _ in ORDER]
    for r in ADDR:
        for i, (a, b, *rest) in enumerate(data):
            j = (r//2 if i == 0 else r % 2)
            k = (r % 2 if i == 0 else r//2)
            aa = [{(t, l % 8): z for (t, l), z in row.items() if l//8 == j} for row in a]
            bt = [{(l % 8, t): z for (t, l), z in row.items() if l//8 == k} for row in b]
            for d, ref in enumerate(ccompose(aa, bt)):
                for (u, v), val in ref.items():
                    cput(mixed[d], (r, u, v), val)
                    if u//4 == r:
                        cput(x[d], (u % 4, v % 4, v//4), val)
                    if v//4 == r:
                        cput(y[d], (u % 4, v % 4, u//4), val)
    # Keep 16 times the order-four derivative.
    total = Z
    for a, b, g, metric, correction in data:
        total = cadd(total, cscale(4, cinner(metric, g[4], False)))
        total = cadd(total, cscale(16, cinner(correction, g[3], False)))
    for j in ORDER:
        h = 4-j
        norm = cscale(16, cinner(mixed[j], mixed[h]))
        same = cadd(cinner(x[j], x[h]), cinner(y[j], y[h]))
        cross = cadd(cinner(x[j], y[h]), cinner(y[j], x[h]))
        norm = cadd(norm, cmul(((-2, 1, 0), ZERO), same))
        norm = cadd(norm, cmul(((-16, -2, 1), ZERO), cross))
        total = cadd(total, cscale(-comb(4, j), norm))
    check(total[1] == ZERO, "imaginary score")
    return mul(16, total[0])


def comm(a, b):
    _, x, y, z = a
    _, u, v, w = b
    return (0, y*w-z*v, z*u-x*w, x*v-y*u)


def dot(a, b):
    # Tr(A B) on the identity and Pauli basis.
    return 2*sum(x*y for x, y in zip(a, b))


def concrete_quadratic(path, coords):
    defects = [comm(coords[i], coords[j]) for i, j in EDGES]
    tests = coords[6:]+defects
    parts = [ZERO, ZERO, ZERO]
    for i, j, value in signed_rows(path):
        key = int(i >= 294)+int(j >= 294)
        parts[key] = plus(parts[key], mul(dot(tests[i], tests[j]), value))
    check(all(x != ZERO for x in parts), "a mixed test vanished")
    check(all(x != (0, 0, 0, 0) for x in defects), "missing commutator")
    return plus(plus(parts[0], parts[1]), parts[2])


def concrete_replay(path):
    from random import Random
    del PHASE[6:]
    a, b = tangents(), skew()
    rng = Random(17336)
    coords = [(rng.choice((-3, -1, 1, 3)), rng.randrange(1, 11), rng.randrange(-9, 1), rng.randrange(1, 15))
              for _ in range(300)]
    target = concrete_quadratic(path, coords)
    calc = contract([concrete(i, coords, a[i], b[i]) for i in DIGITS])
    check(calc == target, ("physical mismatch", calc, target))
    # Two sign-sensitive controls. Negating all normal coordinates flips
    # the imaginary-trace cross term alone. Negating H[0] changes the
    # private-weight contributions while leaving all rotations fixed.
    for lo, hi in ((6, 300), (0, 1)):
        altered = [tuple(-q for q in t) if lo <= i < hi else t
                   for i, t in enumerate(coords)]
        check(concrete_quadratic(path, altered) != calc, "insensitive test")
    print("Physical 2x2 test, exact coefficient in units of 1/384", ratio(calc, 16))
    print("Both sign-sensitive negative controls distinguished.")


def sign_order():
    # s lies on a strictly increasing polynomial branch [5,6].
    scale, lo = 1, 5
    for _ in range(160):
        scale *= 2
        lo *= 2
        z = lo+1
        if z**3-2*z*z*scale-17*z*scale**2+2*scale**3 < 0:
            lo = z
    def sign(x):
        a, b, c = x
        if x == ZERO:
            return 0
        lower = a*scale**2+min(b*lo, b*(lo+1))*scale+min(c*lo**2, c*(lo+1)**2)
        upper = a*scale**2+max(b*lo, b*(lo+1))*scale+max(c*lo**2, c*(lo+1)**2)
        check(lower > 0 or upper < 0, "increase isolating precision")
        return 1 if lower > 0 else -1
    return sign


def reciprocal(d):
    # Cross the two coefficient rows for s and s² to clear denominators.
    a, b, c = d
    h, i, j = times(d, S)
    k, l, m = times(d, (0, 0, 1))
    z = i*m-j*l, l*c-b*m, b*j-c*i
    r, v, w = times(d, z)
    check(r and not (v or w), "inverse check")
    return (r, z) if r > 0 else (-r, mul(-1, z))


def inertia(path, gap):
    """Direct sparse elimination on the shifted 309 by 309 matrix.

    Reverse normal order, followed by the commutators. Positive integer
    row factors preserve every subsequent pivot sign. A zero pivot has to
    have a zero row. The output explicitly bounds the summed squared
    norms of all commutators, including those with the private weight.
    """
    from math import gcd
    sgn = sign_order()
    m = [{} for _ in range(309)]
    def pair_entry(i, j, x):
        v = x if i == j else ratio(x, 2)
        add(m[i], j, v)
        if i != j:
            add(m[j], i, v)
    for i, j, val in signed_rows(path):
        pair_entry(i, j, val)
    # Cyclic trace gives Tr(Cab Ccd − Cac Cbd + Cad Cbc)=0.
    scale = factorial(4)*SCALE
    for (a, b, c, d), shift in [((0, 1, 2, 3), 10), ((1, 2, 4, 5), -22)]:
        for x, y, z, w, n in [(a, b, c, d, 1), (a, c, b, d, -1), (a, d, b, c, 1)]:
            pair_entry(294+EDGES.index((x, y)), 294+EDGES.index((z, w)), mul(2*n*scale*shift, ONE))
    for i in range(294, 309):
        add(m[i], i, mul(-scale*gap, ONE))
    counts = [0, 0]
    for i in list(reversed(range(294)))+list(reversed(range(294, 309))):
        if not m[i]:
            continue
        pivot = m[i].pop(i, ZERO)
        check(sgn(pivot) == 1, ("nonpositive pivot", i))
        counts[int(i >= 294)] += 1
        den, adj = reciprocal(pivot)
        for j in m[i]:
            coeff = times(m[j].pop(i), adj)
            row = {k: mul(den, x) for k, x in m[j].items()}
            for k, x in m[i].items():
                add(row, k, mul(-1, times(x, coeff)))
            h = gcd(*(n for v in row.values() for n in v)) or 1
            m[j] = {k: ratio(x, h) for k, x in row.items()}
        m[i].clear()
    check(not any(m) and counts == [243, 15], ("rank", counts))
    print("Positive pivots by reverse elimination", counts, "after subtracting", gap, "on all defects.")


def replay(path):
    del PHASE[6:]
    a = tangents()
    b = skew()
    g = exponential(generator())
    jet = [gates(i, g, a[i], b[i]) for i in DIGITS]
    print("Generator counts", len(PHASE)-6, len(EDGES), flush=True)
    result = raw_cost(jet)
    for d in range(4):
        compare(result[d], {})
    data = expected(path)
    compare(result[4], data)
    print("Complete comparison of derivatives 0..4 passed.")
    print("Trace sectors", sorted(Counter((len(w), p) for p,w in result[4]).items()))
    print("No reversal grouping used.")


if __name__ == "__main__":
    check(len(sys.argv) <= 2, "give at most one matrix path")
    matrix = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("quadratic.json.gz")
    print("Matrix SHA256", hashlib.sha256(matrix.read_bytes()).hexdigest())
    replay(matrix)
    concrete_replay(matrix)
    inertia(matrix, 3)
    print("All tests passed.")
