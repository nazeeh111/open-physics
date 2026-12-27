"""Four terminal reductions. The input to each reduction is checked here."""
from collections import Counter
from itertools import combinations, product
from math import comb, lcm

from charts import check, sign
from rows import System, clean, echelon, extend, implies, residue
from split import consistent


def scale(row):
    return lcm(*(x.denominator for x in row.values()))


def encode(A, M, Z, D):
    # One common denominator for the entire physical array Z. The
    # separate equations of M may instead be scaled independently.
    out = []
    free = {x: i for i, x in enumerate(sorted(D))}
    def line(*t):
        out.append(' '.join(map(str, t)))
    line(len(D), len(M), len(A.zero), len(A.H))
    for j, q in A.H:
        line(j, *q)
    for s, (w, d) in sorted(A.X.items()):
        line(s, d, *A.conjugate(w))
    def emit(row, multiplier):
        line(len(row))
        for (i, w), c in sorted(row.items()):
            q = multiplier*c
            check(int(q) == q and q != 0, 'integer scaling')
            line(free[i], int(q), *w)
    for r in M:
        emit(r, scale(r))
    m = lcm(*(scale(r) for r in Z))
    for r in Z:
        emit(r, m)
    return ('\n'.join(out)+'\n').encode()


def five_term(A):
    # Positive variables u and v. The first has been set to 1 so v^2 = 2.
    check(A.p == 8 and A.m == 2 and not any(residue(A.H, (0,)*8+(1, 0, 0))),
          'equal first magnitudes')
    for f in (3, 12, 96):
        R = Counter()
        for i, (u, c) in A.X.items():
            if not i & f and i ^ f in A.X:
                v, d = A.X[i ^ f]
                w, s = A.add(u, A.conjugate(v))
                check(w[-2] == 0 and w[-1] in (0, 2), 'five-term magnitudes')
                R[w[:-2]] += c*d*s*(1 if not w[-1] else 2)
        if len(clean(R)) == 1:
            return True
    return False


def covered_by_signs(A, avoid):
    for K in avoid:
        for _, q in K:
            if any(residue(A.H, tuple(2*v for v in q))):
                continue
            if all(not consistent(extend(A.H, (q[:-1]+(s,),)), avoid)
                   for s in (0, 1)):
                return True
    return False


def pair_minor(P, Q):
    result = Counter()
    for (i, x), a in P.items():
        for (j, y), b in Q.items():
            if i != j:
                result[tuple(c+d for c, d in zip(x, y))] += a*b*(1 if i < j else -1)
    return clean(result)


def shifted(P, inverse=False):
    if not P:
        return {}
    k = -1 if inverse else 1
    low = [min(k*x for x in t) for t in zip(*P)]
    return {tuple(k*x-y for x, y in zip(t, low)): v for t, v in P.items()}


def sectors(A, M, Z, D, avoid):
    """Support 23. The three signs have binary masks 76, 112 and 23."""
    masks = (76, 112, 23)
    def syndrome(i):
        return sum(1 << j for j, h in enumerate(masks) if sign(h & i) < 0)
    check(A.p == 4 and not A.m and all(syndrome(i) == 0 for i in A.S), 'sectors')
    check(not any(residue(A.H, (1, 1, 0, -1, 1))), 'ab = -d')
    for q in (0, 1):
        check(not consistent(extend(A.H, ((0, 0, 1, -1, q),)), avoid), 'c != +/-d')
    check(all(syndrome(i) == syndrome(j) for i, row in enumerate(Z)
              for j, _ in row), 'syndrome preservation')
    check(all(syndrome(i) not in (0, 4) for i in D), 'missing sectors')
    # At least one of sectors 2 and 6 must occur. Otherwise mask 76
    # is a weight-three parity with opposite actions on the line and plane.
    for h, u in ((2, -1), (6, 1)):
        block = {i for i in D if syndrome(i) == h}
        check(len(block) == 2, 'two free rows')
        L = [r for r in M if all(i in block for i, _ in r)]
        target = {(0, 1, 2): 1, (1, 1, 2): 2*u, (2, 1, 2): 1,
                  (3, 0, 0): -1, (3, 1, 0): -2*u, (3, 2, 0): -1}
        found = False
        for P, Q in combinations(L, 2):
            U = pair_minor(P, Q)
            check(all(not a for a, b, c, d in U), 'three parameters')
            V = shifted({(b, c, c+d): v for (a, b, c, d), v in U.items()})
            if V.keys() == target.keys() and all(
                    V[i] == t*V[(0, 1, 2)] for i, t in target.items()):
                found = True
                break
        check(found, 'sector determinant')
    # The argument with absolute values in the paper gives
    # d=s b, c=s b^(2h), a=-s, where s is a sign and h is zero or one.
    for e, h in product(range(2), repeat=2):
        def one(w):
            a, b, c, d = w
            return (b+2*h*c+d,), 1-2*((a+e*(a+c+d)) % 2)
        X = []
        for w, v in A.X.values():
            t, s = one(w)
            X.append((s*v, *t))
        reduced = System(A.S, (1, 0, X))
        def project(row):
            result = Counter()
            for (i, w), x in row.items():
                t, s = one(w)
                result[i, t] += s*x
            return clean(result)
        new = reduced.refine(list(map(project, M)), list(map(project, Z)), D)
        yield (reduced, *new)


def five_rows(A, M, Z, D):
    """Support 26. Use b,c as coordinates and the two signed relations."""
    check(A.p == 4 and not A.m and len(D) == 5, 'five free rows')
    check(implies(A.H, [(0, (1, 1, 0, -1, 1)), (1, (0, 2, -1, -1, 1))]),
          'a=b/c, d=-b^2/c')
    idx = {x: i for i, x in enumerate(sorted(D))}
    def project(row):
        result = Counter()
        t = scale(row)
        for (i, (a, b, c, d)), x in row.items():
            result[idx[i], (b+2*d+a, c-d-a)] += int(x*t)*(-1 if d % 2 else 1)
        return clean(result)
    R = list(map(project, M))
    def part(B):
        return [r for r in R if r and all(i in B for i, w in r)]
    U, V, W = map(part, [{0, 2}, {1}, {3, 4}])
    # The 2 by 2 minors and their conjugates force full rank on {0,2}.
    L = [shifted(m, rev) for P, Q in combinations(U, 2)
         if (m := pair_minor(P, Q)) for rev in (False, True)]
    check(any(len(r) == 1 for r in echelon(L).values()), 'nonvanishing minor')
    check({(3, (-1, 1)): -1, (3, (0, 0)): -1, (4, (-1, 1)): 1,
           (4, (0, 0)): -1} in W, 'nonzero row on last two columns')
    # Two dimensions require coordinate 1. Its polynomial multiplied
    # by c^3 is -(c+b)^4 + c(c-b)^4.
    f = {(1, (i, 1-i)): -comb(4, i) for i in range(5)}
    f.update({(1, (i, 2-i)): (-1)**i*comb(4, i) for i in range(5)})
    check(f in V, 'fourth-power difference')
    # At b=+/-i, c=1 the entire kernel can have dimension at most two.
    # If it has dimension two, it contains the coordinate vector at 1.
    for e in (1, -1):
        mass = []
        for row in Z:
            re, im = 0, 0
            for (i, (a, b, c, d)), x in row.items():
                if idx[i] == 1:
                    h = (e*(a+b)) % 4
                    if h % 2:
                        im += x*(2-h)
                    else:
                        re += x*(1-h)
            mass.append(re**2+im**2)
        z = sum(sign(i & 3)*t for i, t in enumerate(mass))
        check(3*z == sum(mass) > 0, 'nonzero expectation on mask 3')
