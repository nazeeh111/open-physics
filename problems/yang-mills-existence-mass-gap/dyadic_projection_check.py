"""Independent exact tests of the multi-root section and SU(2) seam.

No imports from the submitted dyadic gauge verifier.  Extract rows of the
inverse change directly from path sums on the full torus.  Replacing all
box coordinates by global tree cycles and root differences must give the
Jacobian claimed for the global gradient split (before normalizing the
cycle basis).  Run with Python 3 and assertions enabled.
"""
from fractions import Fraction
from itertools import product
from math import atan2, cos, sin, sqrt


def determinant(rows, size):
    # Exact sparse row reduction. Columns may be permuted arbitrarily.
    assert len(rows) == size
    pivots = {}
    absdet = Fraction(1)
    for row in rows:
        row = {i: Fraction(v) for i, v in row.items() if v}
        while row:
            k = min(row)
            q = row[k]
            if k not in pivots:
                absdet *= abs(q)
                pivots[k] = {i: v/q for i, v in row.items()}
                break
            for i, z in pivots[k].items():
                new = row.get(i, 0) - q*z
                if new:
                    row[i] = new
                else:
                    row.pop(i, None)
        else:
            return 0
    return absdet


def mixed(rows):
    r = {}
    for k, row in rows:
        for e, a in row.items():
            r[e] = r.get(e, 0) + k*a
    return {e: a for e, a in r.items() if a}


def check(segments):
    n = sum(segments[0])
    assert all(sum(s) == n for s in segments)
    blocks = [[tuple(range(sum(s[:j]), sum(s[:j+1])))
               for j in range(len(s))] for s in segments]
    sites = list(product(range(n), repeat=3))
    edges = [(x,i) for x in sites for i in range(3)]
    zero = (0,0,0)
    def move(x, i, a):
        return x[:i]+(a,)+x[i+1:]
    def seg(x, i, y):
        # segment from x to y_i, no winding inside a box
        a, b = x[i], y
        return {(move(x, i, k),i): 1 if a < b else -1
                for k in range(min(a,b), max(a,b))}
    def rootpath(x):
        paths = [seg(x[:i]+zero[i:], i, x[i]) for i in range(3)]
        return mixed([(1, path) for path in paths])
    def tree(x,i):
        return x[i] < n-1 and sum(x[i+1:]) == 0
    cycles = []
    for x,i in edges:
        if not tree(x,i):
            y = move(x,i,(x[i]+1) % n)
            cycles.append(mixed([(1,{(x,i):1}), (1,rootpath(x)), (-1,rootpath(y))]))
    # Direct extraction on local boxes.
    B, U, theta = [], [], []
    interior = set()
    mid = 0
    J = 1
    for box in product(*blocks):
        o = tuple(axis[0] for axis in box)
        if o != zero:
            theta.append(rootpath(o))
        for x in product(*box):
            for i in range(3):
                if x[i] != box[i][-1]:
                    interior.add((x,i))
        grid = tuple((v[0], v[-1]) for v in box)
        for x in product(*grid):
            for i in range(3):
                if x[i] == o[i]:
                    keep = x[i+1:] != o[i+1:]
                    (U if keep else B).append(seg(x, i, grid[i][1]))
        while grid != box:
            old = grid
            grid = tuple(tuple(sorted(set(v) | {(a+b)//2 for a,b in zip(v,v[1:])}))
                         for v in old)
            for x in product(*grid):
                split = [i for i in range(3) if x[i] not in old[i]]
                if not split:
                    continue
                # All links incoming to x, signed toward x.
                star = []
                for i in split:
                    for k in [grid[i].index(x[i])-1, grid[i].index(x[i])+1]:
                        y = move(x,i,grid[i][k])
                        star.append(seg(y,i,x[i]))
                B.append(mixed([(1,row) for row in star]))
                if len(star)==2:
                    mid += 1
                else:
                    J *= len(star)
                    U.extend(star[:-1])
                for i in set(range(3)) - set(split):
                    if x[i]+1 in old[i]:
                        U.append(seg(x,i,x[i]+1))
    U.extend({edge: 1} for edge in edges if edge not in interior)
    assert len(B) == len(sites)-(len(theta)+1)
    extraction = determinant(B+U, len(edges))
    global_det = determinant(B+theta+cycles, len(edges))
    assert extraction == 2**mid
    assert global_det == extraction * J
    if theta:
        wrong = B+theta[:-1]+[theta[0] if len(theta)>1 else {}]+cycles
        assert determinant(wrong, len(edges)) == 0
    return n, len(theta)+1, len(edges), mid, J


def norm(v):
    return sqrt(sum(x*x for x in v))


def add(v,w):
    return tuple(x+y for x,y in zip(v,w))


def scale(c,v):
    return tuple(c*x for x in v)


def exp_map(v):
    t = norm(v)
    return (cos(t),)+scale(sin(t)/t if t else 1.,v)


def qprod(q,p):
    a,b,c,d = q
    e,f,g,h = p
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)


def seam():
    checks = fails = 0
    for i,j,k in product(range(1,7), repeat=3):
        # Nonzero relative rotation, nonzero crossing field and near coincidences.
        a = scale(2.**(-i), (.31,-.23,.11))
        delta = scale(2.**(-i-j), (.03,.37,-.19))
        b = add(a,delta)
        x = scale(2.**(-i-k), (-.09,.12,.04))
        for x in (x, (0.,0.,0.)):
            bound = (norm(a)+norm(b))**2*norm(delta)
            bound += (norm(a)+norm(b)+norm(x))*norm(x)
            for shift in (-.5,0.):
                q = (1.,0.,0.,0.)
                for v in (scale(1+shift,a),x,scale(-1,b),scale(-shift,a)):
                    q = qprod(q,exp_map(v))
                s = norm(q[1:])
                z = scale(atan2(s,q[0])/s,q[1:])
                err = norm(add(add(z,delta), scale(-1,x)))
                if shift:
                    assert err <= 4*bound
                    checks += 1
                elif err > 4*bound:
                    fails += 1
    assert fails > 0
    return checks, fails


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for cuts in [((4,),)*3, ((2,2),(4,),(2,2)), ((2,3),(3,2),(2,3)),
                 ((2,3),(5,),(5,))]:
        print("Side, boxes, edges, midpoints, section determinant", check(cuts))
    print("SU(2) instances passed, controls outside target",seam())

