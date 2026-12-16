"""Exact checks for Cyclic entropy bounds for tunneling in lattice gauge theory.

Only finite identities and the stated countertests are exercised.
No output is an asymptotic claim about Wilson theory.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random


def matmul(a,b):
    return [[sum((x*y for x,y in zip(row,col)),F(0)) for col in zip(*b)]
            for row in a]


def mv(a,y):
    return [sum((x*t for x,t in zip(row,y)),F(0)) for row in a]


def two_cuts(rng):
    """Substochastic restriction, selected diagonal and arithmetic-geometric mean."""
    cases = missed = squared = 0
    for q in range(3,8):
        for _ in range(4):
            weights = [rng.randrange(1,8) for _ in range(q)]
            k = [[F(weights[(j-i)%q],sum(weights)) for j in range(q)]
                 for i in range(q)]
            p = matmul(k,list(zip(*k)))
            assert all(sum(row)==1 for row in p)
            subset = set(rng.sample(range(q),q-1))
            pg = [[p[i][j] if i in subset and j in subset else F(0)
                   for j in range(q)] for i in range(q)]
            z = [F(x,13) for x in [3,4,12]+[0]*(q-3)]
            assert sum(t*t for t in z)==1
            p0,pg0 = p,pg
            for _ in range(3):
                a,b = matmul(p0,p0),matmul(pg0,pg0)
                g = mv(pg0,z)
                for i in subset:
                    den = b[i][i]
                    assert den > 0
                    theta = g[i]**2/den
                    assert 0 <= theta <= 1 and theta*den == g[i]**2
                    missed += (g[i]**2/a[i][i])*den != g[i]**2
                    cases += 1
                A = sorted(subset)[:max(1,q//2)]
                B = sorted(subset)[-(q//2):]
                entries = [p0[i][j] for i in A for j in B]
                n = len(entries)
                # Uniform independent endpoint weights.  Taking the positive
                # square root of the pointwise squared kernel leaves p0.
                assert (sum(entries)/n)**n >= prod(entries)
                assert sum(t*t for t in p0[0]) == a[0][0]
                squared += a[0][0] != p0[0][0]**2
                p0,pg0 = a,b
    assert missed == cases and squared == 60
    print(cases,"cut identities and rejected unrestricted denominators,",
          squared,"rejected operator squares")


def cover(dims,h,rng):
    """Finite, exactly tie-broken balls at different scales and periods."""
    points = list(product(*(range(t) for t in dims)))
    radix = 1+max(dims)
    # For these finite periods, mixed-radix tie breaking realizes the same
    # shell cardinality as the irrational perturbation in the proof.
    unit = 100*h*radix**4
    def length(x):
        a = [min(t,d-t) for t,d in zip(x,dims)]
        return max(a)*unit+sum(t*radix**i for i,t in enumerate(a))
    def add(x,y):
        return tuple((s+t)%d for s,t,d in zip(x,y,dims))
    def dist(x,y):
        return length(tuple((s-t)%d for s,t,d in zip(x,y,dims)))
    table = {}
    for x in points:
        t = length(x)
        if t <= h*unit:
            table.setdefault(t,[]).append(x)
    levels = sorted(table)
    assert max(map(len,table.values()))<=16
    assert sum(map(len,table.values()))>16
    weights = {p:rng.randrange(0,9) for p in points}
    selected = []
    for center in points:
        mass = 0
        members = []
        for r in levels:
            for offset in table[r]:
                point = add(center,offset)
                mass += weights[point]
                members.append(point)
            if mass >= 500:
                break
        else:
            r = h*unit
        assert mass <= 1000 and (mass>=500 or r==h*unit)
        selected.append((r,center,members))
    coverage = {p:[] for p in points}
    for r,c,members in sorted(selected,reverse=True):
        if coverage[c]:
            continue
        k = r//unit
        for x in members:
            for y in coverage[x]:
                assert dist(c,y) > max(dist(c,x),dist(y,x))
            coverage[x].append(c)
            v = list(x)
            for j,d in enumerate(dims):
                displacement = (v[j]-c[j])%d
                if displacement > d//2:
                    displacement -= d
                if k>0 and abs(displacement)==k:
                    v[j]=(v[j]-(1 if displacement>0 else -1))%d
                    assert dist(tuple(v),c)<=r
            assert k==0 or max(min((s-t)%d,(t-s)%d) for s,t,d in zip(v,c,dims))<k
    assert all(coverage.values())
    return len(points),max(map(len,coverage.values()))


def ball_tests(rng):
    tests = [cover((6,7,r,6),h,rng) for r in (1,2,4,5) for h in (2,3)]
    print(sum(t[0] for t in tests),"covered vertices across",len(tests),
          "patterns, maximum observed overlap",max(t[1] for t in tests))


def quaternion_mul(p,q):
    a,b,c,d=p
    w,x,y,z=q
    return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)


def negimag(q):
    a,b,c,d=q
    return (a,-b,-c,-d)


def qnorm(q):
    return sum(t*t for t in q)


def qadd(p,q):
    return tuple(x+y for x,y in zip(p,q))


def scale(t,q):
    return tuple(t*x for x in q)


def horizontal_lift(rng):
    """The tangent identity on noncommuting real unit quaternion prefixes."""
    I = (1,0,0,0)
    mul = quaternion_mul
    count = signfail = framefail = 0
    for R in range(1,13):
        for _ in range(8):
            pref = [I]
            for i in range(R):
                a,b,c=(rng.randrange(-4,5) for _ in range(3))
                t=a*a+b*b+c*c
                pref.append(scale(F(1,1+t),(1-t,2*a,2*b,2*c)))
            X=(0,1,2,-3)
            dots = [scale(F(i,R),mul(X,u)) for i,u in enumerate(pref)]
            dsum=0
            P=I
            for i in range(R):
                q=negimag(pref[i])
                v=mul(q,pref[i+1])
                P=mul(P,v)
                assert P==pref[i+1] and qnorm(v)==1
                a=mul(negimag(dots[i]),pref[i+1])
                b=mul(q,dots[i+1])
                derivative=qadd(a,b)
                assert derivative==scale(F(1,R),mul(mul(q,X),pref[i+1]))
                dsum += qnorm(derivative)
                signfail += qadd(scale(-1,a),b) != derivative
                framefail += scale(F(1,R),mul(X,v)) != derivative
                count += 1
            assert dsum==F(qnorm(X),R)
    assert signfail>400 and framefail>400
    print(count,"prefix derivatives,",signfail,"wrong inverse signs and",
          framefail,"untransported velocities rejected")


def deck_correction(rng):
    """Eliminate central face factors along a tree on a periodic square lattice."""
    total=obstructions=0
    for H in (4,5,8):
        faces=list(product(range(H),repeat=2))
        root=(0,0)
        for order in (2,3,5,8):
            for _ in range(7):
                original={p:rng.randrange(order) for p in faces}
                state=original.copy()
                for i,j in sorted(faces,key=sum,reverse=True):
                    if (i,j)==root:
                        continue
                    parent=(i-1,j) if i else (i,j-1)
                    p=(i,j)
                    state[parent]=(state[parent]+state[p])%order
                    state[p]=0
                assert all(v==0 for k,v in state.items() if k!=root)
                assert state[root]==sum(original.values())%order
                obstructions+=state[root]!=0
                total+=1
    assert obstructions > 40
    print(total,"dual-tree corrections,",obstructions,"nontrivial residual factors")


if __name__=="__main__":
    rng=Random(2026121501)
    two_cuts(rng)
    ball_tests(rng)
    horizontal_lift(rng)
    deck_correction(rng)
