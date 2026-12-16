"""Independent finite controls for central-repairs, §§4–6."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def mass(sign, p):
    return p if sign == 1 else 1-p


def expect(weights, fn):
    return sum(w*fn(row) for row,w in weights.items())


def conditional(weights, key, value):
    numerator, denominator = defaultdict(F), defaultdict(F)
    for row, w in weights.items():
        numerator[key(row)] += w*value(row)
        denominator[key(row)] += w
    return lambda row: numerator[key(row)]/denominator[key(row)]


def gram(p,q,r):
    # Independent reflected channels given a central spin. The observations
    # after the second and third transitions give the two block levels.
    odds = {}
    for b,x,y,a,c,e,g in product((-1,1),repeat=7):
        row = (x*b,y*b,a*x*b,c*y*b,e*a*x*b,g*c*y*b)
        odds[row] = odds.get(row,F(0)) + mass(x,p)*mass(y,p)*mass(a,q)*mass(c,q)*mass(e,r)*mass(g,r)/2
    assert sum(odds.values()) == 1
    def theta(row): return tuple(row[i^1] for i in range(6))
    def reflect(f,g): return expect(odds, lambda v:f(theta(v))*g(v))
    def sub(f,g): return lambda v:f(v)-g(v)
    coarse = lambda v:v[4:]
    fine = lambda v:v[2:4]
    X = lambda v:v[0]
    A = conditional(odds,coarse,X)
    B = conditional(odds,fine,X)
    P = conditional(odds,lambda v:v[4],X)
    R = conditional(odds,lambda v:v[2],X)
    tower = conditional(odds,coarse,B)
    assert all(tower(v)==A(v) for v in odds)
    assert reflect(A,B)==reflect(A,A)
    assert reflect(A,A)!=expect(odds,lambda v:A(v)**2)
    left = reflect(sub(X,P),sub(X,P))
    main = reflect(X,X)-reflect(A,A)
    correction = reflect(sub(A,P),sub(A,P))
    assert left == main+correction and correction != 0
    assert reflect(P,R)**2 <= reflect(P,P)*reflect(R,R)
    # A tilt by a fine observation need not preserve the coarser tower.
    tilted = {v:w for v,w in odds.items() if v[2]>0}
    fail = conditional(tilted,coarse,B)
    assert any(fail(v)!=A(v) for v in tilted)


def rare_phi(n):
    # Saturated power factors show why a square root of w is insufficient.
    w=F(1,4**n)
    b=F(1,9)
    assert (w*b)/w == b
    assert F(1,2**n)*b/w == (2**n)*b
    # Test the rounded physical grid used on the heat bound. Eliminate
    # square roots by comparing squares in rational arithmetic.
    for l in range(1,11):
        for k in range(1,8):
            a,u,lam=F(1,3**k),F(1,l),F(5*n,7)
            s=(lam/(2*u))**2
            t=(s//a+1)*a
            assert s < t <= s+a
            cmp = t*u+lam*lam/(4*u)-a*u
            assert cmp <= 0 or cmp**2 <= t*lam**2
    # Rounding cost is necessary if the real maximizer misses the grid.
    assert (t*u+lam*lam/(4*u))**2 > t*lam**2


if __name__ == "__main__":
    for params in product((F(2,3),F(3,4),F(4,5)),repeat=3):
        gram(*params)
    for n in range(1,17):
        rare_phi(n)
    print("27 exact reflected channels, 16 rare weights and 1120 grid rounding checks passed")
    print("Wrong Gram form, dropped residual, general fine-field tilt and cost-free rounding rejected")
