"""Independent length and interpolation diagnostics for thermal-continuation."""
from fractions import Fraction as F
from math import ceil, cos, pi, prod

pads = cuts = interpolants = positive_errors = 0
for P in (64, 100, 148, 224, 300, 400):
    for Q in (3**j for j in range(4,9)):
        w = F(P,2*Q)
        assert (Q*w/2).denominator == 1
        for u in range(1,6):
            p = 2*ceil(F(P,2*u))
            v = F(P,p)
            assert 0 <= u-v <= F(2*u*u,P)
            for N in (3**j for j in range(9,13)):
                width = F(int(N*v),N)
                assert P/2 < p*width <= P
                def reciprocal(r,nu):
                    return F(r,2*Q)+F(nu,p)+F(nu,P)*(u-v)+(P-r*w-nu*u)/P
                for r in (1,2,5):
                    for nu in (1,2,3):
                        if r*w + nu*u >= P:
                            continue
                        assert reciprocal(r,nu)==1
                        wrong = reciprocal(r,nu) + F(nu,P)*(v-width)
                        assert (wrong>1)==(width<v)
                        positive_errors+=wrong>1
                        pads+=1
        for i in range(1,9):
            for j in range(1,8):
                for k in (1,5,9):
                    a,b,g=F(i,3),F(j,4),F(k,7)
                    if a+b+g >= F(P,4):
                        continue
                    cuts+=1
                    c,d=F(P,2)-a-g/2,F(P,2)-b-g/2
                    assert c+d==P-a-b-g
                    assert 2*c>P/2 and 2*d>P/2
                    assert 2*a+g+2*c==P and 2*b+g+2*d==P

# Finite diagnostics only. Verify polynomial interpolation at exact rational
# grid points perturbed about Chebyshev nodes and exact extrapolation norm.
for d in range(2,12):
    Q = 3**ceil(8*d**0.5)
    while Q < 64*d**6:
        Q *= 3
    nodes=[F(round(Q*cos((2*i+1)*pi/(2*d))),Q) for i in range(d)]
    assert len(set(nodes))==d
    for n in range(-5,6):
        x=F(n,5)
        weights=[prod((x-t)/(y-t) for t in nodes if t!=y) for y in nodes]
        assert sum(abs(c) for c in weights) <= 2*d*d
        for k in range(d):
            assert sum(c*y**k for c,y in zip(weights,nodes))==x**k
            interpolants+=1
# Equal one-site marginals without separated coarsening noises are insufficient.
assert sum(F(1,2)*j*j for j in (-1,1))==1
assert sum(F(1,4)*i*j for i in (-1,1) for j in (-1,1))==0
print(pads,cuts,interpolants,positive_errors)
