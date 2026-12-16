"""Independent controls for midpoint propagation and real Laplace gaps."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as Q
from cmath import exp
from math import cos,sin,cosh,sinh

def plus(p,i,n):
    return tuple((x+(i==j))%n for j,x in enumerate(p))


def check_grid(n):
    rows=defaultdict(set)
    for p in product(range(n),repeat=4):
        for i in range(4):
            for j in range(i):
                sides=((p,i),(p,j),(plus(p,i,n),j),(plus(p,j,n),i))
                for e in sides:
                    for f in sides:
                        if e==f: continue
                        assert f not in rows[e]
                        rows[e].add(f)
    midpoint=lambda e:2*e[0][0]+(e[1]==0)
    for e,neigh in rows.items():
        assert len(neigh)==18
        dist=[abs(midpoint(e)-midpoint(f)) for f in neigh]
        d2=[min(x,2*n-x)**2 for x in dist]
        assert max(d2)<=4 and sum(d2)==12
    return len(rows)


def check_coef():
    cases=0
    for a in (0.0001,0.01,0.4,1,4):
        for d in (-1,-0.5,-0.2,0.2,0.5,1):
            for theta in (0.001,0.1,0.5,1,2,3,4,5,6):
                phi=-a*cos(theta/2)/sin(theta/2)
                c=((1-cos(theta))*(exp(1j*phi*d)-cosh(a*d))
                   +1j*sin(theta)*sinh(a*d))
                assert abs(c) <= (a*d)**2*exp(a).real + 1e-13
                cases+=1
    return cases


def check_resolvent():
    cases=0
    for s,x,y,t in product(range(2,7),range(-9,10),range(-1,2),range(-10,11)):
        # p=s+it, z=(x+iy)^2 with the cone parameter equal to one.
        square=(s*s-t*t+x*x-y*y)**2+4*(s*t+x*y)**2
        assert square >= (s-1)**2*(s*s+t*t)
        cases+=1
    return cases


print(sum(check_grid(n) for n in (5,6)), "link rows,", check_coef(),
      "Taylor controls,", check_resolvent(), "exact Laplace lower bounds")
