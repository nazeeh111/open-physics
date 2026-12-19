"""Independent finite controls for the two thermal preprints.

Run with python3 -ISB shift_review_check.py.
All checks are exact. The tensor and density examples are not Wilson systems.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial, comb


def gaussian(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def mixed(j):
    # X_- and X_+ have sizes 2 and 3. A has size 9, B has size 1.
    # K^-_{x r}(a) = h0[x] h0[r] i^(x+2r) 1[a=3x+r].
    # K^+_{y s}(a) = k0[y] k0[s] i^(y-s)   1[a=3y+s].
    # The two E matrices are rank one with respective nonzero spectra 17,98.
    h0, k0 = (1, 2), (3, 2, 1)
    phase = ((1,0), (0,1), (-1,0), (0,-1))
    rows = {}
    square = 0
    for x,r,y,s in product(range(2),range(2),range(3),range(3)):
        d = h0[x]*h0[r]*k0[y]*k0[s]
        coeff = tuple(d*t for t in phase[(y-s-x-2*r)%4])
        for middle in product(range(9),repeat=j-1):
            a = x,y,(3*x+r,*middle)
            b = r,s,(*middle,3*y+s)
            rows.setdefault(a,[]).append((b,coeff))
            square += d*d
    # Non-normality is pronounced. The naive HS estimate at one step fails.
    assert square == 25*196*9**(j-1) > 17*98
    assert any(b not in rows for row in rows.values() for b,_ in row)
    n = 6*j+1
    traces = [(0,0)]*(n+1)
    # Propagate each possible start using Gaussian integers only.
    for root in rows:
        current = {root:(1,0)}
        for r in range(1,n+1):
            next_column = {}
            for a,w in current.items():
                for b,coeff in rows.get(a,()):
                    next_column[b] = add(next_column.get(b,(0,0)),gaussian(w,coeff))
            current = next_column
            if not current:
                break
            traces[r] = add(traces[r],current.get(root,(0,0)))
    # Direct closure of labels enforces y_i=x_{i+j}. The product of
    # transition phases is i^(sum x_i), so all delays have the same trace.
    expected = (1,0)
    for r in range(1,n+1):
        expected = gaussian(expected,(9,16))
        assert traces[r] == expected
    assert sum(t*t for t in traces[n]) == 337**n < 337**(n-6*j)*(17*98)**(6*j)
    return traces[n]


def cubature():
    # U(1), beta=4, l=2. One link in six plaquettes, all other links
    # fixed at identity. Ignore the common exponential constant.
    # Haar angular average is the Laurent constant. The m-point root
    # average retains all multiples of m.
    def mult(a,b):
        out = {}
        for x,v in a.items():
            for y,w in b.items():
                out[x+y] = out.get(x+y,0)+v*w
        return out
    # 1+(2+z+1/z)+(2+z+1/z)^2/2
    poly = {i:sum(Q(comb(2*k,i+k),factorial(k)) for k in range(abs(i),3))
            for i in range(-2,3)}
    c = {0:Q(1)}
    for _ in range(12):
        c = mult(c,poly)
    def alias(m):
        return sum(v for i,v in c.items() if i%m==0)-c[0]
    assert alias(24) == Q(1,2048) and alias(25) == alias(193) == 0
    return alias(24)


def overlaps(e):
    # Rank-one noncommuting density matrices from normalized real vectors.
    v = [(1,0),(1,1),(2,1)]
    g = [a*a+b*b for a,b in v]
    w = [Q(i,14) for i in (1,1,12)]
    x,y,z = (sum((1-e)*p*a[i]*a[j]/b for a,b,p in zip(v,g,w))
             + (e/2 if i==j else 0) for i,j in ((0,0),(0,1),(1,1)))
    C = []
    for i,(a,b) in enumerate(v):
        C.append([(a*c+b*d)*(z*a*c+x*b*d-y*(a*d+b*c))/(g[i]*g[j]*(x*z-y*y))
                  for j,(c,d) in enumerate(v)])
    for sign in (1,-1):
        # sign=1 gives C-11*. sign=-1 gives diag(1/w)/(1-e)-C.
        D = [[sign*C[i][j] + (-1 if sign==1 else Q(int(i==j),1)/w[i]/(1-e))
              for j in range(3)] for i in range(3)]
        assert min(D[i][i] for i in range(3))>=0
        assert min(D[i][i]*D[j][j]-D[i][j]**2 for i,j in product(range(3),repeat=2))>=0
        assert sum(D[0][i]*(D[1][(i+1)%3]*D[2][(i+2)%3]
                             -D[1][(i+2)%3]*D[2][(i+1)%3]) for i in range(3))>=0
    # Energies log(12),log(12),0, momenta 0,1,0. At time T/2 and
    # displacement pi, the phases are +,-,+, with weights 1,1,sqrt(12)
    # after scaling. Shifted quadratic form exceeds the zero-shift one.
    assert C[0][1]<0<C[1][2]
    assert C[0][1]**2 > 12*C[1][2]**2
    return C[0][1]


if __name__=='__main__':
    for j in (1,2,3):
        print("delay",j,"odd trace",mixed(j))
    print("24-node alias",cubature())
    for eps in (Q(0),Q(1,256)):
        print("epsilon",eps,"signed overlap",overlaps(eps))
