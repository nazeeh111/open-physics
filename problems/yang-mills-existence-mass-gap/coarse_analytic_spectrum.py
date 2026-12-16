#!/usr/bin/env python3
"""Finite controls of the shell cutoff, shifts and corrected spatial test.

Run via Python 3.10 or newer. No lattice measurements. All checks are
exact rational or integer comparisons.
"""
from fractions import Fraction as F
from itertools import product


def shell():
    # Stationary binary chain with E[Z_i Z_j]=t^|i-j|. Its one-step
    # conditional expectation is t on the sign vector, possibly negative.
    # f_l=4^(-l) Z_{-l}, buffer h=1, |T| cutoff at 1/2.
    cases = absolute_error = endpoint_error = 0
    for t in [F(j,8) for j in range(-8,9)]:
        for L in (0,1,4,8):
            aa = [F(1,4**l) for l in range(L+1)]
            w = 0
            if abs(t)>F(1,2):
                w = sum(a*t**(-l-1) * t*(1-t*t) for l,a in enumerate(aa))
            def C(n):
                return sum(a*b*t**abs(2*n-l-m) for l,a in enumerate(aa)
                           for m,b in enumerate(aa))
            c = [C(n) for n in range(15)]
            for n in range(13):
                d = c[n] - 2*c[n+1] + c[n+2]
                main = w*w*t**(2*n)
                assert abs(d-main) <= F(128,4**n)
                if n >= L+1 and abs(t)>F(1,2):
                    assert d == main
                    wrong = sum(a*abs(t)**(-l-1) * t*(1-t*t) for l,a in enumerate(aa))
                    absolute_error += d != wrong**2*t**(2*n)
                    endpoint_error += d != w*w*t**(2*n+2)
                cases += 1
    assert absolute_error and endpoint_error
    return cases, absolute_error, endpoint_error


# Exact Fourier arithmetic on Z/6. Let z=exp(i*pi/3), z^2=z-1.
roots = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d, a*d+b*c+b*d


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def total(rows):
    a,b=0,0
    for u,v in rows:
        a+=u
        b+=v
    return a,b


def div(x,y):
    a,b=y
    den = a*a+a*b+b*b
    assert den
    v = mul(x,(a+b,-b))
    return F(v[0],den),F(v[1],den)


def solve(A,y):
    c = [list(r)+[v] for r,v in zip(A,y)]
    for k in range(len(c)):
        j=next(i for i in range(k,len(c)) if c[i][k] != (0,0))
        c[k],c[j] = c[j],c[k]
        c[k]=[div(v,c[k][k]) for v in c[k]]
        for i in range(len(c)):
            if i==k:
                continue
            z=mul((-1,0),c[i][k])
            c[i]=[add(b,mul(z,h)) for b,h in zip(c[i],c[k])]
    return [r[-1] for r in c]


def fourier(v,m):
    return total(mul(x,roots[(-k*m)%6]) for k,x in enumerate(v))


def erase(v,B):
    # B is a set of forbidden spatial frequencies. The bump equals
    # one on 2,3,4 and vanishes on the low interval 5,0,1.
    outside=(2,3,4)
    A=[[total(roots[((k-l)*t)%6] for t in outside) for k in B] for l in B]
    d=solve(A,[fourier(v,l) for l in B])
    w=list(v)
    for t in outside:
        w[t]=add(v[t],total(mul(c,roots[(t*k+3)%6]) for c,k in zip(d,B)))
    assert all(fourier(w,k)==(0,0) for k in B)
    assert all(v[k]==w[k] for k in (5,0,1))
    return w


def correction():
    # A spatially uniform invisible background can change the original
    # measure arbitrarily. A carrier at any erased frequency is invisible
    # too. Test all characters of the 6^3 torus by separation of variables.
    B=((-1,0,1),(-2,0,2),(0,1))
    probes=[[roots[(k*t)%6] for t in range(6)] for k in range(6)]
    corrected=[[erase(v,b) for v in probes] for b in B]
    for a,bb in enumerate(B):
        for c in corrected[a]:
            assert c == erase(c,bb)
    # Support points and positive weights of a true low-momentum measure.
    support=[((0,0,0),4), ((1,0,0),7), ((5,1,0),9), ((0,5,5),3)]
    def low(f):
        return total(mul((w,0),mul(mul(f[0][s[0]],f[1][s[1]]),f[2][s[2]]))
                     for s,w in support)
    def block(f):
        a,b,c=f
        white=mul(total(a),mul(b[2],c[3]))
        # Nonnegative frequencies 0,2,-2 in the second angle.
        carrier=add(mul((3,0),total(b)),add(fourier(b,2),fourier(b,-2)))
        return add(low(f),add(white,mul(carrier,mul(a[4],c[1]))))
    cases = invisible = raw_bad = 0
    for word in product(range(6),repeat=3):
        ff=[probes[n] for n in word]
        gg=[corrected[j][n] for j,n in enumerate(word)]
        assert low(ff)==low(gg)==block(gg)
        raw_bad += low(ff)!=block(ff)
        if all(k not in {d%6 for d in b} for k,b in zip(word,B)):
            assert low(ff)==block(ff)
            invisible += 1
        cases += 1
    assert raw_bad and invisible
    return cases, invisible, raw_bad


if __name__ == "__main__":
    print("shell tests, wrong absolute powers, wrong endpoint", shell())
    print("joint tests, allowed characters, raw discrepancies", correction())
