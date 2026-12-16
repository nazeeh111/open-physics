"""Exact finite controls of moments, extremizers, and smoothing recurrences."""
from fractions import Fraction as Q
from math import comb, factorial


def moment(k):
    return 960*4**k*factorial(k+4)*factorial(k+1)


def direct_moment(k):
    beta = Q(2,7)
    for j in range(1,k+2):
        beta *= Q(2*j,2*j+7)
    return factorial(9+2*k)*beta


def inner(f,g):
    return sum((x*y*moment(i+j) for i,x in enumerate(f)
                for j,y in enumerate(g)), Q(0))


def exact_heat():
    for k in range(81):
        assert moment(k)==direct_moment(k)
    # At fixed degree solve the moment problem in an orthogonal basis.
    # The evaluation vector gives the minimizing constrained polynomial.
    assert Q(moment(0),3840)==6
    orth = []
    kernel = []
    minima = []
    for k in range(18):
        v = [Q(0)]*k+[Q(1)]
        for u,nu in orth:
            c = inner(v,u)/nu
            for j,a in enumerate(u):
                v[j] -= c*a
        nv = inner(v,v)
        assert nv > 0
        orth.append((v,nv))
        kernel.append(Q(0))
        for j,a in enumerate(v):
            kernel[j] += v[0]*a/nv
        opt = [x/kernel[0] for x in kernel]
        assert opt[0] == 1
        for ell in range(1,k+1):
            assert inner(opt,[Q(0)]*ell+[Q(1)]) == 0
        cost = inner(opt,opt)
        assert cost == 1/kernel[0]
        if k:
            assert 0 < cost < minima[-1]
        minima.append(cost)
    for n in range(2,101):
        a,b,c = [moment(i) for i in (2*n-2,2*n-1,2*n)]
        assert Q(c-2*Q(b,a)*b+Q(b,a)**2*a,c) == 1-Q((2*n+3)*(2*n),(2*n+4)*(2*n+1))
    print("81 mass-shell moments, 18 exact heat minima and "
          "99 leading-coefficient residuals passed")


def p0(n):
    if n<0 or n%2:
        return Q(0)
    k = n//2
    return Q((-1)**k*comb(2*k,k),4**k)


def mul_2t(poly):
    out = [Q(0)]*(len(poly)+1)
    for j,a in enumerate(poly):
        out[j+1]+=(j+1)*a
        if j:
            out[j-1]+=j*a
    return out


def bands():
    count = 0
    for m in (5,16,67,90,191):
        profile = [Q((13*k+11)%37-18,17) for k in range(m+1)]
        u = [p0(j)*a for j,a in enumerate(profile)]
        v = mul_2t(mul_2t(u))
        profile += [Q(0)]*4
        for n,r in enumerate(v):
            expected = p0(n)*((n+1)**2*(profile[n]-profile[n+2])
                        +n**2*(profile[n]-profile[n-2]))
            assert r == expected
            # The coefficient of the first logarithmic derivative vanishes
            # to one further order. A single incorrect sign spoils this.
            left = -Q(2*(2*n+1),n+1)
            right = Q(2*(2*n*n+2*n+1),(n+1)**2)
            assert left+right == -Q(2*n,(n+1)**2)
            assert left-right <= -4
            count+=1
    print(count, "exact packet coefficients and derivative cancellations passed")


if __name__=="__main__":
    exact_heat()
    bands()
