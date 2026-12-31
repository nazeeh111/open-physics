"""Exact regressions for the two-label-law comparisons and hidden tails.

Only standard Python. The SU(2) quadrature below integrates every monomial
used in a one-link letter weight exactly, by its first and second moments.
Additional full Wilson moments have rigorous positive-series enclosures.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from decimal import Decimal, localcontext
import json


def mm(a, b):
    cols = list(zip(*b))
    return [[sum((x*y for x,y in zip(r,c)), Q(0)) for c in cols] for r in a]


def identity(n):
    return [[Q(i==j) for j in range(n)] for i in range(n)]


def sub(a, b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]


def scale(a, t):
    return [[x*t for x in row] for row in a]


def su2_channels():
    # Unit quaternions and a separate octahedral letter per incidence.
    # Codes are the 8 vertices of the cross-polytope in four dimensions.
    d = 4
    vectors = [tuple(Q(s*(j==r)) for j in range(d))
               for r in range(d) for s in (-1,1)]
    dot = lambda x,y: sum(a*b for a,b in zip(x,y))
    gram = [[dot(v,w) for w in vectors] for v in vectors]
    assert all(sum(v[i] for v in vectors)==0 for i in range(d))
    assert all(sum(v[i]*v[j] for v in vectors)/8==Q(i==j,4)
               for i in range(d) for j in range(d))
    # The constant and linear projections are orthogonal. Rank is four by trace.
    linear, const = scale(gram,Q(1,2)), [[Q(1,8)]*8 for _ in range(8)]
    assert mm(linear,linear)==linear and mm(const,const)==const
    assert mm(const,linear)==scale(linear,0)
    assert sum(linear[i][i] for i in range(8))==4
    def channel(t):
        return [[(1+t*x)/8 for x in row] for row in gram]
    beta=Q(1,32)
    emission=channel(1)
    middle=mm(emission,emission)
    assert middle==channel(Q(1,4))
    end=channel(16*beta)
    assert min(map(min,end))>0
    latent=mm(mm(end,middle),end)
    assert sub(latent,const)==scale(linear,beta**2)
    observed=mm(mm(emission,latent),emission)
    assert sub(observed,const)==scale(linear,beta**2/16)
    # Check all 4,096 joint cells by factorization, including the
    # Bayes draw of the two distinct indices at the shared link.
    mass=Q(0)
    marg=[[Q(0)]*8 for _ in vectors]
    for a,b,c,d1 in product(range(8),repeat=4):
        w=Q(1,8)*end[a][b]*middle[b][c]*end[c][d1]
        assert w>0
        mass += w
        marg[a][d1]+=w
    assert mass==1 and scale(marg,8)==latent
    # Given middle X=y, a label B on the far side of the cut with
    # interaction 1+16 beta <a,B> changes the near conditional mean
    # from beta*y/4 to beta*B. The second incidence alone does not.
    for b in range(8):
        xw=[sum(emission[x][a]*end[a][b] for a in range(8)) for x in range(8)]
        assert sum(xw)==1
        m=tuple(sum(xw[x]*vectors[x][i] for x in range(8)) for i in range(4))
        assert m==tuple(beta*u for u in vectors[b])
    for y in range(8):
        g=lambda b: tuple(beta*(v-w/4) for v,w in zip(vectors[b],vectors[y]))
        assert sum(emission[y][b]*dot(g(b),g(b)) for b in range(8))==15*beta**2/16
    # For s in [-beta,beta], 1-beta <= (1+s)e^(-s) <= 1.
    lower=(1-beta)**2*(1-beta**2)
    assert lower>Q(93,100)
    return dict(beta=str(beta),latent_states=8**4,latent_gap=str(1-beta**2),
                linearized_gap=str(1-beta**2/16),genuine_gap_lower=str(lower),
                lost_if_no_halo=str(15*beta**2/16))


def bessel_interval(m,beta,bits=90):
    """Enclose I_m(beta) with a geometric bound after its largest term."""
    t=Q(beta,2)**m/factorial(m)
    s=t
    j=0
    while True:
        rho=Q(beta*beta,4*(j+1)*(j+m+1))
        if rho<1:
            err=t*rho/(1-rho)
            if err*2**bits<s:
                return s,s+err
        t*=rho
        s+=t
        j+=1
        assert j<2000


def wilson_strip():
    out={}
    for beta in [Q(1,32),Q(1),Q(4),Q(64),Q(256),Q(1024)]:
        a,b=bessel_interval(1,beta)
        c,d=bessel_interval(2,beta)
        lo,hi=1-(d/a)**2,1-(c/b)**2
        assert 0<lo<hi<1 and hi-lo<Q(1,2**85)
        if beta==Q(1,32):
            assert lo>(1-beta)**2*(1-beta**2)
        # The following decimal endpoints are outward-rounded.
        scale10=10**20
        out[str(beta)]=[str(Decimal(lo*scale10//1)/scale10),
                        str(Decimal(-((-hi*scale10)//1))/scale10)]
    return out


def bernstein():
    # A single shared link has independent conditional incidence draws.
    # The five test nodes include nonintegral interior values.
    t=Q(1,16)
    for n in [1,2,3,5,9]:
        def coeff(i,j):
            def power(i,k):
                return sum(Q((-1)**(k-a)*comb(i,a)*comb(n-i,k-a),comb(n,k))
                           for a in range(k+1))
            return sum(t**k*power(i,k)*power(j,k)/factorial(k) for k in range(n+1))
        mat=[[coeff(i,j) for j in range(n+1)] for i in range(n+1)]
        assert min(map(min,mat))>=1-t/(1-t) and max(map(max,mat))<=1/(1-t)
        vals=[Q(-1),Q(-3,7),Q(0),Q(2,3),Q(1)]
        basis=[[comb(n,i)*((x+1)/2)**i*((1-x)/2)**(n-i) for i in range(n+1)]
               for x in vals]
        prod=mm(mm(basis,mat),list(zip(*basis)))
        for i,j in product(range(len(vals)),repeat=2):
            s=t*vals[i]*vals[j]
            assert prod[i][j]==sum(s**k/factorial(k) for k in range(n+1))
    return '5 degrees, 25 pairs each'


def budget():
    # Rational bounds 3.14159 < pi < 3.14160.
    n=1024
    beta=1
    b=16
    M=(n+9)**4
    Ms=M-(n+1)**4
    lam=Q(400,n*n)
    lo,hi=Q(314159,100000),Q(314160,100000)
    t=hi/(2*n)
    kmin=((1-t**2/2)/t)**8/(Q(n**4,16)*M)
    kmax=(8/lo**2)**4
    assert Q(413,1000)<kmin<kmax
    assert 4*lam*kmax<Q(9,10000)
    assert (1-t**2/2)**4/(t**4*M)>Q(15,100)
    dmax=27*hi**2/(2*n*n)
    gamma=lam*kmin*(1-4*Ms*Q(1,2**(beta*b**3)))-dmax
    assert gamma>Q(3,100000)
    # Derivative integral for R at 1/50.
    x=Q(1,50)
    assert lo*(1-x)*(lo*x**2/2-hi**3*x**4/24)-3*hi**2/(2*n*n)>Q(9,10000)
    ds=Q(3,76)
    widths={}
    for p in (8,10,12,16,20,24,32,40):
        b=2**p
        s=18*4*(2*b)**4  # even a volume bound on all incidences suffices
        l=0
        while Q(s*4,3)*Q(1,4**l)*(1+M/(ds-lam))>Q(1,2):
            l+=1
        assert l<b//4
        widths[str(p)]=l
    return dict(gamma_greater_than='0.00003',width_by_log2_stride=widths)


def hidden():
    # Uniform [0,1] spectral component, regular discrete time moments.
    x=[Q(1,8),Q(1,4),Q(3,8)]
    w=[Q(1,3)-Q(11,100), Q(1,3)+Q(25,100), Q(1,3)-Q(17,100)]
    assert min(w)>0 and sum(w)+Q(3,100)==1
    def m(j,imp):
        if imp:
            return sum(a*b**j for a,b in zip(w,x))+Q(3,100*(1+j))
        return sum(b**j/3 for b in x)
    def test(j,imp):
        return Q(1,2)*m(j,imp)+m(j+2,imp)-Q(3,2)*m(j+1,imp)
    assert all(m(k,True)==m(k,False) for k in range(3))
    assert test(0,False)==test(0,True)>0
    assert test(6,True)<0<test(6,False)
    return {f'{k}_{imp}':str(test(k,imp)) for k in [0,6] for imp in (False,True)}


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    print(json.dumps(dict(su2=su2_channels(),bernstein=bernstein(),
                          wilson_strip=wilson_strip(),patch=budget(),
                          hidden=hidden()),indent=2,sort_keys=True))
