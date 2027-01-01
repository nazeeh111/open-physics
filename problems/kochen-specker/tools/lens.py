"""Exact second evaluation via the boundary arcs of a spherical triangle.
All bracketing uses rational arithmetic and a decreasing cosine on [0,3].
No angular integral or code from shares.py is used.
"""
from fractions import Fraction as F
from math import isqrt,factorial
if not __debug__:raise SystemExit('Use assertions.')
DEN=10**23
def cos_bound(x):
    # Terms decrease from degree 2 onwards. Truncate at degrees 34 and 36.
    assert 0<=x<=F(22,7)
    y=x*x
    v=F(1);total=v
    for j in range(1,18):
        v=-v*y/((2*j)*(2*j-1));total+=v
    return total,total-v*y/(35*36)
def root(a):
    assert a>=0
    k=isqrt((a.numerator*DEN**2)//a.denominator)
    assert k*k<=a*DEN**2<(k+1)**2
    return F(k,DEN),F(k+1,DEN)
def acos_range(a,b):
    # Enclose both endpoints by direct rational tests of candidate angles.
    assert F(-9,10)<a<=b<1
    def find(z):
        left,right=0,3*DEN
        assert cos_bound(F(3))[1]<z<cos_bound(F(0))[0]
        while right-left>1:
            i=(left+right)//2
            l,h=cos_bound(F(i,DEN))
            if l>z:left=i
            elif h<z:right=i
            else:
                assert cos_bound(F(i-1,DEN))[0]>z>cos_bound(F(i+1,DEN))[1]
                return F(i-1,DEN),F(i+1,DEN)
        return F(left,DEN),F(right,DEN)
    return find(b)[0],find(a)[1]
def prove():
    pl,ph=acos_range(0,0);pl*=2;ph*=2
    sl=F(76068985340228378480204,DEN);sh=sl+F(1,DEN)
    assert 0<sl<sh<1 and 4*sl**3-sl-1<0<4*sh**3-sh-1
    tl,th=root(F(1,2))
    cl=root(1-sh*sh)[0];ch=root(1-sl*sl)[1]
    zl=sl/(2*th+ch);zh=sh/(2*tl+cl)
    al=root((1-zh*zh)/2)[0];ah=root((1-zl*zl)/2)[1]
    bl=tl*(1-sh)/ch;bh=th*(1-sl)/cl
    dl=root(F(1,2)-bh*bh)[0];dh=root(F(1,2)-bl*bl)[1]
    assert 0<bl<bh<zl<zh<dl<dh<tl and al<ah<tl
    X=acos_range(1-2*sh**2,1-2*sl**2)
    Y=acos_range(2*sl-1,2*sh-1)
    Z=acos_range(2*(al*(dl+bl)+zl*tl)-1,2*(ah*(dh+bh)+zh*th)-1)
    W=acos_range(4*bl*dl,4*bh*dh)
    lo=X[0]+2*Y[0]-ph-2*th*Z[1]+tl*W[0]
    hi=X[1]+2*Y[1]-pl-2*tl*Z[0]+th*W[1]
    assert F(22377969477135,10**15)<lo/(2*ph)<hi/(2*pl)<F(22377969477136,10**15)
    print('Spherical triangle area divided by 2π is between 0.022377969477135 and 0.022377969477136.')
    q=acos_range(2*tl-1,2*th-1)
    k0=-1-th+2*(1+2*tl)*q[0]/ph
    k1=-1-tl+2*(1+2*th)*q[1]/pl
    assert F(50714289123842,10**15)<k0<k1<F(50714289123843,10**15)
    print('One-neighbour probability is between 0.050714289123842 and 0.050714289123843.')
if __name__=='__main__':prove()
