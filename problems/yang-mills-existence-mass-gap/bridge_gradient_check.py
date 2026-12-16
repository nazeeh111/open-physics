"""Rational controls for the simultaneous gauge derivative and bridge budget."""
from fractions import Fraction as Q
from itertools import product


def check():
    n=bad=0
    for i in range(1,25):
        t=Q(i,25)
        for x,y in product(((1,0),(0,1),(-1,0),(0,-1)),repeat=2):
            z=[(1-t)*a+t*b for a,b in zip(x,y)]
            w=z
            def pair(a):
                return -w[0]*a[1]+w[1]*a[0]
            assert (1-t)*pair(x)+t*pair(y)==0
            assert (t*pair(y))**2<=min(t,1-t)**2*sum(u*u for u in w)
            bad+=pair(x)!=pair(y)
            n+=1
    assert 2*12*Q(1,2)**3/3==1
    assert 2*12*Q(1,2)**3/3+1==2
    # A translation-orbit generator on a periodic three-dimensional
    # bipartite lattice attains norm squared twelve on alternating signs.
    for L in (2,4,6):
        g={a:(-1)**sum(a) for a in product(range(L),repeat=3)}
        ratio=sum((u-g[tuple((j+(k==i))%L for k,j in enumerate(a))])**2
                  for a,u in g.items() for i in range(3))
        assert ratio==12*sum(u*u for u in g.values())
    return n,bad,3


if __name__=='__main__':
    print("rotation identities, first-argument failures, saturated lattices",*check())


def spectra():
    # Exact real/imaginary rational pairs.
    def mul(x,y):
        return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    def plus(x,y):
        return x[0]+y[0],x[1]+y[1]
    def times(a,x):
        return a*x[0],a*x[1]
    def conj(x):
        return x[0],-x[1]
    def nz(x):
        return x[0]**2+x[1]**2
    def div(x,y):
        return times(1/nz(y),mul(x,conj(y)))
    n = bad = 0
    for u in range(-8,9):
        z=Q(25-u*u,25+u*u),Q(10*u,25+u*u)
        assert nz(z)==1
        for j in range(1,15):
            l=Q(j,15)
            a=plus((1,0),times(-l,z))
            k=mul(times(l,conj(z)),div(a,conj(a)))
            assert -k[1]==z[1]*l*(1-l*l)/nz(a)
            ratio=div(plus((l*l,0),k),plus((1,0),k))
            assert ratio==times(l,conj(z))
            bad+=ratio!=times(l,z)
            for r in (l*l,Q(1,2),l,Q(1)):
                d=plus((r,0),k)
                assert div(conj(d),d)==plus((1,0),div((0,-2*k[1]),d))
            n+=1
    r=Q(7,8)**3
    threshold=Q(1,64)*r*r/(8*(1-r)*(2-r))
    assert threshold==Q(117649,512*169*681)>Q(1,512)
    return n,bad,threshold


if __name__=='__main__':
    print('unit phases, wrong orientations, coefficient',*spectra())
