#!/usr/bin/env python3
"""Exact finite controls for charge-transfer.tex, CPython standard library.

The checks concern algebra, spectral filters and sampling. They do not
establish any dynamical power bound or continuum construction.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def polarizations():
    """Use rational orthogonal frames and a rational rapidity chart."""
    count = 0
    for a,b,c,i in product(range(3),range(1,4),range(-2,3),range(2,9)):
        r=(Q(a),Q(b),Q(c))
        # Columns of the Householder reflection form an orthonormal frame.
        n,u,v=([Q(j==k)-2*r[j]*r[k]/dot(r,r) for j in range(3)]
               for k in range(3))
        assert all(dot(w,w)==1 for w in (n,u,v))
        assert dot(n,u)==dot(n,v)==dot(u,v)==0
        E=(i+Q(1,i))/2
        p=(i-Q(1,i))/2
        assert E**2-p**2==1
        # Rest basis vectors boosted in direction n, scalar mass one.
        temporal=[p*z for z in n]
        spatial=[[Q(j==k)+(E-1)*n[j]*n[k] for k in range(3)]
                 for j in range(3)]
        # Use sqrt(2) times the unit polarization to keep all data rational.
        shear=[[u[j]*u[k]-v[j]*v[k] for k in range(3)]
               for j in range(3)]
        image=[[sum(shear[j][k]*spatial[j][x]*spatial[k][y]
                    for j,k in product(range(3),repeat=2))
                for y in range(3)] for x in range(3)]
        assert image==shear
        assert sum(image[j][j] for j in range(3))==0
        assert sum(dot(row,row) for row in image)==2
        assert all(dot(row,n)==0 for row in image)
        # Momentum-density coefficient on symmetric rest matrices.
        w=spatial[1]
        weight=sum(((x*y+z*t)/2)**2 for x,t in zip(temporal,w)
                   for z,y in zip(temporal,w))
        assert weight <= p**2*E**2
        count+=1
    return count


def sampling():
    """Finite-field roots of unity give exact shifted-grid Fourier tests."""
    prime=1009
    count=0
    for k,side in ((3,16),(4,12),(7,16)):
        period=k*side
        root=next(x for x in range(2,prime) if pow(x,period,prime)==1
                  and all(pow(x,j,prime)!=1 for j in range(1,period)))
        for shift in range(k):
            points=range(shift,period,k)
            def sample(freq):
                return (sum(pow(root,(freq*m)%period,prime) for m in points)
                        *pow(side,-1,prime))%prime
            for m in range(-side+1,side):
                assert sample(m)==int(m==0)
                count+=1
            # A real alias beyond the admitted band keeps the shift phase.
            assert sample(side)==pow(root,(side*shift)%period,prime)
            for length in range(1,k):
                assert (length+k*shift)%k != 0
    return count


def coefficients(n,cut):
    # Monomials in u^q after expanding the binomial tail.
    return [sum((-1)**(j-i)*comb(n,i)*comb(n-i,j-i)
                for i in range(cut,j+1)) for j in range(n+1)]


def filters():
    count=0
    for b,xi,q in ((Q(9,10),Q(3,5),6), (Q(4,5),Q(1,4),3),
                    (Q(99,100),Q(4,5),12)):
        assert b**q > 10*xi**q
        for n in range(1,40):
            cut=-(-n*b**q//2)
            co=coefficients(n,cut)
            value=sum(p*b**(q*j) for j,p in enumerate(co))
            cost=sum(abs(p)*xi**(q*j) for j,p in enumerate(co))
            assert all(p==0 for p in co[:cut])
            assert sum(co)==1 and sum(map(abs,co))<=3**n
            assert 0<=1-value<=2**(cut-1)*(1-b**q/2)**n
            assert cost<=Q(1,2**cut)*(1+3*xi**q)**n<1
            count+=1
    # Without precomposition by the power q, a weighted norm can explode.
    assert sum(abs(x)*Q(4,5)**j
               for j,x in enumerate(coefficients(32,16)))>1000
    # Shifted Chebyshev recurrence.
    a,b=[1],[-1,2]
    for j in range(2,52):
        row=[0]*(len(b)+1)
        for k,x in enumerate(b):
            row[k]-=2*x
            row[k+1]+=4*x
        for k,x in enumerate(a):
            row[k]-=x
        assert sum(map(abs,row))<=7**j and sum(row)==1
        a,b=b,row
        count+=1
    return count


def scaling():
    count=0
    # Two transfer energies 1/4, 3/8 at |p|=1. With kappa=1 the
    # respective exponents are 1/2, 3/4, so both precede the error.
    for j in range(1,32):
        L=2**(4*j)
        t0=Q(1,2**(2*j))
        t1=Q(1,2**(3*j))
        assert t0**2*L==1 and t1**4*L**3==1
        val=3*t0+7*t1
        assert val > t0 and Q(1,L)<t1
        # A gapless atomic test with no atom at zero has weights 2^(-j²)
        # at energy differences 1/(4j). On L=2^(4j^4), its j-th term
        # alone exceeds L^(-1/j), although the weight is very small.
        assert j*j+2*j**3 < 4*j**3
        count+=1
    # Exact Laplace coefficients after u=E-|p| and ds/(2E)=du.
    for p,t in product(range(1,10),range(1,16)):
        def moment(k):
            return Q(factorial(k),(2*t)**(k+1))
        exact=4*p*p*moment(2)+4*p*moment(3)+moment(4)
        assert exact==Q(p*p,t**3)+Q(3*p,2*t**4)+Q(3,4*t**5)
        count+=1
    return count


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for name,test in (("projectors and shell factors",polarizations),
                      ("shifted grids",sampling),
                      ("polynomial filters",filters),
                      ("threshold and Laplace powers",scaling)):
        print(f"{name}: {test()} exact controls",flush=True)

