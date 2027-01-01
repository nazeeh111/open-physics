"""Exact checks of the twirl, two-site contraction, and constants. No packages."""
from fractions import Fraction as Q
from itertools import permutations, product

def rotations():
    for p in permutations(range(3)):
        parity = (-1)**sum(x > y for i,x in enumerate(p) for y in p[i+1:])
        for signs in product((-1,1), repeat=3):
            if parity*signs[0]*signs[1]*signs[2] == 1:
                yield (0,*(i+1 for i in p)), (1,*signs)

def local_twirl():
    # Input tensor coordinates and the output at +Z. Independent Pauli
    # expansion indices are (input, first output, second output).
    basis = []
    for i,j,k in product(range(4), repeat=3):
        z = [[0]*4 for _ in range(4)]
        for p,sg in rotations():
            if p[i] in (0,3):
                z[p[j]][p[k]] += sg[i]*sg[j]*sg[k]
        coeff = z[0][0],z[3][0],z[0][3],z[3][3],z[1][2]
        a,b,c,d,e = coeff
        assert z == [[a,0,0,c],[0,d,e,0],[0,-e,d,0],[b,0,0,d]]
        if sum(x!=0 for x in coeff):
            assert sum(x!=0 for x in coeff) == 1
            ix = next(i for i in range(5) if coeff[i])
            if ix not in [k for k,_ in basis]:
                basis.append((ix, [[Q(x,coeff[ix]) for x in row] for row in z]))
    assert len(basis)==5
    plus = (1,1,1,-1)
    minus = (1,-1,-1,-1)
    expected = (1,-1,-1,-1,-2)
    for a,A in basis:
        for b,B in basis:
            value = sum(plus[i]*minus[j]*A[i][j]*B[i][j]
                        for i in range(4) for j in range(4))
            assert value == expected[a]*(a==b)
    print('Twirl of 64 Pauli tensors, 24 rotations and 25 Bell contractions passed.')

def g(a,b):
    return a*a+b*b+max(a+b-1,0)**2-1

def arcs():
    # Verify the two strict length transitions and their preceding controls.
    for t,first in [(Q(10127,15000),85),(Q(169,250),77)]:
        upper=(2+2*t*t)/g(t,t)
        assert first-1 < upper < first
        for n in (first-1,first):
            lhs=1-2*t*t-(n*(2*t-1)**2-1)/(n-1)+2*Q(1,n-1)
            assert (lhs<0)==(n==first)
        print(f't={t}   upper length {upper}   first length excluded here {first}')
    # Asymmetric boundary from amplitude ratio r=y/x, including the symmetric case.
    for i in range(65):
        r=Q(i,16)
        x2=1/(1+r+r*r)
        a,b=1-r*r*x2,1-x2
        assert g(a,b)==0 and a*a+b*b<=1
        if 0<r:
            assert g(a+Q(1,10**6),b)>0
            assert g(a-Q(1,10**6),b)<0
    # Compare the three forms of the region and the sampled-event constants.
    for i,j in product(range(33),repeat=2):
        a,b=Q(i,32),Q(j,32)
        assert (g(a,b)<=0)==(a*a+a*b+b*b<=a+b)
        assert (g(a,b)<=0)==(max(a+b-1,0)**2<=(1-a)*(1-b))
        if g(a,b)>0:
            tau=min(a,b)/2
            while g(a-tau,b-tau)<=0:
                tau/=2
            eta=2*tau/5
            assert tau/5+2*eta==tau
            assert (tau/5)**2/2==eta**2/8==tau**2/50
            assert 8/eta==20/tau
    print('Asymmetric cloner, region, and sample bounds passed.')

def constants():
    # Strict rational enclosures prove the bound on the chord for the Bell gap.
    h_upper=Q(70711,100000)
    low5=Q(223606,100000)
    fourth5=Q(149534,100000)
    assert h_upper**2>Q(1,2)
    assert low5**2<5 and fourth5**4<5
    dstar_low=(1-h_upper)/2
    assert 1/(2+low5+2*fourth5)<dstar_low-Q(1,128)
    # Check both printed distance constants with a rational bracket.
    h_lower=Q(70710678,10**8)
    h_upper=Q(70710679,10**8)
    assert h_lower**2<Q(1,2)<h_upper**2
    ds_lo,ds_hi=(1-h_upper)/2,(1-h_lower)/2
    assert Q(1464466,10**7)<ds_lo<ds_hi<Q(1464467,10**7)
    a,b=Q(77459666,10**8),Q(77459667,10**8)
    assert a*a<Q(3,5)<b*b
    assert Q(1099333,10**7)**2*(1+b)<ds_lo**2
    assert Q(1099334,10**7)**2*(1+a)>ds_hi**2
    # The moment factorization with p=x^2 and x^2+y^2=1.
    # Use rational points on the circle. After reduction the polynomials
    # have bounded degree, so the grid also tests nonsymmetric axes.
    for i in range(33):
        r=Q(i,80)
        x,y=(1-r*r)/(1+r*r),2*r/(1+r*r)
        assert x*x+y*y==1 and x>=y
        u=2*x*y
        z=x+y
        f=x*x*(1-x)**2+y*y*(1-y)**2
        assert f==(z-1)**2*(2-u)/2
        if u:
            derivative=(z-1)*(2-u)/(2*z)-(z-1)**2/2
            assert u*derivative/f==1+1/z-u/(2-u)
        # A unital channel near the boundary of the common-rule region.
        shift=(1-x)/2
        x0,y0=x+shift,y+shift
        assert x0<=1 and y0<=x0
        assert (x0+y0-2*shift)**2==2-(x0-y0)**2
        assert x0+y0-1>=2*shift
    print('Distance constants and covariance identities passed.')

if __name__ == '__main__':
    local_twirl()
    arcs()
    constants()
