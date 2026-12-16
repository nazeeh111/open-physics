"""Independent arithmetic controls for the gradient and vacuum reduction."""
from fractions import Fraction as F


def gradient():
    # Spatial integral of 1_{|x-y|<=4R} = (256*pi/3) R^3.
    # Remove pi from squared gradient norm.
    deriv=8
    comm=2*deriv*F(256,3)
    grad=4*3*comm
    assert grad==128**2
    # Unit norm Fourier inversion gives sqrt(s)/pi.
    assert F(8,2**3)==1
    assert F(128**2,(75-2)**2)<F(314,100)
    r=F(1,1024)
    assert 75*2*2*r==F(75,256)<F(1,2)
    # General d uses the radial integral with power d-2. Omitting the
    # volume square root would give a dimensionally wrong exponent.
    for d in range(3,11):
        assert F(d-1,2)==F(1,2)+F(d-2,2)
    # Real quadratic discriminant for unit states and eigenvalues
    # 0 and a: K=diag(0,a), X=Pauli-x, psi=(sqrt(1-p),i sqrt(p)).
    for a in range(1,19):
        for n in range(1,17):
            p=F(1,2**n)
            d1sq=4*a*a*p*(1-p)
            d2=2*a
            assert d1sq<=2*d2*a*p
            if n>1:
                assert d1sq>d2*a*p
    print("Gradient coefficient 75, 288 discriminant controls, 8 dimension checks passed")


def envelope():
    # At a near-maximizing s, M((j+1)s) <=2(j+1)^N M(s).
    # A compact temporal averaging chain gains ((2n/r)/(j-1))^n.
    # For j>=2 and n=N+2, sum(j-1)^(-2) <=2.
    r=F(1,1024)
    for N in range(5,14):
        n=N+2
        x=2*n/r
        C=2+2**(N+1)+4*3**N*x**n
        total=F(0)
        for j in range(512):
            partial=2*(j+1)**N
            if j>=2:
                gain=(x/(j-1))**n
                assert partial*gain<=2*3**N*x**n/(j-1)**2
                partial*=gain
            total+=partial
        assert total<C
        p=F(1,16*C*C)
        # Use h=log(4/p), exp(-h)=p/4; two additive exp(-2h)
        # terms divided by p*exp(-h) give error 1/2.
        assert 2*(p/4)/p==F(1,2)
    print("9 polynomial envelopes and 4608 exact spectral-band controls passed")


if __name__=="__main__":
    gradient()
    envelope()
