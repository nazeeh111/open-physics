"""Independent arithmetic controls for the tilted continuation and null-current bounds."""
from fractions import Fraction as F
from itertools import product


def tilted():
    # After the boost, alpha^2 - beta^2 = D^2. Use rational rapidities.
    tested = 0
    for exp_eta, mass, w in product((F(3, 2), F(4), F(9)), (0, 1, 2), (F(1, 7), F(2), F(9))):
        c, s = (exp_eta+1/exp_eta)/2, (exp_eta-1/exp_eta)/2
        energy = (w + mass**2/w)/2
        parallel = (w - mass**2/w)/2
        assert energy**2 - parallel**2 == mass**2
        D = F(17)
        alpha, beta = D*c, D*s
        assert alpha**2 - beta**2 == D**2
        e2, p2 = c*energy - s*parallel, c*parallel - s*energy
        assert alpha*energy - beta*parallel == D*e2
        assert e2**2-p2**2 == mass**2 and e2 > 0
        assert (c+s)**2 <= 4*(alpha/D)**2
        tested += 1
    # D^2 >= c s|u| for s>=10h, -s<=u<=-h, r>=s.
    # A third power of the boost cost loses the radial decay.
    for h, ratio, frac in product((20, 37, 101), (10, 100, 1000), range(101)):
        s = F(h*ratio)
        u = -h - F(frac,100)*(s-h)
        t = s+u
        d2 = (s-1)**2 - t*t
        assert d2 >= F(9,10)*s*abs(u)
        assert d2 >= F(441,100)*h*h
        # Squared magnitudes of the two power-law controls.
        best = s**4*h**6/d2**5
        split = (F(h)/s)*(F(h)/abs(u))**5
        assert best < 2*split
        tested += 1
    bad = []
    for s in (10**4, 10**8):
        h = 100
        d2 = (s-1)**2 - (s-h)**2
        # This would be the squared bound for a rank-three cost.
        bad.append(F(s**6*h**6,d2**6))
    assert bad[1] > bad[0]/2
    print(f"Boost and deep-cone power checks passed in {tested} cases")


def barrier():
    # For t=Y^2 and x=X^2, D=(x+d^2-t)^2+4xt.
    # Re sqrt(X+iY)^2+d^2 squared is 1/2(x+d^2-t+sqrt(D)).
    # d/dt is nonpositive iff t+x-d^2 <= sqrt(D).
    for X, Y, d in product(range(15), range(50), (1,2,5,100)):
        x, t = X**2, Y**2
        disc = (x+d*d-t)**2 + 4*x*t
        assert disc-(t+x-d*d)**2 == 4*x*d*d
        # algebraic check of the inverse-square-root boundary estimate
        if X <= 2 and Y>=d:
            target = 8*(1+d) - (x+d*d-t)
            assert target > 0 and target**2 >= disc
        if Y > 0:
            assert (x + d*d + t)**2 >= disc
    print("3000 algebraic checks of the slit-domain barrier passed")


def potential():
    # Generate a family of exactly conserved polynomial planar currents
    # P=d_s Psi, B=-d_u Psi for Psi=s^a u^b. No transverse current.
    tested = 0
    for a,b,u0 in product(range(1,8),range(1,7),[-4,0,4]):
        end = lambda s: F(s**a *(u0**b - (-s)**b))
        at_zero = lambda s: F((-1)**b*s**(a+b))
        primitive = lambda s: F(s**a * u0**b)
        old = primitive(29)-primitive(10)
        new = at_zero(29)-at_zero(10)+end(29)-end(10)
        assert old == new
        # Dropping the moving-endpoint term would leave only the
        # fraction a/(a+b) of the zero-time flux.
        assert old != F(a,a+b)*(at_zero(29)-at_zero(10))+end(29)-end(10)
        tested += 1
    print(f"Wedge identity passed with {tested} conserved polynomial currents")


if __name__ == "__main__":
    tilted()
    barrier()
    potential()
