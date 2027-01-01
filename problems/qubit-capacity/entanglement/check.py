"""Exact parameter checks, elementary finite examples and Chebyshev samples.

Run with python3 -I -B check.py. No external packages or data are required.
"""
import math
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run without Python optimization to enable checks.")

T = F(10127, 15000)


def parameters():
    """Use arcsin x >= x and pi < 22/7 to avoid rounding the exponents."""
    assert F(3, 4)*(1-T) == F(4873, 20000)
    c, r = F(2, 7), F(5, 7)
    assert c+r == 1 and 2*c/r == F(4, 5)
    a = T*r/(r*r+c*(T-c))
    assert a == 5*T/(3+2*T)
    assert F(7, 11)*(1-a)/(1+a) > F(2, 25)
    # On |w-c|=r, parameterize by rational points of the unit circle.
    for j in range(-80, 81):
        z = F(j, 10)
        u, v = (1-z*z)/(1+z*z), 2*z/(1+z*z)
        x, y = c+r*u, r*v
        d2 = (1-x)**2+y*y
        assert 1-x*x-y*y == F(2, 5)*d2
        assert (1-d2/5)**2 >= x*x+y*y and d2 <= 25
    for theta, r, g, exponent in (
        (F(9, 10), F(29, 40), 80, 90),
        (F(19, 20), F(21, 25), 64, 30),
    ):
        assert T < r < theta < 1
        assert r+F(4,g) <= theta**2
        assert (1-r)**2 <= (theta-r)**2*g
        assert r+(1-r)/g <= theta**3
        assert F(7, 11)*(r-T)/(r+T) > F(2, exponent)
    print("Exact rational bounds passed for the channel, slit disk and both packing rows.")


def cuts():
    """Enumerate the two entropy curves of Figure 1 in bits."""
    for n in range(2,17,2):
        cuts = list(product(range(2),repeat=n))
        bell = sum(sum(bits[i] != bits[i+1] for i in range(0,n,2)) for bits in cuts)
        ghz = sum(min(bits) != max(bits) for bits in cuts)
        assert F(bell,2**n) == F(n,4)
        assert F(ghz,2**n) == 1-F(2,2**n)
    print("Both mean cut entropy curves passed through 16 qubits.")


def incidence():
    """Enumerate the independent marks in the circuit construction for K=2.

    Test 0 uses both sites, test 1 uses site 0, and test 2 uses no sites.
    There is one extra site mark, one extra mark for test 1 and two for
    test 2. The test and replacement masks each have independent entries.
    They are deliberately dependent on one another.
    """
    p = F(3, 8)
    t = (1-p)**2
    select, replace = {}, {}
    for bits in product(range(2),repeat=7):
        q = p**sum(bits)*(1-p)**(7-sum(bits))
        a,b,c,d,e,f,g = bits
        S = (a|c,b|d)
        J = (a&b,c&e,f&g)
        assert not J[0] or all(S)
        assert not J[1] or S[0]
        select[J] = select.get(J,0)+q
        replace[S] = replace.get(S,0)+q
    assert len(select)==8 and len(replace)==4
    for J,q in select.items():
        assert q == (p*p)**sum(J)*(1-p*p)**(3-sum(J))
    for S,q in replace.items():
        assert q == (1-t)**sum(S)*t**(2-sum(S))
    print("Exact joint mark enumeration passed for a two-site support example.")


def polynomials():
    for J in [2,3,5,7,10,21,54,101,251]:
        for l in range(1,min(13,J//2+1)):
            def cheb(x,d):
                if x>1:
                    return math.cosh(d*math.acosh(x))
                return math.cos(d*math.acos(max(-1.,x)))
            r = math.ceil(math.sqrt(J*l))
            denom = cheb((J+l)/(J-l),r)
            assert denom >= .5*math.exp(2*l)*(1-1e-10)
            factors = []
            for j in range(1,l+1):
                rj = math.ceil(math.pi/4*math.sqrt(J/j))
                aj = J/j*(1-math.cos(math.pi/(2*rj)))
                assert 0 < aj <= 2+1e-12
                factors.append((rj,aj))
            assert r+sum(rj for rj,_ in factors) <= 5*math.sqrt(J*l)
            for h in range(J+1):
                product = math.prod(cheb(1-aj*h/J,rj) for rj,aj in factors)
                result = product*cheb((J+l-2*h)/(J-l),r)/denom
                assert abs(result-(h==0)) <= 2*math.exp(-2*l)+1e-11
    print("Chebyshev filter samples passed")


if __name__ == "__main__":
    parameters()
    cuts()
    incidence()
    polynomials()
