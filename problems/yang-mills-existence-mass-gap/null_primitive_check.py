"""Independent finite checks for null-primitive.tex, standard library only."""

import cmath
from fractions import Fraction as F
from itertools import product
from math import comb, cos, exp, expm1, factorial, fsum, log, pi, sin, sqrt


def check(flag, name):
    if not flag:
        raise ArithmeticError(name)


def close(left, right, name, tol=2.e-11):
    check(abs(left-right) <= tol*max(1., abs(left), abs(right)), name)


def transforms():
    """Pointwise nonzero bounds at powers of two and perturbed harmonics."""
    for x in [0., .001, 0.5, 1., 2*pi, 4*pi, 57.2, 100., 1024*pi]:
        w = 1+0j
        b = 1.
        lower = 1.
        for j in range(1, 70):
            t = x * 2.**(-j)
            w *= (1-cmath.exp(-1+1j*t))/((1-exp(-1))*(1-1j*t))
            b *= (1-exp(-1-t))/((1-exp(-1))*(1+t))
            lower /= (1+t)
        check(abs(w) >= lower*(1-1.e-11) and b >= lower*(1-1.e-11),
              "Fourier and Laplace lower bounds")
        check(max(abs(w), b) <= 1+1.e-12, "probability transforms")
    print("PASS 9 compact convolution profiles, including potential Fourier zeros")


def charge_weights():
    for s, d in product([F(1, 1000), F(2, 7), F(1), F(4)],
                        [F(1, 100), F(1, 7), F(3, 5), F(1)]):
        check(min(d**(-4), s**(-2))/s <= 2/(s**2*(s+d*d)),
              "soft inverse-mass cutoff")
    count = 0
    for s, z, T in product([.001, .2, 1., 2., 15., 90.], [1., 1.2, 1.99],
                           [1., 9., 77., 1100.]):
        k = z*max(1., sqrt(s))
        E = sqrt(k*k+s)
        r = max(E-k, 1/T) if s <= 1 else sqrt(s)
        check(E-k <= r and 2*r <= E+k, "angular interval inclusion")
        check(T*r >= 1-1.e-14, "nonzero angular interval")
        # Independently integrate one oscillatory period family without quadrature.
        a = T*r
        mean = 3/8 - (sin(2*a)-sin(a))/(2*a) + (sin(4*a)-sin(2*a))/(16*a)
        # Mean of sin^4(a u/2), 1<=u<=2.
        # On [a,2a] at most 1+a/(2pi)+1/(8pi) intervals of radius
        # 1/8 about 2pi Z are met. Their total length is at most a/2
        # for a>=1. On the rest the fourth power exceeds sin(1/16)^4.
        check(mean >= .5*sin(1/16)**4, "sine fourth power average")
        count += 1
    print(f"PASS 16 exact mass weights and {count} shell/oscillation cases")


def circles():
    """Compare direct finite sums against the exact-frequency primitive series."""
    count = 0
    for n, k, x, y in product([8, 10, 12], range(4), [0., .125, .8, 2.],
                              [0., .3, 1.5, 2.3]):
        N = 4*(n//2)+1
        r = 1/n
        E, p = (x+y)/2, (y-x)/2
        terms = []
        for j in range(N):
            t = 2*pi*j/N
            q = cmath.exp(-(2+r*cos(t))*E+1j*r*sin(t)*p)
            terms.append(q*cmath.exp(-1j*k*t))
        direct = factorial(k)*(-2/r)**k*sum(terms)/N
        primitive = exp(-2*E)*fsum((r*r*y/4)**j/factorial(j)
                                   * factorial(k)*x**(k+j)/factorial(k+j)
                                   for j in range(24))
        close(direct, primitive, "Euclidean circle orientation or alias", 3.e-9)
        count += 1
    print(f"PASS {count} direct circle sums against integrated monomials")



def maxwell_laguerre():
    """The free Maxwell coefficients and all moments through degree twelve."""
    for x, y in product([F(1, 9), F(1), F(3, 2), F(9)],
                        [F(1, 11), F(1), F(2), F(15)]):
        energy, p = (x+y)/2, (y-x)/2
        density = (energy**6-p**6)/(2*8640)
        check(density == (x*y**5+F(10, 3)*x**3*y**3+x**5*y)/92160,
              "Maxwell transverse marginal")
    mass = F(2**8, 92160)*(2*factorial(5)+F(10, 3)*factorial(3)**2)
    check(mass == 1, "Maxwell heat normalization")
    size = 13
    Lag = [[F((-1)**k*comb(j+3, k+3), factorial(k))
            for k in range(j+1)] for j in range(size)]
    norm = F()
    for j, p in enumerate(Lag):
        val = sum(a*factorial(i+1) for i, a in enumerate(p))
        check(val == j+1, "Laguerre functional")
        norm += val**2/F((j+1)*(j+2)*(j+3))
        for m, q in enumerate(Lag):
            actual = sum(a*b*factorial(i+k+3) for i, a in enumerate(p)
                         for k, b in enumerate(q))
            target = (j+1)*(j+2)*(j+3) if j == m else 0
            check(actual == target, "Laguerre orthogonality")
    expected = sum(F(2, j+3)-F(1, j+2) for j in range(size))
    check(norm == expected, "harmonic coefficient identity")
    print("PASS exact Maxwell normalization, 16 marginal values and 169 Laguerre products")


def penalty():
    """Perturb linear and squared measurements using the worst absolute budgets."""
    for n, x, y in product([4, 8, 17, 32], [0., .25, 1., 3.], [0., .25, 1.5]):
        d = n**(-2)
        E, p = (x+y)/2, (y-x)/2
        K = (expm1(d*E)-sin(d*p))/d
        check(K >= x-1.e-12 and K <= x+d*E*E*exp(d*E)+1.e-11, "null shift")
        close((cmath.exp(d*E)-1+.5j*(cmath.exp(1j*d*p)-cmath.exp(-1j*d*p)))/d,
              K, "real time and spatial shifts")
    count = 0
    for n, u, t, sigma in product([4, 5, 8, 11], [F(0), F(1, 11), F(2)],
                                  [F(1, 100), F(4)], [-1, 1]):
        B = n**(2*n)
        delta = F(1, 30*n**4*B**2)
        eta = 9*n**4*delta*B**2
        D = t+F(1, B**2)
        linear = abs(u+sigma*2*n*delta)
        pert = linear**2/(D-sigma*9*n**4*delta)
        check(pert <= (u+2*n*delta)**2/(D*(1-eta)), "upper tolerance")
        check(pert >= max(F(0), u-2*n*delta)**2/(D*(1+eta)), "lower tolerance")
        count += 1
    print(f"PASS 48 finite cone multipliers and {count} exact penalty tests")


def asymptotic():
    """A directly integrable Laplace trial for the Maxwell coefficient at q=e^(-E)."""
    # Measure includes the three x powers 1, 3, 5. At q=e^(-E) the y integrals
    # are factorials and the x-linear term gives a difference of logarithms.
    def value(T):
        leading = 120*(2*log(1+T)-log(1+2*T))
        middle = 20*(1-2/(1+T)**2+1/(1+2*T)**2)
        last = 6*(1-2/(1+T)**4+1/(1+2*T)**4)
        return leading + middle + last
    for T in [1.e3, 1.e5, 1.e7]:
        close((value(2*T)-value(T))/log(2), 120, "logarithmic derivative", 2/T)
    print("PASS analytic Maxwell exponential trial with leading coefficient 120")


def radial_subtraction():
    weights = (F(3,2),-F(3,5),F(1,10))
    radii = (F(1,12),F(1,6),F(1,4))
    for j in range(3):
        check(sum(a*r**(2*j) for a,r in zip(weights,radii))==int(j==0),
              "three-radius cancellation")
    # Verify the signed subtraction and its endpoint terms exactly on
    # a compact polynomial profile with both inverse moments finite.
    # p(u) = (1-u)^3 on [0,1], zero elsewhere.
    def moment(i,x):
        a = min(x,F(1))
        return sum(F((-1)**k*comb(3,k),1+i+k)*a**(1+i+k) for k in range(4))
    a,b = moment(0,F(1)),moment(1,F(1))
    check((a,b)==(F(1,4),F(1,20)), "mass and first moment")
    cases=0
    for j,x in product(range(3,14),[F(1,16),F(2,5),F(1),F(3,2),F(5)]):
        # Exact repeated primitives, from integration on [0,x] followed
        # by removal of the polynomial extension past one.
        primitive = sum(F((-1)**k*comb(3,k)*factorial(k),factorial(j+k))*x**(j+k)
                        for k in range(4))
        if x>1:
            primitive += F(6,factorial(j+3))*(x-1)**(j+3)
        remainder = sum((-1)**k*comb(j-1,k)*x**(j-1-k)*moment(k,x)
                        for k in range(2,j))
        remainder -= x**(j-1)*(a-moment(0,x))+(j-1)*x**(j-2)*(moment(1,x)-b)
        corrected = (a*x**(j-1)-(j-1)*b*x**(j-2)+remainder)/factorial(j-1)
        check(primitive==corrected, "radial term signs")
        cases += 1
    print(f"PASS three-radius cancellation and {cases} exact repeated primitives")


def laguerre_lower():
    def direct(k,lam):
        return sum((-1)**j*comb(k+1,k-j)*(j+1)*lam**(-j-2)
                   for j in range(k+1))
    for k,lam in product(range(25),[F(3,4),F(1),F(5,4),F(3,2),F(7,3),F(70)]):
        check(direct(k,lam)==(k+1)*(1-1/lam)**k/lam**2, "Laguerre linear weight")
    # A deliberately repeated exponent. No distinct-root assumption.
    la = (F(7,5),F(7,5),F(9,8),F(13,9),F(4,3))
    a = (2,-4,5,9,-1)
    seq = [sum(c*direct(k,q)/(k+1) for c,q in zip(a,la)) for k in range(30)]
    den = [F(1)]
    for q in la:
        r = 1-1/q
        den = [u-r*v for u,v in zip(den+[0],[0]+den)]
    for k in range(len(la),len(seq)):
        check(sum(c*seq[k-j] for j,c in enumerate(den))==0, "rational numerator degree")
    print("PASS 150 weighted transforms and 25 recurrent coefficients")


if __name__ == "__main__":
    transforms()
    charge_weights()
    circles()
    maxwell_laguerre()
    penalty()
    asymptotic()
    radial_subtraction()
    laguerre_lower()
