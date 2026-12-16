"""Independent exact comparisons and a numerical transform check. Standard Python 3."""
from fractions import Fraction as Q
from itertools import product
from math import comb, exp, log, pi, sqrt, cosh


def comparison():
    count = 0
    for a, c in product((Q(1, 16), Q(1, 8), Q(21, 100)),
                        (Q(0), Q(1, 3), Q(3))):
        upper = 4*a*c/(1-4*a)
        for m, j, k in product(range(8), repeat=3):
            x = upper*m/7
            y = 3*a*(c+x)*j/7
            z = x*k/7
            assert 0 <= x <= 4*a*(c+x)
            assert 0 <= y <= 3*a*(c+x)
            assert 0 <= z <= x
            assert abs(y-z) <= upper
            count += 1
    print('exact pressure comparison cases', count)


def coupling():
    # A signed derivative on [0,1]. Its cumulative pressure is nonnegative.
    def F(b):
        return 4*b-3*b*b

    def interval(x, y):
        return (4-3*(x+y))*(y-x)

    assert interval(Q(3, 4), Q(1)) < 0
    for ratio in (2, 3, 7):
        hs = [Q(1, ratio**i) for i in range(10)]
        bs = [Q((7*i) % 11 + 1, 12) for i in range(10)]
        for L in (8, 16, 32):
            n = L // hs[-1]
            nodes = sorted({Q(L), Q(L*L)} | {n*h for h in hs if L < n*h < L*L})
            terms = []
            for x, y in zip(nodes, nodes[1:]):
                h = max(h for h in hs if n*h <= x)
                weight = (y**3-x**3)/(3*(n*h)**3)
                if ratio == 2:
                    assert weight == Q(7, 3)
                terms.append((weight, bs[hs.index(h)]))
            # Integrate the resulting weight by cutting at all b endpoints.
            cells = sorted({Q(0), Q(1)} | {b for _, b in terms})
            signed = sum(interval(x,y)*sum(w for w,b in terms if y<=b)
                         for x,y in zip(cells,cells[1:]))
            direct = sum(w*F(b) for w,b in terms)
            assert direct == signed and direct >= 0
    print('exact one-period weights, nonmonotone couplings, 9 cases')


def moments():
    for k in range(5):
        # Coefficients of u^i, not values at sample masses.
        for i in range(k+1):
            pos = sum(comb(5,j)*comb(k,i)*j**(k-i) for j in (1,3,5))
            zero = sum(comb(5,j)*comb(k,i)*j**(k-i) for j in (0,2,4))
            assert pos == zero
    for u in (Q(1,3),Q(1,5),Q(1,100)):
        masses = [[j+u for j in range(parity,6,2) for _ in range(comb(5,j))]
                  for parity in (0,1)]
        assert all(len(ms)==16 for ms in masses)
        assert min(masses[0])==u and min(masses[1])==1+u
    # Strong coupling contraction and tail powers from Proposition 2.6.
    assert 72*Q(1,256)/(1-24*Q(1,256)) < Q(1,2)
    assert 4-7*Q(3,5)==Q(-1,5)
    assert 4-Q(4,5)-Q(3,10)*Q(32,3)==0
    assert (5-9*Q(3,5))/2==Q(-1,5)
    print('exact polynomial coefficients through degree 4 and outer exponents')


def simpson(fun, upper, n=4096):
    h=upper/n
    return h*(fun(0)+fun(upper)+sum((2 if j%2==0 else 4)*fun(j*h)
                                     for j in range(1,n)))/3


def radial():
    # Independent test function f(r)=r exp(-q r^2), so t f(r)/r is Gaussian.
    # Compute the 3D coefficient via direct radial sine integral,
    # then integrate against the cosh/cosine temporal kernel.
    from math import sin, cos
    errors=[]
    for q, p, lam in ((1,2,0.2),(2,1,2),(0.6,1,0.25),(1.5,3,4)):
        h0=4*pi/p*simpson(lambda x: x*sin(p*x)*exp(-q*x*x),15)
        def integrand(t):
            v=p*p-4*lam
            return (cosh(t*sqrt(v)) if v>=0 else cos(t*sqrt(-v)))*exp(-q*t*t)
        left=2*h0*simpson(integrand,15)
        right=pi**2/q**2*exp(-lam/q)
        errors.append(abs(left-right)/right)
        for a in (0.25,1,3):
            average=simpson(lambda x: x*exp(-x)*pi**2/q**2*exp(-a*x/q),50,16384)
            radial=2*pi**2*simpson(lambda r: r**3*exp(-(a+q)*r*r),15)
            errors.append(abs(average-radial)/radial)
    assert max(errors) < 1e-8
    print('numerical Gaussian radial identity, max relative residual %.3g'%max(errors))


if __name__ == '__main__':
    comparison()
    coupling()
    moments()
    radial()
