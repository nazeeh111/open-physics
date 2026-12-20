"""Finite controls for One stress three-point function and the full vacuum threshold.

Run with python3 -ISB one_triple_check.py. The finite tests exercise
amplitudes, signs and quantifiers. They do not sample a gauge theory.
"""
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import hypot, isclose, pi, sqrt


def orientation():
    """Direct product of three translated Hermitian matrices in a finite Hilbert space."""
    energies = (0, 1, 2, 3, 2)
    momenta = (0, 1, -2, 2, -1)
    J = ((0, 1, 2j, 1-1j, -1), (1, 2, -3j, 2j, 1),
         (-2j, 3j, 0, 2-1j, -1), (1+1j, -2j, 2+1j, -1, 1j),
         (-1, 1, -1, -1j, 0))
    indices = range(len(J))
    assert all(J[i][j] == J[j][i].conjugate() for i, j in product(indices, repeat=2))

    def act(v, x):
        return [sum(exp(-1j*(momenta[i]-momenta[j])*x)*J[i][j]*v[j]
                    for j in indices) for i in indices]

    def heat(v, t):
        return [a*exp(-t*e) for a, e in zip(v, energies)]

    def at(v, t, x):
        return [a*exp(-t*e-1j*p*x) for a, e, p in zip(v, energies, momenta)]

    vac = (1, 0, 0, 0, 0)
    for n, theta, x, y in product((1, 2, 4), (0.05, 0.8),
                                 (0.0, 0.25, 0.75), (0.0, 0.1, -0.3)):
        t, d = 0.3, 0.2
        s1, s2 = 2*t+n*d+theta, 2*t+n*d
        # Increasing Euclidean times occur left to right. The operator
        # product acts on the ket from right to left.
        triple = act(heat(act(heat(act(vac, y), s2), 0), s1), x)[0]
        v = heat(act(vac, 0), t)
        left = at(v, n*d+theta, x)
        right = at(v, n*d, y)
        mid = heat(act(heat(right, t), 0), t)
        block = sum(a.conjugate()*b for a, b in zip(left, mid))
        assert abs(triple-block) < 4e-14
        assert abs(1j*triple-(-1j)**3*block) < 4e-14
    # Exact Fourier projectors select one mode on each side.
    grid = [2*pi*j/11 for j in range(11)]
    g, h = 1, -2
    s1, s2 = 0.7, 0.9
    combined = reversed_sum = 0j
    for x, y in product(grid, repeat=2):
        coeff = exp(-1j*g*x+1j*h*y)/121
        t = act(heat(act(heat(act(vac, y), s2), 0), s1), x)[0]
        combined += coeff*t
        reversed_sum += coeff*t.conjugate()
    exact = J[0][1]*J[1][2]*J[2][0]*exp(-s1-2*s2)
    assert abs(exact-combined) < 2e-14
    assert abs(exact-reversed_sum) > 0.01
    print("54 ordered triples, 121 joint Fourier samples, reversed-order control")


def recover():
    """Recover signed spectral weights by polynomial interpolation on each progression."""
    xs = [Q(1, 2), Q(1, 3), Q(1, 5), Q(1, 7)]
    vals = [Q(-2), Q(1), Q(4), Q(-3)]
    for j in range(5):
        r, q = 2**j, 2**(j+1)
        ys = [x**q for x in xs]
        moments = [sum(c*x**(r+q*n) for c, x in zip(vals, xs)) for n in range(len(xs))]
        for i, yi in enumerate(ys):
            coeff = [Q(1)]
            for y in ys:
                if yi != y:
                    coeff = [(a-y*b)/(yi-y) for a, b in zip([0]+coeff, coeff+[0])]
            got = sum(a*b for a, b in zip(coeff, moments))/xs[i]**r
            assert got == vals[i]
    for n in range(1, 1025):
        j = (n & -n).bit_length()-1
        assert n == 2**j+2**(j+1)*(n//2**(j+1))
    # Identical sum energy in off-diagonal blocks cancels at zero offset.
    for n in range(1, 40):
        d = Q(1, 2)**n
        assert d*(d*d)-(d*d)*d == 0
        assert d*d*d*(Q(1, 2)-Q(1, 4)) == Q(1, 4)*Q(1, 8)**n
    print("20 signed masses recovered, 1024 progression labels, 39 cancellation tests")


def excess():
    checked = 0
    for k, frac, i, j in product((0.125, 1.0, 4.0), (0.01, 0.75, 1.0),
                                 range(15), range(15)):
        V = k*k*frac
        u, v = V*i/15, V*j/15
        lim = 2*sqrt(k*k+V)
        r = k*(1+frac/10000)
        left, right = hypot(r, sqrt(u)), hypot(r, sqrt(v))
        cosine = 1 - k*k/(r*r) - (left-right)**2/(2*r*r)
        assert abs(cosine) < 0.5 and left+right < lim
        # Construct q along the first axis and p within the other cap.
        diff2 = (r-r*cosine)**2 + r*r*(1-cosine**2) - (left-right)**2
        assert isclose(diff2, 2*k*k, abs_tol=1e-12)
        mu = 2**-15
        m = (sqrt(V)/32)*sqrt(V/(4*k*k)*mu)
        assert isclose(mu*m/640, mu**1.5*V/(40960*k))
        checked += 1
    print(checked, "perpendicular window representatives and constants")


def phase():
    # With full support every continuous nonnegative test positive at the
    # endpoint has positive average even if that phase has no atom.
    for j in range(1, 18):
        a = Q(1, 2**j)
        # Integrate the piecewise linear cutoff (a-x)_+ exactly
        # with a partition containing its only knot. The atomless
        # support includes the endpoint at 0.
        nodes = [i*a/8 for i in range(9)] + [Q(1)]
        def integral(f):
            return sum((f(x)+f(y))*(y-x)/2 for x, y in zip(nodes, nodes[1:]))
        positive = integral(lambda x: max(a-x, 0))
        assert positive == a*a/2 > 0
        # Subtract its constant average to see cancellation even though
        # the signed test is still positive at the endpoint itself.
        assert a-positive > 0
        assert integral(lambda x: max(a-x, 0)-positive) == 0
        # Integral of exp(-n x) over [0,1], bracketed by constants times 1/n.
        n = 2**j
        avg = (1-exp(-n).real)/n
        assert 0.6/n < avg <= 1/n
    print("17 full-support endpoint scales")


if __name__ == "__main__":
    orientation()
    recover()
    excess()
    phase()
