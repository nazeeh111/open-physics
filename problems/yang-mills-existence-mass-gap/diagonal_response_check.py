#!/usr/bin/env python3
"""Rational tests of the torus formulas in diagonal-response.tex."""
from fractions import Fraction as F
from itertools import product, permutations
from math import prod, isqrt

# k=m/l in these tests. The physical frequency is 2πk.
# Use B here for 4π² times the coefficient B in the manuscript.
lengths = (1, 4, 9, 16)
axes = range(4)
mixture = ((F(3,2), F(2,5)), (F(2), F(7,3)), (F(5,2), F(1,6)))
omega = prod(lengths)


def data(i):
    r = lengths[i]
    pressure = slope = extra = F()
    for alpha, weight in mixture:
        assert isqrt(r)**2 == r
        assert (2*alpha).denominator == 1
        val = weight / isqrt(r)**int(2*alpha+2)
        pressure += val
        slope += (1+alpha)*val
        extra += (alpha-1)*(1+alpha)*val
    return pressure, slope, slope*r*r, extra


pressure, A, B, D = zip(*(data(i) for i in axes))


def mode(a, k):
    s = sum(x*x for x in k)
    u = s-k[a]**2
    return A[a] if not s else (A[a]+B[a]*u)*u/s


def diag(a, i):
    return 1 - 2*(a == i)


def sign_test():
    count = 0
    for m in product(range(-2,3), repeat=4):
        k = [F(m[i],lengths[i]) for i in axes]
        s = sum(x*x for x in k)
        for a,b in product(axes,repeat=2):
            spatial = s-k[b]**2
            actual = mode(a,k)
            assert actual >= 0
            if a == b:
                residue = (A[a]+B[a]*spatial)*spatial
                contact = F()
                static = A[a] if not s else F()
            else:
                u = k[a]**2
                residue = u*(B[a]*u-A[a])
                contact = A[a]+B[a]*(s-2*u)
                static = F()
            assert residue >= 0
            pole = residue/s if spatial else F()
            assert actual == pole + contact + static
            count += 1
    print("axis changes, residues, contact and zero modes:", count)


def pressure_test():
    first = [F() for _ in axes]
    second = [[F() for _ in axes] for _ in axes]
    # Independent differentiation of each monomial of F.
    for a in axes:
        for alpha, weight in mixture:
            value = omega*weight / isqrt(lengths[a])**int(2*alpha+2)
            power = [F(-alpha) if i == a else F(1) for i in axes]
            for i in axes:
                first[i] += value*power[i]/lengths[i]
                for j in axes:
                    second[i][j] += (value*power[i]*(power[j]-(i == j)) /
                                     (lengths[i]*lengths[j]))
    for b,d in permutations(axes,2):
        t,L = lengths[b],lengths[d]
        vol = F(omega,t)
        area = vol/L
        mean_n = -first[b]/vol
        mean_k = first[d]/(area*t)
        assert mean_n == A[b]-sum(pressure)
        assert mean_k == sum(pressure)-A[d]
        X = second[b][b]/vol
        Y = first[d]/(t*t*area)-first[b]/(t*vol)
        assert X == (A[b]+D[b])/t
        assert Y == (A[b]-A[d])/t
        assert X >= Y
        assert t*Y == mean_n+mean_k
        assert -second[d][b]/(area*t)+mean_k/t == A[b]/t
        assert -second[b][d]/vol-mean_n/L == A[d]/L
    print("ordered mixed derivatives and susceptibilities:", 12)


def longitudinal():
    count = 0
    for b,d in permutations(axes,2):
        for n,m in product(range(-3,4),repeat=2):
            k = [F() for _ in axes]
            k[b],k[d] = F(n,lengths[b]),F(m,lengths[d])
            z,q = k[b]**2,k[d]**2
            other = [i for i in axes if i not in (b,d)]
            x = sum(mode(i,k) for i in axes)
            y = sum(-diag(i,b)*diag(i,d)*mode(i,k) for i in axes)
            # The separated differential identity is a contact polynomial.
            raw = z*x+q*y
            contact = q*(A[b]+B[b]*q) + z*(A[d]+B[d]*z)
            contact += (z-q)*sum(A[i]+B[i]*(z+q) for i in other)
            assert raw == contact
            if m:
                factor = q*(A[b]-A[d]+q*(B[b]+B[d]))
                assert factor >= 0
                axial = mode(b,k)+mode(d,k)
                assert axial == factor/(z+q)+A[d]+B[d]*(z-q)
            count += 1
    print("axial wave identity and common residue:", count)


def spatial_moment():
    # Discrete smear and autocorrelation, exact as measures on the line.
    weights = {F(-3,4):F(2,7), F(0):F(1,7), F(2,3):F(4,7)}
    assert sum(weights.values()) == 1
    for t in (F(-4,3), F(-1,7), F(0), F(2), F(7,3)):
        diff = [(x-y+z, a*b*c) for x,a in weights.items()
                for y,b in weights.items()
                for z,c in ((0,F(1)), (t,F(-1,2)), (-t,F(-1,2)))]
        assert sum(a for _,a in diff) == 0
        assert sum(x*x*a for x,a in diff) == -t*t
        # The second spatial derivative pairs with the constant two.
        assert sum(2*a for _,a in diff) == 0
    print("smeared second spatial moments:", 5)


if __name__ == "__main__":
    sign_test()
    pressure_test()
    longitudinal()
    spatial_moment()
