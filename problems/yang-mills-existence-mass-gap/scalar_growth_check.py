"""Finite independent checks for the scalar spectral growth argument.

All computations use exact rational arithmetic.  No external package or
simulated Yang--Mills data is needed.  The omitted Green constant in D is
restored through |S^3|/(4 pi^2) = 1/2 for the flux calculation.
"""
from fractions import Fraction as Q
from itertools import product


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def scalar_jet(x):
    s = Q(dot(x, x))
    d = 1 / s
    g = [-2*t/s**2 for t in x]
    h = [[8*x[i]*x[j]/s**3 - 2*(i == j)/s**2
          for j in range(4)] for i in range(4)]
    require(sum(h[i][i] for i in range(4)) == 0, "Laplacian of D")
    return d, g, h


def moments(a, b):
    # Radial leading finite part of the outward flux for the two
    # three-point structures in Section 4, differentiated at x=0.
    # Use signed coordinate axes, exact through spherical degree three.
    count = 0
    for g in product((-1, 0, 2), repeat=4):
        for j in range(4):
            flux = Q(0)
            for k, sign in product(range(4), (-1, 1)):
                n = [sign * (u == k) for u in range(4)]
                # z=x+rn.  Hessian contraction has order r^-4
                # and uses -r(n.g) from D(y-z). Derivatives of
                # the first factor are evaluated at -n.
                _, dx, hx = scalar_jet([-t for t in n])
                for u in range(4):
                    fp = -a * hx[u][j] * dot(n, g)
                    fp += b * (dx[u]*g[j] + dx[j]*g[u] -
                               Q(u == j, 2)*dot(dx, g))
                    flux += Q(1, 16)*n[u]*fp
            require(flux == -g[j], "spatial shell normalization")
            count += 1
    return count


def field_tensors(a, b):
    count = 0
    for x, y in product([(1, 0, 0, 0), (0, 1, -1, 1),
                         (1, 2, -3, 1), (-7, 3, 4, 9)], repeat=2):
        if x == y:
            continue
        fx, gx, hx = scalar_jet(x)
        fy, gy, hy = scalar_jet(y)
        T = [[a*(hx[i][j]*fy + hy[i][j]*fx) +
              b*(gx[i]*gy[j] + gx[j]*gy[i] - Q(i == j, 2)*dot(gx, gy))
              for j in range(4)] for i in range(4)]
        require(sum(T[i][i] for i in range(4)) == 0, "trace")
        for j in range(4):
            # Differentiate each term. Divergence of the Hessian
            # alone vanishes by the differentiated Laplacian.
            div = Q(0)
            for i in range(4):
                div += a*(hx[i][j]*gy[i] + hy[i][j]*gx[i])
                div += b*(hx[i][i]*gy[j] + gx[i]*hy[i][j] +
                          hx[i][j]*gy[i] + gx[j]*hy[i][i])
            div -= b*(dot(hx[j], gy) + dot(hy[j], gx))/2
            require(div == 0, "stress conservation")
            count += 1
    return count


def polar_tests():
    n = 0
    for u, v in [(Q(1, 16), Q(1, 8)), (Q(3, 16), Q(1, 4))]:
        def mono(x, y, u=u, v=v):
            return (x-y)/(u**(-2)-v**(-2))
        for a, b in product([-7, 1, 3], repeat=2):
            require(mono(a*u**(-2)+b, a*v**(-2)+b) == a,
                    "spherical coefficient")
            n += 1
    for L in range(3, 50):
        # z=+1 and w=-1, external positions L and 2L. Remove
        # the factor (4 pi^2)^-2 in the two propagators.
        plus = Q(L**4, (L-1)**2*(2*L+1)**2)
        minus = Q(L**4, (L+1)**2*(2*L-1)**2)
        require(Q(1, 2) <= plus+minus <= Q(1, 2)+Q(2, L**2),
                "opposite monopoles")
        n += 1
    return n


def ratios():
    n = 0
    for u in [Q(i, j) for i in range(25) for j in range(1, 8)]:
        require(u/(2+u) >= u/(1+u)/2, "slope inequality")
        for q in [Q(1), Q(2), Q(17, 9), Q(200)]:
            require((u+2*q)**5 <= 16*u**5+512*q**5, "weight loss")
            n += 1
    return n


if __name__ == "__main__":
    a, b = Q(1, 3), Q(-2, 3)
    print("PASS:", moments(a, b), "signed flux components and",
          field_tensors(a, b), "divergence components")
    print("PASS:", polar_tests(), "spherical and far-pair tests,",
          ratios(), "weight tests")
    for fn, args in [(moments, (-a, -b)), (field_tensors, (a, -b))]:
        try:
            fn(*args)
        except ArithmeticError:
            continue
        raise ArithmeticError("negative control escaped detection")
    print("PASS: reversed charge and incorrect shear sign rejected")
