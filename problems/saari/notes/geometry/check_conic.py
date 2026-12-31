"""Independent algebra checks for star-line.md.

Run locally with python3 -B check_conic.py. This checks selected algebraic identities.
"""

from itertools import permutations

import sympy as s


def check(*expressions):
    for expression in expressions:
        value = s.cancel(expression)
        if value != 0:
            raise ArithmeticError(value)


def force():
    # Relative coordinates use W_i as columns, so the acceleration is -W F.
    c, u, v, w, d, sigma, gamma = s.symbols("c u v w d sigma gamma")
    f = s.symbols("f:3")
    masses = s.Matrix([u, v, w])
    total = u + v + w
    ones = s.ones(3, 1)
    F = s.diag(*f) * (c * s.eye(3) + ones * masses.T)
    check(F.det() - c**2 * (c + total) * s.prod(f))
    for i, j, k in permutations(range(3)):
        minor = (F[i, i] - d) * F[j, k] - F[i, k] * F[j, i]
        check(minor - F[j, k] * (c * f[i] - d))
    common = F.subs({fi: d for fi in f})
    centered = s.eye(3) - ones * masses.T / total
    check(*(common * ones - d * (c + total) * ones))
    check(*(common * centered - c * d * centered))
    lam = (2 + gamma) * sigma

    def acceleration(z):
        return (z - sigma) * (z - (1 + gamma) * sigma)

    check(acceleration(lam) - acceleration(0),
          acceleration(0) - (1 + gamma) * sigma**2,
          acceleration(-lam) - (3 + gamma) * (3 + 2 * gamma) * sigma**2)
    print("PASS stationary force minors, centered subspaces and spectrum")


def conic_tests():
    cases = [
        ((1, 2, 3), (2, 3, 4, 5)),
        ((1, 2, 3), (1, 0, 2, 3)),    # a zero w
        ((1, 1, 1), (2, -2, 3, 4)),
        ((s.Rational(1, 10**9), 1, 10**9), (2, 3, 4, 5)),
        ((1, 1, 1), (1, 2, 1 + s.I, 1 - s.I)),    # Sigma zero
    ]
    count = 0
    for masses, rates in cases:
        w = tuple(map(s.sympify, rates))
        M = s.cancel(sum(m * a**2 for m, a in zip(masses, w[1:])) / w[0]**2)
        if M <= sum(masses):
            raise ArithmeticError("nonpositive center mass")
        mu = (-M, *masses)
        H, dH, scale = s.Integer(11), s.Integer(13), s.Integer(-3)
        ell = H / scale
        zeta = [7 + scale * a for a in w]
        labels = range(4)
        P = [s.prod(a - b for b in zeta if b != a) for a in zeta]
        dz = [s.cancel(mu[j] * w[j] * P[j] / (2 * s.I * H)) for j in labels]
        W, dW = [], []
        for j, a in enumerate(zeta):
            n = s.Matrix([1 - a*a, s.I * (1 + a*a), 2*a])
            dn = s.Matrix([-2*a, 2*s.I*a, 2])
            rate = sum((dz[j] - dz[k]) / (a - zeta[k]) for k in labels if j != k)
            W.append((H / P[j] * n).applyfunc(s.cancel))
            dW.append((H / P[j] * (dz[j] * dn + (dH / H - rate) * n)).applyfunc(s.cancel))
        check(*sum(W, s.zeros(3, 1)), *sum(dW, s.zeros(3, 1)))
        check(sum(dW[j].dot(dW[j]) / mu[j] for j in labels))
        J = sum((W[j].cross(dW[j]) / mu[j] for j in labels), s.zeros(3, 1))
        check(*(J - ell * s.Matrix([-1, s.I, 0])))
        G = s.Matrix(4, 4, lambda j, k: W[j].dot(W[k])).applyfunc(s.cancel)
        E = s.Matrix([-mu[j]*w[j]**2 for j in labels])
        f = s.Matrix([0, *(G[1:, 1:].inv() * E[1:, :])]).applyfunc(s.cancel)
        check(*(G * f - E))
        for i, j, k, l in permutations(labels):
            Delta, dDelta = zeta[l] - zeta[k], dz[l] - dz[k]
            z = [s.cancel((a - zeta[k]) / Delta) for a in zeta]
            x, y = z[i], z[j]
            b = s.cancel(w[k] / (w[l] - w[k]))
            L = s.cancel(H / Delta**2)
            K = s.cancel((w[l] - w[k]) / (2*s.I*L))
            factors = [s.cancel(s.prod(a - v for v in z if v != a)) for a in z]
            V = [mu[h] * (b + z[h]) * factors[h] for h in labels]
            S = sum(mu[h] * (b + z[h]) for h in labels)
            dx = (dz[i] - dz[k] - x * dDelta) / Delta
            dy = (dz[j] - dz[k] - y * dDelta) / Delta
            check(dx - K * S * x * (1-x) * (b+y),
                  dy - K * S * y * (1-y) * (b+x),
                  dDelta / Delta - K * (V[l] - V[k]),
                  2*s.I*K*Delta*L**2 - ell)
            for h in labels:
                check(J.dot(W[h]) * Delta * factors[h] + 2*ell*L)
                check(sum(G[h, r] / L**2 * (f[r] / (-4*K**2)) for r in labels)
                      + mu[h]*(b + z[h])**2)
            count += 1
    print("PASS", count, "instantaneous conic tests including one zero rate, Sigma zero and unequal masses")


def boundary():
    # Direct inverse of the physical 3 by 3 system for two coincident pairs.
    x, y = s.symbols("x y")
    A = 2 / (x * (x-1) * y * (y-1))
    B = -2 / (y * (1-x) * (x-y))
    C = 2 / (x * (1-y) * (x-y))
    inv = s.Matrix([[0, A, C], [A, 0, B], [C, B, 0]]).inv().applyfunc(s.cancel)
    # These evaluations are path-independent only if denominators are units.
    for v in inv:
        if v.as_numer_denom()[1].subs({x: 0, y: 1}) == 0:
            raise ArithmeticError("non-unit denominator at double pair")
    check(*(4*inv.subs({x: 0, y: 1}) - s.Matrix([[0, 0, 0], [0, 1, 1], [0, 1, 1]])))
    print("PASS path-independent double-pair limit by direct inversion")

    # Single pair. First check the Jacobian of the mean velocity.
    a, t, h, b, u, v, r, m, n = s.symbols("a t h b u v r m n")
    coords = {x: a+h+t/2, y: a+h-t/2}
    quad = (m*(b+x)**2 + n*(b+y)**2 + r*b**2 + v*(b+1)**2).subs(coords)
    point = {b: -a, h: 0, t: 0, r: -v*(1-a)**2/a**2}
    check(quad.subs(point), quad.diff(h).subs(point), quad.diff(t).subs(point),
          quad.diff(b).subs(point) - 2*v*(1-a)/a)
    mean = ((x*(1-x)*(b+y) + y*(1-y)*(b+x)) / (2*(b*(1-x-y) - x*y))).subs(coords)
    check(mean.subs(point), mean.diff(h).subs(point)+1, mean.diff(t).subs(point))
    # Solve for (psi_i/t, psi_j/t, psi_k/t^2) using the regular matrix at t=0.
    R = s.Matrix([[0, A, t*B], [A, 0, t*C], [t*B, t*C, 0]])
    R = R.subs(coords).subs(h, u*t**2).applyfunc(s.cancel)
    R0, R1 = R.subs(t, 0), R.diff(t).subs(t, 0)
    rhs0 = s.Matrix([0, 0, -r*a**2])
    rhs1 = s.Matrix([-m/4, -n/4, 0])
    z0 = (R0.inv() * rhs0).applyfunc(s.cancel)
    z1 = (R0.inv() * (rhs1 - R1*z0)).applyfunc(s.cancel)
    check(z0[0] - r*a**3*(1-a)/4, z0[1]+z0[0], z0[2]+r*a*a/4)
    check(z1[0]+z1[1] + (m+n)*(a*(1-a))**2/8 + r*a*a/4)
    print("PASS implicit mean equation and first two regularized force coefficients")


def indicial():
    # Work directly with scaled time differentiation D. No local time inversion.
    alpha, kappa, c, q, d, e = s.symbols("alpha kappa c q d e")
    # q = t^(1/3). If D = t^(-kappa) H(q) t d/dt then D[t^a F(q)]
    # is t^(a-kappa) times the expression below. Unspecified terms from
    # ordinary units enter at order q^3 or higher, with arbitrary d and e.
    H = 1 + c*q**2 + d*q**3
    P = 1 - c*q**2/2 + e*q**3

    def scaled_derivative(a, F):
        return H * (a * F + q * F.diff(q)/3)

    acceleration = scaled_derivative(alpha-kappa, scaled_derivative(alpha, P)).expand()
    check(acceleration.coeff(q, 0) - alpha*(alpha-kappa))
    special = acceleration.subs({alpha: 1, kappa: 1})
    check(special.coeff(q, 0), special.coeff(q, 1), special.coeff(q, 2) - c/9)
    print("PASS indicial polynomial and direct t^(-1/3) coefficient c/9 after scaling")


if __name__ == "__main__":
    force()
    conic_tests()
    boundary()
    indicial()
