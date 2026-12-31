"""Independent scalar checks.

Run locally with python3 -B check_adjacent_orders.py. This checks selected algebraic identities.
"""
import sympy as s


def zero(expr):
    residue = s.factor(expr)
    if residue != 0:
        raise ArithmeticError(residue)


def coeff(expr, variable, degree):
    return s.factor(s.diff(expr, variable, degree).subs(variable, 0) /
                    s.factorial(degree))


def forces():
    # Coordinates in the (u,v,w) basis, relative to the center of 123.
    a, m, c, h = s.symbols("a m c h")
    b, T = 1-a, m+c
    d = m/T
    masses = (m*a, m*b, c, h)
    u, v, w = [s.eye(3)[:, i] for i in range(3)]
    x = (-b*u-c*v/T, a*u-c*v/T, d*v, w)
    p, f, g, t = s.symbols("p f g t")
    acc = [s.zeros(3, 1) for _ in masses]
    for i, j, inv3 in ((0, 1, p), (0, 2, f), (1, 2, g), (2, 3, t)):
        acc[i] += masses[j]*inv3*(x[j]-x[i])
        acc[j] -= masses[i]*inv3*(x[j]-x[i])
    pair = a*acc[0]+b*acc[1]
    expected = (
        acc[1]-acc[0]+(m*p+c*(b*f+a*g))*u-c*(g-f)*v,
        acc[2]-pair-T*a*b*(g-f)*u+T*(a*f+b*g)*v-h*t*(w-d*v),
        acc[3]-(m*pair+c*acc[2])/T+(T+h)*c*t*(w-d*v)/T,
    )
    for vector in expected:
        for entry in vector:
            zero(entry)


def singular(k):
    # Keep arbitrary next coefficients in both shape variables.
    A, u, v, skew = s.symbols("A u v skew")
    a = s.Symbol("a") if k == 1 else s.Rational(1, 2)
    b, D = 1-a, a-s.Rational(1, 2)
    chi = A/3 + u*A**2
    y = 2*A*(D+chi)-A**2+v*A**(k+1)
    left = (1+(y+2*b*chi)/(a*b))**s.Rational(-1, 2)
    right = (1+(y-2*a*chi)/(a*b))**s.Rational(-1, 2)
    potential = a*b*(1-a*left-b*right)
    lam = 1-b*left**3-a*right**3
    B = left**3-right**3
    ratio = -a*b*B/(a*left**3+b*right**3)
    gamma = lam-B*A
    zero(coeff(ratio, A, 1)-1)
    for j in range(k):
        zero(coeff(potential, A, j))
        zero(coeff(gamma, A, j))
    g = coeff(gamma, A, k)
    zero(g-(D/(a*b) if k == 1 else -s.Rational(4, 3)))
    zero(coeff(potential, A, k)-a*b*g)
    # Dot u' into the u equation using both plane coefficients.
    e = 2*k
    dot_v = -(1+skew)*(D+chi)+(e+1+skew)*A
    test = coeff(-e*lam+B*dot_v, A, k)/g
    zero(test-(-e+k*(1+skew)))
    zero(test.subs(skew, 1))
    zero(test.subs(skew, 1+e)-k*e)
    print("k", k, "scaled Gamma", g, "radial residual", s.factor(test))


def exterior(k):
    # Normalize l by L and potentials by w34/L. Q is W_*/L^2.
    # V is proportional to Q-l^2. Use the P correction, not the r correction.
    Q, x, a, rho, b, eta, U = s.symbols("Q x alpha rho b eta U")
    rate, j = s.Rational(1, k), s.Rational(1, 2*k)
    ell = 1+eta*x
    V = Q-ell**2
    P, X = 1+rho*x, 1+b*x
    ddP = 2+(2+a)*(1+a)*rho*x
    ddX = rate*(rate+1)+(a-rate)*(a-rate-1)*b*x
    Uc = -V/(2*k*ell**3)
    F = U-1/ell-Uc
    muR = -Uc.subs(x, 0)/ddX.subs(x, 0)
    # Use three separate identities before reducing to the final equations.
    invariant = P*X**(2*k)*((Q-1)/V)**(2*k-2)/ell**6
    acceleration = muR*P*ddX+Uc*X
    speed = -muR*ddP/2+(Q+ell**2)/(2*ell**3)+F/2
    system = s.Matrix([coeff(t, x, 1) for t in (invariant, acceleration, speed)])
    matrix = system.jacobian([rho, b, eta])
    minor = s.factor(matrix[:2, :2].det()/muR)
    zero(minor-(a*(a-1-2*rate)-2*k*rate*(rate+1)))
    det = s.factor(matrix.subs(a, j).det())
    # Q=1 was already excluded. Check that the residual numerator is linear.
    numer = s.fraction(s.cancel(det/muR))[0]
    if s.degree(numer, Q) != 1:
        raise ArithmeticError(numer)
    root = -numer.subs(Q, 0)/s.diff(numer, Q)
    zero(1/root-(s.Rational(23, 7) if k == 1 else s.Rational(177, 55)))
    zero(det.subs(Q, root))
    ratio2 = Q*(2*k+1-Q)**2/(4*k*k)
    bound = ratio2.subs(Q, root)
    stationary = ratio2.subs(Q, s.Rational(2*k+1, 3))
    if not (0 < bound < 1 and stationary < 81):
        raise ArithmeticError((bound, stationary))
    print("k", k, "earlier minor / muR", minor, "determinant", det,
          "L^2/W_*", 1/root, "squared potential ratio", bound)


def earlier_branches():
    d, t = s.symbols("delta t")
    A = 3*t/(t-d**2)
    D = (4-2*d)**2+8*t-8*(1-d)*A
    zero(D.subs(t, 1)-4*d*(1-d)*(2-d)/(1+d))
    zero(((4-4*t)*(2-A)+12*t/A)*(t-d**2)
         -4*((t-1)*(t+2*d**2)+(t-d**2)**2))
    delta = s.Rational(2, 5)
    zero(-2*(4-delta)/(delta*(delta**2-4))-1-s.Rational(59, 16))
    zero(2+4/s.Rational(2, 3)**2-11)


if __name__ == "__main__":
    forces()
    earlier_branches()
    for mode in (1, 2):
        singular(mode)
        exterior(mode)
    print("PASS independent algebra checks")
