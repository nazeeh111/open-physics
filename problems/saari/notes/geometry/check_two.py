"""Independent algebra checks for the two-zero surface review.

Run locally with python3 -B check_two.py. This checks selected algebraic identities.
"""
import sympy as S
from sympy.polys.rings import ring


u, t, a, b = S.symbols("u t a b")


def cut(x, through=11):
    """Discard terms too far above the order under comparison."""
    return S.Poly(S.expand(x), u).rem(S.Poly(u**(through + 1), u)).as_expr()


def coeff(x, i):
    return S.factor(x.expand().coeff(u, i))


def singular(X, Y, R, a, b, A0, Ap, B0, Bp, fifth):
    """Clear the denominators in (11), without a binomial series for F.

    For F = 1/sqrt(s), if d^n g = F*N/s^k, differentiating replaces
    N by s*N' - (k + 1/2)*s'*N and increases k by one.
    """
    # Only polynomial operations are needed, with rational coefficients.
    # Keep an explicit sparse ring to avoid expanding large expression trees.
    K, u, _, _, _ = ring("u,t,a,b", S.QQ)
    X, Y, R, a, b, A0, Ap, B0, Bp = [
        K.from_expr(S.sympify(z)) for z in (X, Y, R, a, b, A0, Ap, B0, Bp)]

    def cut(g):
        return K.from_dict({e:c for e,c in g.items() if e[0] <= 11})

    def osc(frequency_squared, value, slope):
        pol = [value, slope]
        for j in range(2, 10):
            pol.append(-frequency_squared*pol[-2]/(j*(j-1)))
        return sum(x*u**j for j, x in enumerate(pol))

    A = osc(a, A0, Ap)
    B = osc(b, B0, Bp)
    s = cut(2 * (X*A + Y*B + R*A*B))
    ds = s.diff(u)

    def step(N, k):
        return cut(s*N.diff(u) - (2*k+1)*ds*N/2)

    def force(P, H):
        # P.H stands for P dot d with the oscillator factored out of P.
        return cut(-2*step(cut(P*H), 1) - 4*s*P.diff(u)*H)

    TA = force(A, X + R*B)
    TB = force(B, Y + R*A)
    F1 = step(K.one, 0)
    F3 = step(step(F1, 1), 2)
    L = cut(a*TA + b*TB)
    if not fifth:
        return s.as_expr(), cut(2*F3 - s*L).as_expr()
    F5 = step(step(F3, 3), 4)
    s2, s3 = cut(s*s), cut(s*s*s)
    N = 2*(F5 + (a+b)*s2*F3 + a*b*cut(s2*s2)*F1)
    N -= s*step(step(L, 2), 3) + a*b*s3*(TA + TB)
    return s.as_expr(), cut(N).as_expr()


def check_double():
    # Normalize y=1 and q=1. Then p=-t and r=-1-t.
    aa, bb = -4*t*(1+2*t)/3, -4*(2+t)/3
    M, rhs = S.linear_eq_to_matrix(
        [a+b*t+4*t*(1+t), 2*a+(a-b)*t-2*b*t*t], a, b)
    assert S.expand(M.det()+3*t*(t+1)) == 0
    assert (M*S.Matrix([aa, bb]) - rhs).applyfunc(S.expand).is_zero_matrix
    s, N = singular(t, 1, -1-t, aa, bb, 1, -t, 1, 1, True)
    leading = coeff(s, 2)
    assert S.expand(leading+2*t*(t+1)) == 0
    assert all(coeff(N, j) == 0 for j in range(7))
    # N = L*s^(11/2) so the first correction uses the 11/2 power.
    c4 = S.factor(coeff(N, 7)/leading**4)
    c3 = S.factor(coeff(N, 8)/leading**4 -
                  S.Rational(11, 2)*coeff(s, 3)/leading*c4)
    assert S.expand(c4 - 8*t*(t+1)*(85*t*t-8*t+85)/9) == 0
    assert S.expand(c3 - 32*t*(t-1)*(t+1)*(13*t*t+136*t+13)/81) == 0
    assert S.Poly(S.gcd(c4, c3), t).monic().as_expr() == t*t+t
    print("double, scaled orders -4 and -3", c4, c3)


def check_higher():
    # Three independent local configurations with D=1.
    trials = [
        ("R=0, both oscillators zero", (1, -1, 0, a, b, 0, 1, 0, 1),
         3, -(a-b)/3, -S.Rational(105, 4)+9),
        ("X=0, row tangent", (0, 1, -1, a, b, 1, 0, 0, 1),
         3, a, -S.Rational(105, 4)+7),
        ("T=0, stationary oscillators", (-a, b, a-b, a, b, 1, 0, 1, 0),
         4, 5*a*b*(a-b)/12, -48+S.Rational(96, 5)),
    ]
    for label, args, k, Sk, target in trials:
        s, N = singular(*args, fifth=False)
        assert all(coeff(s, j) == 0 for j in range(k))
        assert S.expand(coeff(s, k)-Sk) == 0
        n = 3*k-3
        assert all(coeff(N, j) == 0 for j in range(n))
        residual = S.cancel(coeff(N, n)/Sk**3)
        assert residual == target
        print(label, "order", k, "normalized residual", residual)


def check_shared():
    U, V = S.symbols("U V", positive=True)
    # Opposite corners, with y scaled to one, s=0 and r=-1-t.
    t1 = S.solve(-U*t-V+U*V*(-1-t), t)[0]
    t2 = S.factor(U*t1/V)
    assert S.factor((t1-t2)/(t1+1)) == U+1
    assert S.factor(t1.subs(V, U)) == -1
    # At a common oscillator zero choose the two slopes 1 and -1.
    # A second slope cancellation requires U=V. The positive ratio of the
    # two weights times the square-root magnitudes then equals U^3.
    assert S.solve(U-V, V) == [U]
    assert S.solve(U**3-1, U) == [1]
    assert (1+V).subs(V, 1) == -(-1-U).subs(U, 1)
    print("simultaneous roots, diagonal ratios", t1, t2)


def check_clocks():
    y, tau, lam = S.symbols("y tau lam", nonzero=True)
    h = S.S.Half

    def squares(X, Y, R, A, B, beta=(-h,h)):
        return [S.factor(2*(alpha*X*A + be*Y*B + alpha*be*R*A*B))
                for alpha in (h,-h) for be in beta]

    # The two omitted-target forms at equal masses. The two exponential
    # powers are different even though their square classes agree.
    A, B = (2*y+1/y)/3, 2*y-1/y
    assert squares(3, 1, 0, A, B) == [2/y, 4*y, -4*y, -2/y]
    for mode in (lam, -lam):
        F_rate = -mode/2
        lhs = 2*F_rate*(F_rate**2-lam**2)
        rhs = -lam**2*(-F_rate-2*mode)
        assert S.cancel(lhs/mode**3) == S.Rational(3, 4)
        assert S.cancel(rhs/mode**3) == S.Rational(3, 2)
    # Equal masses allow two shared moving targets. The zeros are simple
    # for the independent variables, and opposite signed squares remain.
    moving = squares(2, 1, 0, (1+tau)/2, 1+tau)
    expected = [0, 2*(tau+1), -2*(tau+1), 0]
    assert all(S.expand(x-z) == 0 for x, z in zip(moving, expected))
    print("shared varying target, squares", moving)
    # Unequal column masses. The targets +/-2/9 are *both* critical.
    # Use y=exp(i*time), so A''=-A.
    c = (9+S.sqrt(77))/18
    A = c*y+(1-c)/y
    assert S.simplify(A.subs(y, 1)-1) == 0
    arr = squares(-4, 1, 3, A, 1, (-S.Rational(2, 3), S.Rational(1, 3)))
    assert S.cancel(arr[0]/arr[3]) == -2
    assert S.cancel(arr[1]/arr[2]) == -h
    for val in arr:
        assert S.simplify(S.discriminant(S.expand(y*val), y)) == 0
        assert S.simplify(val.subs(y, 1)) != 0
    print("clocks, omitted targets, moving target tie, two critical targets")


def check_fast():
    x, c, GA, GB, w, rho, muA, muB = S.symbols(
        "x c GA GB w rho muA muB", nonzero=True)

    def dP(g):
        return S.diff(g, x)/(2*x)

    # a=w/muA, b=w/(rho^2 muB), after division of B by rho^3.
    aa, bb = w/muA, w/(rho**2*muB)
    u1, v1 = 4*aa*x/c**2, -4*bb*x/c**2
    assert S.simplify(c**2*dP(dP(u1)) + aa/x**3) == 0
    assert S.simplify(c**2*dP(dP(v1)) - bb/x**3) == 0
    Fp = (u1*GA + v1*GB)/x**3
    left = S.factor(c**2*dP(dP(dP(-2*Fp*x**3/w)))*x**5)
    right = S.factor(2*dP((GB/(rho**2*muB)-GA/muA)/x**3)*x**5)
    assert S.cancel(left + right) == 0
    for g1, g2 in [(1, 0), (0, 1), (1, -1)]:
        print("fast, contractions", (g1, g2),
              "left minus right", S.factor((left-right).subs({GA:g1, GB:g2})))


def check_adjacent_linear():
    q, c, k, slope, kappa, unit = S.symbols("q c k slope kappa unit")

    def d(h):
        return slope*h.diff(q)

    C = c*q
    K = k*slope
    f0 = q**(-S.Rational(3, 2))
    P = -16*unit*kappa*(c/2+k)*q**S.Rational(3, 2)/(3*slope**2)
    Q = 16*unit*kappa*(c/2-k)*q**S.Rational(3, 2)/(3*slope**2)
    for T, sign in [(P, 1), (Q, -1)]:
        forcing = sign*2*unit*kappa*(d(f0)*C + f0*(2*d(C) + sign*K))
        assert S.simplify(d(d(d(T)))-forcing) == 0
    fp, gp = [-S.Rational(3, 2)*f0*T/q for T in (P, Q)]
    pole = S.factor(2*kappa*(d(fp+gp)*C+2*(fp+gp)*d(C)+(gp-fp)*K)*q)
    assert S.simplify(pole-16*unit*kappa**2*k*c/slope) == 0
    print("adjacent linear, simple-pole coefficient", pole)


def check_log():
    # Exercise the triangular recursion with delta=1/4 and eta=3/4.
    # u = z^(1/4), r_* = U = m_i = 1, C=-2, K=0, Q0=xi^2.
    # This tests the two formal recursions, without imposing compatibility
    # with all other equations of motion.
    xi, L = S.symbols("xi L")

    def D(g):
        return (S.diff(g, xi) + S.diff(g, L)/xi).expand()

    def primitive(g):
        out = S.Integer(0)
        for term in S.Add.make_args(g.expand()):
            data = term.as_powers_dict()
            n, m = S.Integer(data[xi]), S.Integer(data[L])
            coeff = term / (xi**n*L**m)
            assert coeff.is_Rational and n.is_integer and m.is_integer and m >= 0
            if n == -1:
                out += coeff*L**(m+1)/(m+1)
            else:
                out += coeff*xi**(n+1)*sum(
                    (-1)**j*S.factorial(m)*L**(m-j) /
                    (S.factorial(m-j)*(n+1)**(j+1)) for j in range(m+1))
        assert (D(out)-g).expand() == 0
        return out.expand()

    def reciprocal(Q, power):
        v = (Q-xi**2)/xi**2
        return cut(sum(S.binomial(-S.Rational(power, 2), j)*v**j
                       for j in range(4))/xi**power, 3)

    Q = xi**2
    for i in range(1, 4):
        f = cut((1-u*reciprocal(Q, 1))**3, 3)
        Q += u**i*primitive(primitive(4*f.coeff(u, i)))
    G = reciprocal(Q, 3)
    J = sum(u**i*primitive(primitive(4*G.coeff(u, i))) for i in range(4))
    assert (D(D(D(J))) - 4*D(G)).expand() == 0
    assert (D(D(D(Q))) - 4*D(f)).expand() == 0
    assert (J.coeff(u, 0)-2/xi).expand() == 0
    assert (Q.coeff(u, 1) + 12*xi*L - 12*xi).expand() == 0
    assert D(D(D(xi**2*L))) == 2/xi
    print("weak-pole recursion through eta, log degrees",
          S.degree(Q, L), S.degree(J, L))


if __name__ == "__main__":
    print("SymPy", S.__version__)
    check_double()
    check_higher()
    check_shared()
    check_clocks()
    check_fast()
    check_adjacent_linear()
    check_log()
    print("PASS")
