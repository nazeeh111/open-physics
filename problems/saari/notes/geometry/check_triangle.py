"""Exact coefficient checks for the triangle argument.

Run locally with python3 -B check_triangle.py. This checks selected algebraic identities.
"""

from fractions import Fraction as F


def third(exponent):
    """Multiplier of x^(exponent-3) after three x derivatives."""
    return exponent * (exponent - 1) * (exponent - 2)


def test_balances():
    """Compare the two infinity coefficients of the D = 1 systems."""
    table = {}
    for j, sign in ((1, 1), (1, -1), (2, 0)):
        exponent = F(j + 2, 2)
        first = -third(2 * exponent) / (2 * (2 * j + sign))
        second = -third(-exponent) / (-3 * exponent + 2 * j - sign)
        assert first != second
        table[j, sign] = first, second
    assert table == {(1, 1): (-1, F(-15, 4)),
                     (1, -1): (-3, F(-35, 4)),
                     (2, 0): (-3, -12)}
    # Reversing sign covers the weak pole case. At constant C, the
    # double root Q = q1*(tau-t*)^2 really does solve the leading equation.
    assert F(3, 2) * 2 / third(-1) == F(-1, 2)  # q1/(mu*C)
    print("D = 1 infinity comparisons", table)


def test_linear_square():
    """Recover the residue from the P and Q equations, for k/c = +/-1."""
    for d in (-1, 1):
        # Coefficients of q^(3/2), in units of a*kappa*c/s1^2.
        p = 2 * (-F(3, 2) + 2 + d) / third(F(3, 2))
        q = -2 * (-F(3, 2) + 2 - d) / third(F(3, 2))
        # Differentiate P^(-3/2), Q^(-3/2) in the new coefficient.
        plus = -F(3, 2) * (q + p)
        minus = -F(3, 2) * (q - p)
        assert (plus, minus) == (16 * d, -8)
        # The three summands are (g+f)'C, 2(g+f)C', (g-f)K.
        residue = 2 * (-plus + 2 * plus + minus * d)
        assert residue == 16 * d and third(2) == 0
        print("q^-1 coefficient in units of a*kappa^2*c^2/s1", residue)


def test_natural_clock():
    # Multiply both coefficients at a double zero by S_e^(3/2).
    for m1, m2, m3, m4 in ((1, 1, 1, 1),
                            (1, 2, 3, 5),
                            (F(1, 10**16), 10**12, 7, F(1, 233))):
        m = m1 + m2
        B = m1 * m2 / F(7, 3)
        omega2 = m / B**3
        for mi, delta, sign in ((m1, m2 / F(m), -1), (m2, -m1 / F(m), 1)):
            for mj in (m3, m4):
                pA = F(-13, 7)
                S = -omega2 * delta * pA / 2
                left = 2 * B**3 * mi * mj * third(-1) * S / (m1 * m2)
                right = -3 * sign * mj * pA
                assert left == 2 * right != 0
    # If a=0 and A=exp(+/-i*omega*tau), divide the ODE by i*omega^3*F0.
    for sign in (-1, 1):
        root = -F(sign, 2)
        assert -root**3 + F(3, 2) * root + sign == sign * F(3, 8)
    print("Natural clock double-zero factors and exponential branches passed")


def test_cancellation():
    """Explicit affine data over a null pair with H=1 and a unit normal.

    v = D*u_* + p*w_* + n*normal, so v^2 = D*p + n^2.
    Take m1=1, C=D=1-t and choose opposite signs for l1,l2.
    """
    for m2, m3 in ((2, 3), (1, 1)):
        m = 1 + m2
        T = m + m3
        i1, i2 = F(m2, m), F(-1, m)
        for t in map(F, (0, 1, 2, F(-1, 2))):
            D = C = 1 - t
            if m2 == 2:
                A, p, n2 = 1 + t, -3, 6
            else:
                A, p, n2 = 1, 0, (1 + 2 * t)**2
            a = D * p + n2
            l1sq, l2sq = a + i1 * A * p, a + i2 * A * p
            assert l2sq == m2**2 * l1sq  # l2=-m2*l1 cancels the sum
            B1 = F(m3, T) * D + i1 * A
            B2 = F(m3, T) * D + i2 * A
            B3 = -F(m, T) * D
            assert B1 + m2 * B2 + m3 * B3 == 0
            if t == 0:
                assert len({B1, B2, B3, 0}) == 4
            if m2 == 1 and t == F(-1, 2):
                assert B2 == l1sq == l2sq == 0  # this zero must be avoided
            if t == 1:
                assert B1 * B2 * l1sq * l2sq != 0
                assert C == B3 == 0  # C*B3 has a double zero, the others simple
    print("Equal and unequal mass cancellation examples passed")


if __name__ == "__main__":
    test_balances()
    test_linear_square()
    test_natural_clock()
    test_cancellation()
