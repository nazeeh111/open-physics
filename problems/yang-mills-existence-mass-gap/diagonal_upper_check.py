"""Exact checks on the axis-basis swap and slit interpolation costs."""
from fractions import Fraction as Q
from math import factorial, log, prod


def determinant(v, w):
    return v[0]*w[1] - v[1]*w[0]


def imap(z):
    return Q(5, 4)*(z-1)/(z+Q(3, 4))


def basis_checks():
    valid = valid_target = bad_target = 0
    for length in range(16, 257, 8):
        for mult in range(3, 61):
            c = length*mult//2
            for rlength in range(3*length//8, length//2 + 1):
                a = rlength, length
                b = 0, 2*c
                d = tuple(mult*f-g for f, g in zip(a, b))
                assert d == (mult*rlength, 0)
                assert determinant(a, b) == -determinant(a, d)
                valid += 1
            target = (length, length)
            diag = c, -c
            # Integral basis coefficients needed for equality.
            assert abs(determinant(target, diag)) == determinant(target, b)
            coefficient = Q(determinant(diag, b), determinant(target, b))
            assert coefficient == Q(mult, 2)
            if mult % 2:
                assert coefficient.denominator == 2
                bad_target += 1
            else:
                assert coefficient.denominator == 1
                valid_target += 1
    return valid, valid_target, bad_target


def node_checks():
    # For a polynomial p subtract all residues at the interior poles
    # from that at infinity. This checks the signed interpolation, including
    # the factors at the evaluation point, with exact rational arithmetic.
    count = 0
    for n in list(range(1, 17)) + [24, 32, 48]:
        pts = [imap(Q(3, 8) + Q(2*i+1, 16*n)) for i in range(n)]
        assert all(-Q(7, 10) <= x <= -Q(1, 2) for x in pts)
        assert all(y-x >= Q(1, 16*n) for x,y in zip(pts, pts[1:]))
        coeff = [-(1-x*x)*prod(-y*(1-y*x)/(x-y) for y in pts if y != x)
                 for x in pts]
        assert sum(map(abs, coeff)) <= Q((32*n)**(n-1), factorial(n-1)) <= 256**n
        # Laurent expansion at infinity in u=1/eta for the Blaschke product.
        series = [Q(1)] + [Q(0)]*8
        for x in pts:
            term = [x*x] + [-(1-x*x)*x**k for k in range(1,9)]
            series = [sum(term[j]*series[k-j] for j in range(k+1))
                      for k in range(9)]
        for k in range(9):
            assert (k==0) + sum(x**k*b for x,b in zip(pts,coeff)) == series[k]
            assert abs(series[k]) <= Q(7, 10)**n
            count += 1
    return count


def exponent_checks():
    a, b = log(10 / 7), log(256)
    theta = a/(a+b)
    assert .060 < theta < .061
    count = 0
    for k in (2, 7, 64, 1024, 100000):
        for x in (0.1, .5, 1.0, 2.0, 3.0):
            for V in (64, 256, 2**20):
                n = 1 + int(V*x/(a+b))
                rhs = (2-theta+8/k)*x*V + b
                assert max((2+8/k)*x*V-a*n, (1+1/k)*x*V+b*n) <= rhs + 1e-7
                count += 1
    return count


if __name__ == "__main__":
    n, m, k = basis_checks()
    print(f"{n} basis swaps, {m} exact targets, {k} wrong parity targets rejected")
    print(f"{node_checks()} exact Laurent and residue tests")
    print(f"{exponent_checks()} exponential comparisons")
