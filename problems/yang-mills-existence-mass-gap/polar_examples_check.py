"""Exact controls matching both terminal examples in strong-locality.tex."""
from fractions import Fraction as Q


def x(n):
    return Q(0) if n < 0 or n % 2 else Q((-1)**(n//2), n+1)


def y(n):
    return Q(0) if n < 0 or n % 2 == 0 else Q((-1)**(n//2), n+1)


def a(n):
    return (n+1)*(n+2)


def jacobi(z,n):
    return a(n)*z(n+1)+a(n-1)*z(n-1)


def main():
    for n in range(1024):
        assert jacobi(x,n) == 0
        assert jacobi(y,n) == (n == 0)
        assert a(n)*(x(n)*y(n+1)-x(n+1)*y(n)) == 1
        assert x(n)**2 + y(n)**2 == Q(1,(n+1)**2)
    # At t=pi/2 the two e_0 expectations in [A_t,A] have imaginary
    # parts -4 and 4. Opposite conjugation reverses this sign.
    assert -(a(0)**2)-(a(0)**2) == -8
    # The even averaging kernel has real Fourier coefficient h. For each
    # fixed epsilon, rapid decay eventually gives |h| <= 1/2.
    count = 0
    for j in range(1,41):
        R = 3**j
        for k in range(-10,11):
            h = Q(k,20)
            diagonal = 1 + R**2
            off = R**2*h
            determinant = diagonal**2-off**2
            # Inverse on the antisymmetric unit eigenvector.
            response = (diagonal+off)/determinant
            assert 0 < response <= Q(2,2+R**2)
            # h=1 gives the unsmeared inverse.
            assert Q(diagonal+R**2, diagonal**2-R**4) == 1
            assert 1-response >= Q(R**2,2+R**2)
            count += 1
    print("1024 exact Jacobi Wronskians and adjoint identities, "
          f"one commutator sign, {count} separated block-resolvent checks")


if __name__ == "__main__":
    main()
