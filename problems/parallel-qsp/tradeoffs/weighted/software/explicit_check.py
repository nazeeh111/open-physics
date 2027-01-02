"""Polynomial identities and the explicit comparison with all eight searches."""
from fractions import Fraction as Q
from math import comb

from check import UNIT, read, verify, winner, require
from explicit import evaluate
from study import CASES, HERE


def identities():
    count = 0
    for r in range(1, 9):
        for N in (3*r, 4*r, 8*r):
            m = r-1
            y = [0]*(m+N+1)
            for k in range(m+1):
                c = (-1)**(m-k)*comb(2*N+m, k)*comb(m, k)
                for i in range(N+m-k+1):
                    y[k+i] += c*(-1)**i*comb(N+m-k, i)
            # Test (1-u)D' + [A(1-u)-N^2] y = 0, D = u(1-u)y'.
            A = (N+m)*(N+m+1)
            derivative = [0]*(len(y)+1)
            for i, c in enumerate(y):
                if i:
                    derivative[i-1] += i*i*c
                    derivative[i] -= (i+1)*i*c
                derivative[i] += A*c
            for i in range(len(y)):
                require(derivative[i]-derivative[i-1] == N*N*y[i], "Jacobi equation")
            require(derivative[-2] == 0, "top coefficient")
            # Horner-free exact L2 check.
            integral = sum(Q(a*b, i+j+1) for i, a in enumerate(y)
                           for j, b in enumerate(y))
            require((2*N+2*m+1)*integral == 1, "Jacobi norm")
            count += 1
    print("Checked polynomial identities and integrals", count)


def main():
    identities()
    print("d q best_explicit_count weighted_over_explicit_upper_ppm")
    for d, q in CASES:
        rows = verify(read(HERE/"records"/f"d{d}q{q}.json"))
        explicit = [price for price, _ in evaluate(d, q)]
        for ((a, b), _), (x, y) in zip(rows, explicit, strict=True):
            require(y <= a <= b <= 3*x, "Jacobi bracket")
        r, (lo, _) = winner(explicit)
        _, (_, hi) = winner([price for price, _ in rows])
        print(d, q, r, (10**6*hi+lo-1)//lo)


if __name__ == "__main__":
    main()
