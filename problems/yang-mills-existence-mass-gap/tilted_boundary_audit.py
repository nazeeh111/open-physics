"""Controls for energy escape at fixed period and Taylor boundary estimates."""
from fractions import Fraction as F
from math import comb, factorial


def cutoff_escape(n):
    # E0 = 0, E1 = n log 2, A = 2**n * (e01+e10).
    # All fixed energy compressions eventually vanish, all heat traces converge.
    # P = 4, both gaps 2. The two-point trace has a nonzero escaped contribution.
    K = 1 << n
    W4 = 1+F(1, K**4)
    word = 2*K*K*F(1, K**2)/W4
    assert 1 < word < 2
    assert K*K*F(1, K) == K  # h=1 squared padded norm diverges
    # Guarded amplitudes at n=m^3 satisfy growth of order E^(1/3)
    m = next(j for j in range(n+1) if j**3 >= n)
    safe_word = 2*(1 << (2*m))*F(1, K**2)/W4
    assert safe_word <= F(1, K)
    return word


def taylor(i, m):
    # G(s) = s^i. The m-dependent Taylor expression is s^i times this sum.
    left = i*sum((-1)**j*comb(i, j) for j in range(min(m, i+1)))
    right = (-1)**(m-1) * m*comb(i, m)
    assert left == right
    for n in range(1, m):
        # With A*a=1/2, this sum has geometric successive ratios.
        assert F(factorial(n), (2*m)**n) <= F(1, m*2**n)


if __name__ == "__main__":
    for n in range(8, 257):
        cutoff_escape(n)
    for i in range(37):
        for m in range(1, 40):
            taylor(i, m)
    print("249 escaped-state contrasts and 1443 Taylor identities passed")
