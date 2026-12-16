"""Exact critical powers and simple controls for the improved trace pinch."""
from fractions import Fraction as Q


def main():
    n = 0
    for t in (2, 4, 8, 16, 32, 64):
        # sigma=t^-12, beta=t^24, r=t^-6, tau=t^-8.
        sigma = Q(1, t**12)
        r = Q(1, t**6)
        tau = Q(1, t**8)
        for R in (1, 2, t, t*t, t**3, t**5):
            m_frac = sigma+tau/R
            assert m_frac*Q(1, t**4) <= 2*sigma
            assert (m_frac**3*sigma**2) <= 8*sigma**4
            assert (tau**2+sigma/R) <= 2*sigma
            if R <= t**3:
                assert R**4*sigma <= 1
            else:
                assert Q(1, R**4) < sigma
            n += 1
        # The coarse squared-operator bound on a low space of fraction tau
        # loses a factor t when one uses r in place of tau.
        assert tau**2*r == t**2*sigma**2
        assert tau**3 == sigma**2
    # Rank-one positive matrix [[1,1],[1,1]] saturates the summed diagonal
    # bound. Deleting diagonal entries first destroys it.
    for z in (0, 1):
        max_eigenvalue = z+1
        sum_diagonal_norm = 2*z
        assert (max_eigenvalue <= sum_diagonal_norm) == (z == 1)
    print(f"{n} exact low-mode scales, 6 losses detected, positivity control")


if __name__ == "__main__":
    main()
