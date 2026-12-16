# Independent check of sharpness and scope for the local energy estimate

Stack+ packet **4a8303bf34fed4d9139498d69cd2678fdcdff2e1b9364ecd4d06b17eb7813d05** verified. The SHA-256 for local-energy.tex was **d319ebdccef044dbcc6d06ed17fe4912b4e686e29e7c0f7c15fc6ab1659b7b4d**.

**Decision.** Section 5, the abstract and the prior-work comparisons pass. The dependence on the compression ceiling, the mean energy and the diameter of a joint momentum set is sharp as stated. The counterexample in two spatial dimensions shows the dimensional premise of the norm convergence is substantive.

## Free scalar tests

With $q=\widehat f/\sqrt{2|p|}$ and the stated Fock convention the displacement of the Weyl vectors $\exp(\pm i\Phi(q))\Omega$ is $\pm i q$. The sine one-particle component is therefore $e^{-\|q\|^2/2}q$. At the origin $|q|^2$ has radial factor proportional to $1/|p|$, so the squared norm below $E$ has order $E^{d-1}$. The test $f_R$ introduces exactly $R^{d/2}$ in front of $q(Rp)$ and preserves its one-particle norm. The time-zero localization by compact time approximation is valid for $d\ge2$ since the small-momentum singularity is integrable in this norm and the Fourier factors of the time approximate identity can be chosen bounded by one. On the superposition used for the mean-energy bound the vacuum and one-particle diagonal expectations of the sine both vanish by particle parity. The cross term has size proportional to $\varepsilon$ while the energy is proportional to $\varepsilon^2$.

For the narrowing example the normalized indicator $g$ gives independent uniform draws in the ball of radius $\kappa/2$. The convolution assertion follows from layer cake and slicing two balls by lines along the center displacement. Every slice overlap is the intersection length of intervals with fixed lengths and increasing center distance, hence nonincreasing. Thus $Z_n\le Z_{n-1}$ by conditioning on the final momentum, and the centered inner ball contains at least $2^{-d}Z_{n-1}$ by monotonicity of the average density. For all sufficiently small $\kappa$ the test has fixed sign on this ball. Explicitly the creation contraction is
\[
 \frac{\sqrt n}{\sqrt{Z_n Z_{n-1}}}
  \int q_<(p)g(p)
  \Pr\{|S_{n-1}|\le\kappa,\ |S_{n-1}+p|\le\kappa\}\,d^d p.
\]
Restricting to $|S_{n-1}|\le\kappa/2$ gives the printed lower bound, and $\int q_< g$ is bounded below by a positive multiple of $\kappa^{(d-1)/2}$. The factor $\sqrt n$ then gives the desired $\sqrt E\,\kappa^{(d-2)/2}$. The Bose symmetry produces the factor $\sqrt n$ once.

The high-momentum Fock factor of both states is the vacuum. In each normalized low-momentum sector, $\|\Phi(q_<)^3\psi_{n-1}\|\le C(n+3)^{3/2}\|q_<\|^3$ by applying the successive creation and annihilation estimates. Its ratio to the lower linear term is $O_E(\kappa^{d-2})$. The same bound applies after normalizing any nonzero energy-bin projection, since the particle sectors and the one-particle momentum support are unchanged. The bin-pair matrix of the linear creation term has bandwidth one, so Cauchy–Schwarz for three diagonals gives total norm-product weight at most three. Retaining a maximizing normalized pair does not require a uniform lower bound on the probability of any particular total energy bin. The allowed two bins have total energy width at most $2\kappa$ and the spatial momentum diameter is at most $2\kappa$. This gives the claimed joint support. Any putative smaller Fourier power $\beta<2$ would bound these same matrix elements by $O(\kappa^{(d-\beta)/2})$, a contradiction.

For the two-dimensional displacement the radial mean energy is $2\pi L^{-3/2}\int_\epsilon^b dr/r=2\pi L^{-1/2}$. The field mean is bounded below by a constant times $L^{-3/4}\int_\epsilon^b dr/r=L^{1/4}$. The fixed variance is independent of the displacement. The threshold projection is in the local algebra since every real multiple of the localized Weyl generator exponentiates there. Chebyshev gives probabilities converging to one and zero respectively in the coherent and vacuum states. At any fixed $E>0$ the squared discarded norm of the spectral truncation is at most $2\pi/(E\sqrt L)$, which tends to zero. The projection depends on the displacement, as permitted by the local supremum.

## Abstract and references

The stated constant follows from derivative costs $3/R$ and $9/(2R)$, the convolution support of radius $4R$ and the sum of the two generator contributions. The three-component gradient costs $\sqrt{7680\pi E}\,R$. The Fourier factor is $\sqrt E/\pi$, and $\sqrt{7680/\pi}+2<52$. Applying the norm bound to $2A-1$ for effects gives the factor 26. The relaxation claim in the abstract correctly refers to a fixed normal state. A compact family of boosts gives spatial radius comparable with the displacement norm, and rotations of the transformed vector then have summable Fourier coefficients on the fixed parameter patch. The direction-average Newton sum is bounded since the rotation parameter dimension is $d-1$ and the singular power is $d-2$. The convergence in this statement does not assert a uniform rate over arbitrary normal states.

I checked [Buchholz's bibliographic record](https://inspirehep.net/literature/282571), [Dybalski's nuclearity results](https://arxiv.org/pdf/0706.4049#page=7), [the massless case](https://arxiv.org/pdf/0803.1468#page=11), [the coincidence condition](https://arxiv.org/abs/0905.2050) and [the infrared-order definition and free-field theorems](https://arxiv.org/pdf/0901.3127#page=24). The latter distinguish the general weight $d+1+\epsilon$ from the massless-model order two. [Herdegen, Proposition 8](https://arxiv.org/pdf/1405.5317#page=13) uses one-sided weights and a different derivative condition. The localized entropy comparisons with [Longo](https://link.springer.com/article/10.1007/s00220-025-05261-1) and [Hollands and Longo](https://arxiv.org/abs/2501.03849) are appropriately scoped.

The control below tests eight finite three-dimensional staggered particle counts, the strict numerical constant, twenty explicit annulus scalings and 56 exponent comparisons. The finite analogues test normalization and signs only.

```python
"""Finite checks of the compression and free-field lower estimates."""
from collections import Counter
from fractions import Fraction as F
from math import pi,sqrt


def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))


def ball(x,r):
    return sum(a*a for a in x)<=r*r


def discrete(n):
    # Discrete single-particle surrogate only. Zero momentum is assigned
    # homogeneous test weight one here, not continuum density |p|^-1.
    origin=(0,0,0)
    draws=[origin]+[tuple(s*int(i==j) for i in range(3))
                    for j in range(3) for s in (-1,1)]
    q=len(draws)
    mass=Counter({origin:1})
    for l in range(1,n+1):
        zprev=sum(v for k,v in mass.items() if ball(k,2))
        inner=sum(v for k,v in mass.items() if ball(k,1))
        assert 8*inner >= zprev
        new=Counter()
        pairs=0
        for k,v in mass.items():
            for d in draws:
                h=plus(k,d)
                new[h]+=v
                if ball(k,2) and ball(h,2):
                    pairs+=v
        z=sum(v for k,v in new.items() if ball(k,2))
        assert z <= q*zprev
        assert pairs >= q*inner
        # With g normalized indicator and q_low=g, compute the squared
        # overlap divided by the particle number using ordered tuples.
        assert F(pairs*pairs,q*z*zprev) >= F(1,64)
        mass=new


def gradient():
    # Exact use of pi>3.14 for the strict printed constant.
    assert F(7680)/F(314,100) < 50**2
    # Endpoint dimension d=2. Mean energy times L^1/2 is 2 pi.
    # Take q exactly r^-1/2 on the chosen annulus for this integral.
    for j in range(1,21):
        L=16**j
        energy=2*pi/sqrt(L)
        mean=4*pi*L**.25
        assert abs(energy*mean*mean-32*pi**3) < 1e-10
    # Narrow-support contradiction exponents.
    for d in range(3,10):
        for i in range(1,9):
            beta=F(2)-F(1,2**i)
            assert F(d-2,2)<(F(d)-beta)/2
            assert F(3*(d-2),2)>F(d-2,2)


if __name__=="__main__":
    discrete(8)
    print("8 discrete three-dimensional overlap tests passed")
    gradient()
    print("52 bound, 20 annulus and 56 narrowing-power checks passed")

```
