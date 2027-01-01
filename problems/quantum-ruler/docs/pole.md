# A consistency check on the DIMPY one-magnon fit

**Question.** Can the shape fitted to the sharp mode at 100 mK also be the shape of the entire energy-weighted odd response of the two-exchange ladder?

Let $l$ be the mean leg dot product per leg bond and $R$ the negative of the mean rung dot product. The spin-half test energy is $u=l-rR/2$. For the isotropic nearest-neighbor model the thermal first moment of one spin component in the odd channel, with the normalization of [the spectroscopy guide](spectroscopy.md), is

$$M_-(q)=\frac{2J_{\rm leg}}3[-l(1-\cos q)+rR].$$

This is the energy-loss moment with detailed balance, $\int_0^\infty E(1-e^{-E/k_BT})S_-(q,E)\,dE$. In the double commutator with a normalized Fourier spin mode, each exchange gives minus half its strength times the squared Fourier coefficient difference and the mean transverse dot product. The latter is two thirds of the scalar product by isotropy. The odd phase is opposite across every rung. The resulting convention agrees up to a common prefactor with [Schmidiger et al., Eq. 4](https://arxiv.org/abs/1105.4832). In particular

$$ M_-(\pi)=-4J_{\rm leg}u/3,\qquad M_-(0)=2J_{\rm leg}rR/3.$$

The energy identity at $\pi$ can be used as a **single absolute moment** test. A lower bound on that moment gives an upper bound on the energy for known $J_{\rm leg}$. This conversion assumes the two-exchange Hamiltonian or an explicit commutator correction. The geometric criterion itself does not require a thermal model.

## A relative-intensity discrepancy

Choose a stronger auxiliary rung coupling $q_*=7/10$. Its ground energy per spin is at least $b_*$. The comparison is valid for any state in the original experiment's Hilbert space.

$$ b_*\le u-(q_*-r)R/2,\qquad
\frac{M_-(\pi)}{M_-(0)}\ge
\frac{(-U)(q_*-r)}{r(U-b_*)} .$$

Here $u\le U<0$, $U>b_*$, and the denominator moment is positive. If the denominator vanishes then the pole at zero has zero moment too and the finite-ratio pole hypothesis cannot supply the $\pi$ response. The code bounds the last expression conservatively on 256 closed ratio intervals. It uses the common excess bound and the larger of the two endpoint bulk comparison values for $U$ in each interval. The substitution of the higher $r$ in both explicit appearances decreases the lower bound.

The reported single-mode coefficient ratio is $1.42(16)$. Taking $1.58$ as an upper sensitivity limit on the **actual pole coefficient**, the odd pole moment ratio cannot exceed $1+2(1.58)=4.16$. Specifically the assumption is $P(\pi)\le4.16P(0)$ for the **detailed-balance-weighted** pole. If the fit supplied only a raw positive-energy coefficient, its ratio needs multiplication by $(1-e^{-E_\pi/k_BT})/(1-e^{-E_0/k_BT})$. This factor is below one for the reported endpoint ordering $E_\pi=0.33(1)$ meV and $E_0=1.55(1)$ meV. The line fitted in the experiment targets odd rung phase $\pi$. The printed parameters of this line are rounded. Respect the actual geometry and resolution before interpreting the endpoint ratio. The authors note possible absorption errors, rejected scans and missing continua. The coefficient is inferred from a global fit. Neither endpoint is treated here as an independent exact measurement.

Write $P$ for the pole moment and $L$ for the lower bound on the full ratio. Positivity gives $P(0)\le M_-(0)$. Consequently

$$1-P(\pi)/M_-(\pi)\ \ge\ 1-4.16/L.$$

This is a fraction of the **energy-weighted moment**. It is not a missing count fraction, a new excitation assignment or a measurement of the continuum. An upward relative change of $L/4.16-1$ in the permitted pole ratio erases this guarantee. Such a bias is not ruled out by the published fit. The interval, the fitted exchanges and the nearest-neighbor equilibrium hypothesis all matter. The calculation quantifies a test of an approximation that the original work explicitly warned about.
