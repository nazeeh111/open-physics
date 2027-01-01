# A phase error can imitate entanglement

Consider two legs with spin Fourier amplitudes $A,B$ at the same longitudinal wavevector. Define $E=(A+B)/\sqrt2,\ O=(A-B)/\sqrt2$. With a rung phase $\phi$, the measured amplitude, up to a global phase and normalization, is

$$
\cos(\phi/2)\,E-i\sin(\phi/2)\,O.
$$

Away from an exact parity point the intensity includes a signed interference term. Small phase errors change a diagonal intensity coefficient quadratically. They can change this interference **linearly**. Independent scattering from distinct ladder systems does not remove interference on one ladder.

## A sufficient experimental correction

One option uses phase-reflected settings. For every true point on one side of the target rung phase, give equal response to the reflected point. The diagonal terms agree and the cross term changes sign. This requires the *same* complex parity spectral matrix and spin components at the two points. At fixed $h$ the DIMPY ideal two-ladder geometry admits reflection around $k=0$ and a parity center $l_0(h)$. The setting $(h,k,l_0+\delta)$ maps to $(h,-k,l_0-\delta)$. Their phase errors have opposite sign on each ladder. Reflection can fail if transverse physics, form factors, polarization, gain or resolution differ. A second option is a justified leg-exchange symmetry of the spin state, dynamics and probes. The mixed correlation of an even and an odd operator then vanishes.

In the absence of such control, the intensity of a positive measurement is

$$
 I=A_o+A_e+C,\qquad |C|\le 2\gamma\sqrt{A_o A_e},\quad 0\le\gamma\le1.
$$

Here $A_o,A_e$ are the two diagonal intensities **including** their mixing coefficients. The bound for $\gamma=1$ is Cauchy–Schwarz in the positive spectral measure. It also follows for an integral of positive cells by Cauchy–Schwarz a second time. Every other source of signal, including an unobserved parity contribution entering a measured row, must be in those bounds or in additive nuisances. For each positive rational $\lambda$,

$$
 (1-\gamma\lambda)A_o+(1-\gamma/\lambda)A_e
 \le I\le
 (1+\gamma\lambda)A_o+(1+\gamma/\lambda)A_e.
$$

For a negative coefficient in a lower expression use the **high** response endpoint. For a positive coefficient use the low one. The upper expression uses high endpoints throughout. The routine `response_rows` in [spectra.py](../quantum_ruler/spectra.py) uses 19 rational slopes and keeps every inequality. Finite slopes can lose a discovery. They cannot reject the true signal on this account. A common additive offset enters each inequality after applying these bounds.

* The default `coherence_cap` is one. A smaller value must be accompanied by a nonempty `coherence_justification`. Any reduction is a physical assumption for the user to establish. It applies to every jointly mixed row. The allowance concerns the same-ladder cross term only.
* If only one parity enters a row the interference term vanishes. For signed combinations of the two channels, reduce the underlying positive observations first or supply a justified zero cap after independently bounding cross terms. A signed difference need not obey the positive-measure Cauchy bound. For direct scalar observables there need be no scattering amplitudes to mix.
* The relative test accepts a null endpoint of an observation to indicate a one-sided constraint. This differs from a null `even_tail_ratio_cap`, which means there is no finite even-tail guarantee. If the objective is unbounded below, the output instead includes a feasible adverse completion with nonpositive contrast. It does not assert that this completion is a physical quantum state.

The [fixed-total control](cut.md#a-total-ceiling-and-a-missing-fraction-have-different-meanings) addresses a second risk. Coherent cancellation can constrain the measured even line without constraining the unobserved even spectrum. The software can subtract a fixed upper bound on the total independently of the fitted visible mass.

## A separable control

[interference.json](../examples/interference.json) captures a counterexample to treating the diagonal coefficients alone as the response. Place independent dimers between $A_j$ and $B_{j-2}$. In one dimer let $u,v$ be pure spin states with Bloch vectors $(\sqrt{0.995},0,\pm\sqrt{0.005})$. Mix $|u,v\rangle$ and $|v,u\rangle$ equally and add white noise with probability $10^{-12}$. Every spin is in a product ensemble. The strictly positive density matrix is thermal for $H=-k_BT\log\rho$ at 1 K.

Measure the $z$ component at the nominal odd and even centers in [the proposed scan](experiments.md) with a common offset $(0.009,0,0.04844027304)$ in reciprocal lattice units. The rung phase changes by 0.018 cycles to the displayed precision. Translation by two sites cancels this change in the measured dimer amplitude. The separated signals above 0.516088 meV are 0.25125 and 0.24875 to within $10^{-9}$, with negligible even elastic remainder. The squared geometric leakage is about 0.00319434.

Falsely suppressing interference gives a **positive** contrast of about $9.59\times10^{-6}$. The [correct result](../reports/interference.json) is unresolved. [Regression tests](../tests/test_leakage.py) reconstruct the dimer eigenstates and thermal spectrum, check the interval calculation independently and require the control to remain unresolved. This is a test of inference under a permissive null. It is not a model of the DIMPY crystal.
