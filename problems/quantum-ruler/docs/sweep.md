# A spatial entanglement test from a field sweep

A differential magnetometer can measure an energy-weighted integral. The absolute pickup gain cancels. A single trace can test multiple fields. In equilibrium the high field need not saturate the sample. A separate route works for a nonequilibrium pulse with an energy or bath bound.

**The archive verdict for DIMPY remains open.** We obtained scan conditions and exchange calibrations, without a numerical pickup record carrying the required uncertainty and thermal information. [The example](../examples/sweep.json) is a prospective test of the reduction. Its results are deliberately separated from the published values.

## What an experiment needs to beat

Let $B$ denote the field coordinate in tesla and $H$ its maximum. Put $P=2\langle S^z\rangle$ per spin, $\kappa=g\mu_B$ and $B_*=(2+r)J/\kappa$. Here $J$ is the leg exchange in meV and $r$ the rung-to-leg ratio. $B_*$ is the saturation field of the ideal bipartite model, since the one-flip band closes there and the occupation bound below precludes a lower state above it. It is an exchange scale even when the physical saturation field changes.

Consider the weighted mean field of the response,

$$
C_b=\frac{\int_b^H B\,dP}{\int_0^H dP}.
$$

At zero field it is the center of the pickup signal. At another target field $b$ the numerator uses only the higher-field part. The denominator remains the full change. One may replace $dP$ in both integrals by a corrected pickup with the same unknown positive gain. Bounds must cover pickup offsets, phase lag, field calibration, incomplete bins, magnetic impurities, field-dependent non-spin backgrounds and pickup saturation.

For an isotherm starting at $P(0)=0$ set $\xi=C_b/B_*$. In a dynamic sweep with independently known lower bound $\Delta P_{\rm lo}$ on the full polarization change, use $\xi=C_b\Delta P_{\rm lo}/B_*$ when $C_b\ge0$. Use a lower bound on the numerator and an upper bound on $B_*$. The table gives **strict sufficient thresholds** for $\xi$ in the isotropic model with no extra energy loss. The first column covers the null of arbitrary entanglement inside each leg and arbitrary classical correlations. A complete rung means its two sites occur in the same pure product factor. A run of complete rungs in this table requires a single factor covering the whole rectangle.

| Temperature cap | Force a shared rung | Force 10 consecutive complete rungs | Force 32 |
|---|---:|---:|---:|
| Direct energy budget, zero entropy charge | 0.61248192 | 0.62757727 | 0.63300178 |
| 0.070 K | 0.61308630 | 0.62793939 | 0.63325395 |
| 0.480 K | 0.61662625 | 0.63006040 | 0.63473099 |
| 1.500 K | 0.62543295 | 0.63533706 | 0.63840555 |

For finite ladders use only lengths up to the circumference. These are global ensemble statements, with weight averaged over starting positions. Tracing out the rest may destroy the entanglement. An unresolved answer at higher field leaves the physical state undecided. Claims apply separately at each field. They cannot track the identity of a particular factor through the sweep.

### What is known for DIMPY

[Jeong et al., Fig. 1(a,b), pp. 2–3](https://arxiv.org/pdf/1604.05252#page=2) report a compensated-coil measurement along $a$ at 1.5 K, pulsed up to 52 T with typical 30 ms rise and 120 ms fall. They estimate $H_{c2}=30(1)$ T. They also discuss [White et al.](https://doi.org/10.1103/PhysRevB.81.052407) along $b$, up to 40 T, including a 480 mK trace. Do not combine the axes, replace measured points with a theory curve or treat pulse temperature as an isotherm without validation.

For an $a$-axis design, [Glazkov et al., Sec. V A](https://arxiv.org/pdf/1507.02503#page=6) report an electron spin resonance value $g_a=2.130(5)$ and discuss a magnetization fit using 2.17. Applying those alternatives to [the printed exchange ranges](https://arxiv.org/pdf/1306.1671#page=2) and the [Bohr magneton](https://physics.nist.gov/cgi-bin/cuu/Value?mubev%7Ccategory=elecmag_in) gives the following sensitivity. These are hypothetical simultaneous boxes.

| Assumed $g_a$ | Exchange field in T | Ideal 1.5 K isothermal $C_0$ must exceed | Including 0.026 meV leg DM and 0.0045 meV/spin debit |
|---|---:|---:|---:|
| 2.125–2.135 | 28.4830340–30.8939636 | 19.3221028 T | 19.4712023 T |
| 2.17 fixed | 28.0236302–30.2533054 | 18.9214141 T | 19.0674216 T |

The approximately 0.40 T separation is material to the decision. A future run should calibrate the exchange field on the same specimen and orientation. The reported critical field alone neither supplies $C_0$ nor justifies using 30 T as a hard ceiling.

## Derivation

Use periodic spin-half ladders of even length at least 16 or the periodic bulk limit. The physical spin Hamiltonian is

$$
K(B)=J(H_r+V)+W-\kappa B\sum_i S_i^z .
$$

$H_r$ is the [dimensionless ladder operator](geometry.md), with $J\ge1.36$ meV and $20/37\le r\le21/34$. $V$ allows collinear Dzyaloshinskii–Moriya (DM) interactions on leg bonds, of magnitude at most $d$ in units of $J$. On each ladder the DM axis is common. It can be oblique to the field. $W$ contains other terms. The exchange and Zeeman generators are fixed. A field-dependent effective Hamiltonian would require additional work accounting. The entropy $s$ below is in nats per spin. Write $u$ for the expectation of $H_r$ per spin, $v$ for that of $V$ and $e_p=(2+r)/8$ for the ideal polarized energy per spin in units of $J$.

The common endpoint result will have the form

$$
u+v \le e_p-(2+r)\xi/2+\eta+\theta s+\chi .
$$

Use $\eta=\text{debit}/1.36$ and $\theta=0.086174\,T_{\max}/1.36$ as upper bounds, where debit is in meV per spin. The charge $\chi$ is zero in equilibrium and at most $d^2/4$ dynamically. The conversion uses the [Boltzmann constant](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf).

### An isotherm

In `equilibrium` mode the magnetization is the derivative of the same spin free energy, $F'(B)=-\kappa P(B)/2$. Use the fully polarized trial at $H$. The DM expectation of that trial vanishes. Bound the difference between its $W$ expectation and the actual $W$ expectation at $b$ by the debit. Integration by parts gives

$$
u+v-\frac{k_BT}J s\le e_p+\eta-
 \frac{\kappa}{2J}\left[H(1-P(H))+\int_b^H B\,dP\right].
$$

Concavity of the free energy gives a monotone $P$. Since $0\le P(H)\le1$ and $P(0)=0$, the bracket equals $H(1-P(H))+C_bP(H)\ge C_b$. This uses measured **shape** even if the upper point is partly polarized. Use a consistent one-sided endpoint choice at a jump and assign its mass to exactly one bin. Otherwise resolve the transition or enclose both choices.

### Actual pulsed trajectories

Keep each segment in acquisition order and identify targets by their time indices. For computing a moment, orient the actual trajectory from the low-field endpoint to the high-field endpoint. On a descending pulse this reverses time and swaps the two signs of the pickup. The integral from $b$ to $H$ now means the **trajectory segment** between the chosen visit to $b$ and the high-field endpoint. Define $Q$ as energy transferred to the spin system other than the explicitly counted Zeeman work, per spin, positive inward. For the actual passage from $H$ down to $b$, the first law gives

$$
U_0(b)=U_0(H)-\frac{\kappa}2\int_b^H B\,dP+Q,
$$

where $U_0$ is the energy of the field-independent Hamiltonian in the evolving state. For an upward passage use $-Q$ for the passage from $b$ to $H$. This follows directly by differentiating $U_0-\kappa BP/2$ and accounting for the applied work $-\kappa P\,dB/2$. No return to equilibrium or reversibility is assumed. If the field reverses direction, start a new segment at the turning point. The field may cross a target more than once. Sorting a dynamic trajectory by field generally gives the wrong integral.

Any high-field state has ideal energy at most $e_p$. With the DM term, the maximum eigenvalue of a dimensionless leg bond is at most $1/4+(\sqrt{1+d^2}-1)/2\le1/4+d^2/4$. There is one leg bond per spin. Thus $\chi=d^2/4$ suffices. For negative or unconstrained-sign work the same spectral bound can instead be applied directly at the target, justifying the zero floor on the effective work used by the code.

* `bounded-heat-down` and `bounded-heat-up` require the debit to cover the relevant signed heat, any additional work and the change in $W$ for **each** reported target-to-top interval. Use zero temperature charge. This convention can describe a warm isolated state.
* `bath-down` starts at $H$ with a product of the spins and a thermal bath of temperature at most the stated cap. Assume unitary joint evolution, a fixed bath Hamiltonian and no uncounted interaction or control energy. The Gibbs variational principle on the bath gives $Q\le-k_BT_{\rm bath}\Delta s_{\rm bath}$. Entropy conservation and subadditivity give $-\Delta s_{\rm bath}\le\Delta s\le s(b)$. This gives only the heat bound. Also include $W(H)-W(b)$ in the debit at every target, meaning the difference of expectations of the field-independent omitted Hamiltonian. Account for all non-bath terms. The final spin temperature may be unknown. Initial correlations, coupling energy or extra work require an independent debit or a different mode.

The full change in $P$ over the same branch must be lower-bounded independently in these dynamic modes. A relative pickup trace alone cannot prove how much polarization changed.

### From work to shape

For every tabulated dimensionless inverse temperature $\beta$, use $s\le p_\beta(r)+\beta u$ from [the pressure proof](thermal.md). Let $b_0(r)$ be the certified ideal ground floor. If $d>0$, the [DM comparison](thermal.md#departures-from-the-ideal-model) gives $u+zv\ge b_0-0.177z^2d^2$ for $z>1$. Combining with the common endpoint result gives

$$
\delta=u-b_0\le
\frac{(2+r)(1/8-\xi/2)+\eta+\chi-b_0+
\theta(p_\beta+\beta b_0)+0.177zd^2}{1-\theta\beta-1/z}.
$$

Use only positive denominators. Omit both $z$ terms for $d=0$. The right side is affine in $r$ after replacing pressure and ground quantities by certified chords. Maximize at the two endpoints before minimizing over the pressure and DM comparison choices. A negative upper bound indicates incompatible assumptions. Otherwise use the [shape theorem](geometry.md) with this uniform excess.

For one shared rung require $\delta<G$, where $G$ is the minimum certified split-rung cost. For $h>1$ use $\delta<[1/G+\max(8,h-1)/w]^{-1}$ with $w$ the minimum guaranteed boundary charge from that proof. The `sweep-target` command solves these strict inequalities for $\xi$. Equality alone never certifies another column.

## Unknown pickups and missing bins

The [equilibrium input](../examples/sweep.json) supplies a contiguous partition of the full measured field range. In each bin bound positive and negative variations separately in any one common pickup unit. If a sign is absent use `[0,0]`. An unmeasured gap needs bounds on **both** variations that it could hide. A net increment does not control a sign-changing signal. Under equilibrium the true negative variation is zero. Noise belongs in the uncertainty bounds on the true response.

For either sign, optionally bound its mass-weighted mean field within its bin. Omitting the mean allows the full bin. In equilibrium list target bin boundaries in `target_fields_T`. Attribute jumps consistently to the branch, using bins $(B_i,B_{i+1}]$ and the state after the jump when ordered by increasing field. If the actual step is unresolved, do not report that boundary as a target without widening the inputs appropriately.

For a [dynamic trace](../examples/pulse.json) supply `path_T`, the ordered field endpoints in time, and `target_steps`, sorted distinct zero-based endpoint indices. Omit `target_fields_T`. Each consecutive pair specifies one monotone segment, or a hold. Its `field_T` range is the ordered pair of minimum and maximum fields. Bound signed increments and their optional means in **actual time order**. The entire path must start and end at zero and its maximum in the order specified by the mode. Divide every unresolved reversal into segments first. Bounds on measurement and field calibration must be simultaneous for the time-local integrals in use.

There is an extra dynamic compatibility check. Orient the segments from the zero endpoint toward the high endpoint. Set every net increment to its upper bound $h_i$, the positive upper mass minus the negative lower mass. Let $S_j$ be the cumulative sums starting at zero and $D$ the total. Necessarily $\Delta P_{\rm lo}(\max S_j-\min S_j)\le2D$. Indeed for any ordered edge pair the two inequalities $\pm\Delta P_{\rm lo}(S_j-S_k)-2D\le0$ are nonincreasing in every signed increment, since $\Delta P_{\rm lo}\le2$. The upper vector is thus the most permissive for every inequality at once. This test is also sufficient for endpoint polarizations alone. Scale by $\Delta P_{\rm lo}/D$ and choose an offset inside $[-1,1]$.

For each nonconstant oriented segment $u\to v$ the mean of the cumulative signal over field is the preceding sum plus $\sum_\sigma x_\sigma(v-\bar B_\sigma)/(v-u)$ by integration by parts. Here $x_\sigma$ are signed contributions to the increment. Bound this mean with its two signed upper increments and allowed mean fields. The coefficients lie in $[0,1]$, so the same monotonicity applies to differences between any two cumulative or averaged values. Include the lower ends of these means when testing the maximum required value, and their upper ends when testing the minimum. This remains only a necessary screen for a physical trajectory.

With signed masses $x_i\in[l_i,h_i]$, the denominator has guaranteed positive lower bound $\sum l_i$. The lower numerator coefficient $c_i$ is zero outside the target-to-high segment and otherwise the lowest field allowed for a positive mass or the highest for a negative one. The sharp lower ratio over this rectangular uncertainty model is the root $z$ of

$$\sum_i\min((c_i-z)l_i,(c_i-z)h_i)=0.$$

This function is strictly decreasing. Start with every $l_i$ and switch to $h_i$ at successive ordered breakpoints $c_i$. The implementation verifies the zero residual with exact fractions. The upper bound follows by negating the numerator with the opposite field choices. No fitted curve or stochastic covariance assumption enters.

### A control with three visits to 20 T

In [the pulse control](../examples/pulse.json), rotate all spins together so the state stays a product. Full polarization along the varying common axis keeps ideal exchange at its maximum. Start with longitudinal $P=-1$, increase by 1 at 10 T and 0.89 at 21 T, reverse to 19.9 T and decrease by 0.95, then go to 40 T. The three visits to 20 T have unnormalized target-to-top integrals $-0.215,-18.905,0$ T. From each visit the required signed non-Zeeman debit is nonpositive. The checker correctly leaves all three open. Selecting increments solely by $B>20$ would keep only $21\times0.89$ T. Dividing by a 30 T exchange scale would give the spurious value 0.623 and a false exclusion.

## Optional high-field calibration

For a **bulk isotherm** with $H$ above a prior cap $B_0$ on $B_*$, the tail of the same scan can independently tighten that cap. This mode needs the debit to cover the **entire spectral width per spin** of $W$. Shift $W$ to have minimum zero. All quantities in this calculation are per spin. Use $L=2+20/37$ and $\Delta=L(H/B_0-1)>0$.

Let $p=(1-P(H))/2$ be the down-spin density. The singlet projector on a bond is bounded by the sum of down-spin occupations on it. Relative to the polarized state at $H$, ideal energy thus costs at least $\Delta p$ in leg units. The absolute DM expectation per spin is at most $d\sqrt{2p}$. Indeed a unit DM operator on one bond has spectral width one and zero expectation in the polarized state. Use trace distance to that state, then average the square-root bound on the probability of at least one down spin. Thus the energy cost including DM is at least $(\Delta-c)p-d^2/(2c)$ for $0<c<\Delta$. For zero DM omit $c$ and its penalty.

Entropy is at most the binary entropy of $p$, hence $s\le ap+e^{-a}$. Comparing to the polarized trial gives

$$
p\le\bar p=\min\left(\frac12,\frac{\eta+d^2/(2c)+\theta e^{-a}}{\Delta-c-\theta a}\right)
$$

for positive denominators. Also $F(H)/J\ge e_p-\kappa H/(2J)-e$ with $e=d^2/(2c)+\theta\exp[-(\Delta-c)/\theta]$. Minimize these two bounds independently over allowed choices. At zero temperature use zero entropy terms.

At any field $B<H$ the pickup determines the upper bound $A$ on $\int_B^H(1-P(t)/P(H))\,dt/2$ by applying the same ratio algorithm to $(t-B)_+/2$ against the normalized differential pickup. Then

$$
\int_B^H (1-P(t))\,dt/2 \le A+(H-B-2A)\bar p=:D_B.
$$

For an upper comparison at $B$, keep the polarized rung and the singlet rung as two local levels. A singlet is a mobile down spin. In this subspace the horizontal exchanges on neighboring rungs give the diagonal $(1-n_i)(1-n_{i+1})/2$ and a hop of amplitude $1/2$ in leg units, as follows from the two possible spin transfers. A singlet lowers the vertical energy by $r$. Take the hard-core hopping state obtained from an occupied free-fermion band centered at momentum $\pi$, with density $\rho$ per rung and $\nu=\rho/2$ per spin. On an open chain the nearest-neighbor hop has the same matrix elements as in ordered fermion coordinates. One closing link costs vanishing energy per spin. Equivalently use odd particle numbers on periodic rings approaching the desired density.

In the bulk, integrating $e^{ik}$ across the occupied band gives nearest-neighbor one-particle matrix element $-s_\rho=-\sin(\pi\rho)/\pi$. The two-site occupation determinant is $\rho^2-s_\rho^2$. A real fixed-magnetization trial has zero DM expectation. The trial's exchange shift from polarization is therefore

$$
-(2+r)\nu+f(\rho),\qquad
f(\rho)=[\rho-s_\rho+(\rho^2-s_\rho^2)/2]/2 .
$$

Use $s_\rho\ge\rho-5\rho^3/3$ from $\pi^2<10$ for the tested $0<\rho\le1/2$. Compare this upper free energy at $B$ with the lower bound at $H$ integrated back to $B$. Moving terms and using $2+r\ge L$ gives

$$
B_*\le \frac{B\nu+D_B}{\nu-[f(\rho)+\eta+e]/L}
$$

when the denominator is positive. Every tested field and density is sufficient individually. The code reports the active one, rounds the improvement upward and keeps the prior when no comparison improves it. Maximizing over measurement bands before choosing tests preserves simultaneous deterministic validity.

## A reproducible design case

The synthetic 0.48 K isotherm has $C_0\ge18.97620$ T, $B_*\le30.05$ T and a debit of 0.002 meV per spin. The certified lengths at 0, 3 and 6 T are 10, 9 and 1 rungs. The test is open at 9 T. Removing the within-bin means makes even the zero-field test open. With zero debit and a weaker 31 T cap, the high-field calibration reduces the cap to 30.437886 T, enough to restore a shared rung at zero field. Adding 0.002 meV per spin and 0.026 meV of leg DM prevents that refinement.

```sh
python3 -S -m quantum_ruler analyze examples/sweep.json
python3 -S -m quantum_ruler verify examples/sweep.json reports/sweep.json
python3 -S -m quantum_ruler analyze examples/pulse.json
python3 -S -m quantum_ruler sweep-target --temperature 0.48 --rungs 10
python3 -S -m quantum_ruler sweep-target --temperature 0.48 --debit .0045 --dm .026
```

For a decisive measurement retain the pickup, field-time record, separate up and down branches, empty-coil and impurity corrections, an axis-resolved exchange calibration and a simultaneous energy budget. Storing integrated positive and negative masses **and their first moments** protects the test against subsequent coarsening. The raw counts or voltages are not required to be positive.
