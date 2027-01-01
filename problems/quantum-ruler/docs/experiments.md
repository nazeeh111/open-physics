# A decisive DIMPY experiment

For the two orthogonal dimer orientations in Yb₂Be₂SiO₇, use the [two-momentum sign measurement](revival.md#what-would-discriminate-the-two-assignments) and the separate [matched-bond test](revival.md#count-the-same-physical-bonds). The sign experiment selects between exchange assignments. The second test needs more observables and a fixed product frame.

The primary target is a falsification of *all* mixtures of states factoring across legs, including states in which each leg is an arbitrarily entangled many-body system. The secondary target is length. A new first pass could use the original event data if calibrations survive. This is a proposed protocol, with no beam time or sample assumed.

## If the channel gains differ

The [spectral shape test](plateau.md#two-spectral-shapes-for-dimpy) uses the low-to-retained ratio within each channel. It needs a weighted first-moment upper bound tied to the leg interaction. Under that extra assumption, all unobserved high weight can be left free. The true low and elastic contributions must be bounded separately. [Try the thresholds](https://nazeeh111.github.io/quantum-ruler/#shapes).

## First route · relative channel contrast

Choose a nonnegative matched momentum kernel around the antiferromagnetic leg wavevector. Use an identical spin component, or the same nonnegative component weights, for both channels. In a general kernel include both sine and cosine spatial quadratures. Apply the [sum versus difference inequality](spectroscopy.md) to each and add. Let $O$ be the odd symmetrized mass at true absolute energies at least $E_*$, $V$ the measured even symmetrized mass, and let the entire unobserved even contribution be at most $tV$. In particular $V(1+t)$ must upper-bound all **elastic and quasielastic** even intensity as well as high energies. Then independence of the two legs requires

$$
 O\,\tanh^2\left(\frac{E_*}{2k_BT_{\max}}\right)\le (1+t)V.
$$

The inequality is homogeneous. The two channels may share one unknown positive scale. It is safe to omit odd signal. Omitting even signal without an upper bound can create a false discovery. Use the same spin-only thermal and response hypotheses as the spectroscopy guide. Failure to identify a common scale, to separate channels or to bound the even remainder leaves this test open.

For a proposed $E_*=0.25$ meV and an unobserved even allowance equal to 20% of the seen even weight, the measured **lower** ratio must strictly exceed the following rounded-up targets.

| Upper temperature | Required odd / seen-even ratio |
|---:|---:|
| 70 mK | 1.20001 |
| 0.50 K | 1.21459 |
| 1.50 K | 2.14821 |
| 2.50 K | 4.39002 |
| 4.00 K | 9.93533 |

The 20% is a design tolerance. Above-threshold ratios are sufficient. Below threshold the experiment may remain underpowered.

### Where to measure

Use reciprocal lattice units $(h,k,l)$. The reported rung vectors are $(0.423,\pm0.256,0.293)$ in fractional coordinates. With the [two-ladder structure factors](https://arxiv.org/abs/1306.1671) and negligible coherent cross-scattering between inequivalent ladders, $k=0$ gives identical phases. At $h=0.5$ choose nominal centers

| Target | $(h,k,l)$ | Rung phase |
|---|---|---|
| Odd rich | $(0.5,0,0.98464)$ | $\pi$ |
| Even rich | $(0.5,0,-0.72184)$ | $0$ |

More generally $l=(m+1/2-0.423h)/0.293$ or $(m-0.423h)/0.293$ for integer $m$. Check the orientation matrix, accessible scattering angles and cryomagnet shadowing for the actual instrument. A common polarization perpendicular to this scattering plane is a useful matched component at zero field. If transverse correlations are appreciable, these two zones do not by themselves constitute a matched pair. Resolve the transverse dependence or include an upper bound on the unwanted coherent term.

A geometric box with half-widths $(0.025,0.05,0.05)$ around the unrounded centers has maximum phase error in cycles of $0.038025$. The squared wrong-channel amplitude is at most $\sin^2(\pi\,0.038025)<0.0143$ for either ladder. This number alone is insufficient. Odd and even amplitudes on the **same** ladder can interfere at first order in the phase error. Use calibrated phase-reflected pairs within each cell, show that symmetry forbids the cross term or retain the [full coherence allowance](interference.md). The simulated relative example assumes a matched phase reflection. Its response bounds cannot be inferred from geometry alone. This geometric calculation excludes resolution tails, mosaic spread, rotation errors, multiple scattering, polarization and form factors. Expand response intervals using measured resolution and nuisance bounds. Never treat a nominal bin edge as a true energy cutoff.

1. Take matching monitor and vanadium references, sample-out scans, direct measurements of the elastic resolution and repeated scans with the two channels interleaved. Keep event data, incident energies, geometry, detector masks and raw foreground and background counts. Use the same temperature history for both channels.
2. Reduce in small common $h,E$ cells before combining. Bound relative gain, absorption through the actual crystal shape, polarization transfer, magnetic form factor, detector efficiency and the parity mixing coefficients. Test equivalent zones and reverse the bank assignments to expose a channel-dependent bias.
3. Cover the low-energy blind region with a second resolution setting. Retain an upper bound on even magnetic elastic weight from polarization analysis or a conservative full residual. Measure a wider energy range and use an independently calibrated sum-rule upper bound for the remaining even tail. A model extrapolation of the missing tail changes the evidence class.
4. Use 0.07, 0.10 and 1.50 K at zero field to link the archival settings. Add field points across the gap closure near 2.6 T after recalibrating component mixing and allowing elastic magnetization. Predeclare the family of windows and total error rate. Use holdout counts for an adaptively selected window or a simultaneous confidence set covering the search. Publish inconclusive settings.

### Extending the test to a count

A stronger [two-sided test](cut.md) asks whether each global factor could visit at most one or two sites of the other leg. It uses either an absolute scale or a complete upper bound on the average intensity over one reciprocal period. The one-component, two-component and three-component thresholds differ. The [interactive test](https://nazeeh111.github.io/quantum-ruler/#both-sides) includes a simulated control where single-site, pair and triple measurements all have a common fully separable explanation.

### Relative file contract

An actual tail ratio is a pointwise constraint in a joint fit. For every possible seen even mass $v$ the missing mass must be at most $tv$. If an experiment bounds only the total at $U$, use `even_tail_ratio_cap: null` and `even_total_upper` with this fixed value in the input. See the [coherent two-spin counterexample](cut.md#a-total-ceiling-and-a-missing-fraction-have-different-meanings).

[relative.json](../examples/relative.json) uses two unknown nonnegative masses $(O,V)$ in common symmetrized units. Set each response interval to the extrema for those entire masses. Subdivide outside the program or use the full response model when the kernel varies. Other contributions must be included in the uncertainty intervals. One endpoint of the observed interval can be null for a one-sided limit. The program minimizes the signed contrast over the response relaxation. When the signed objective is unbounded below the program verifies a nonpositive completion instead. A null tail cap in JSON requests a consistency check only. The example returns a lower contrast above 59.60 in its arbitrary units. Its numbers are a design demonstration.

## Second route · energy and length

With an absolute scale, measure the full static trace over a reciprocal period. Upper-bound the mean leg and rung dot products jointly. For any chosen $r$ in the supported interval, an upper bound on the leg dot product plus $r/2$ times the rung dot product is sufficient. This **linear statistic** does not depend on the sample having those exchange constants. The [static weighted sum](static.md) implements this measurement with nonnegative weights. Enter `periodic_columns` to enable this inference in a spectral file. When this is impractical, the [first-moment identity](pole.md) trades model assumptions for fewer measurements.

Under that identity the first moment of the odd mode at $\pi$ must **strictly exceed** 0.9115610 meV per spin component to exclude independent chains using the full exchange box. At a known leg and rung exchange of 1.42 and 0.82 meV, respectively, the threshold is 0.8756387 meV. For the full box, exceeding 0.9530411 meV suffices for a rectangle longer than eight rungs, and 0.9685595 meV for one longer than 32. The threshold is computed at all exchange-box corners. The chain case uses $-4J_{\rm leg}c(r)/3$. For a rectangle longer than $d$ replace $c$ with $b+[1/g+\max(8,d)/w]^{-1}$, where $g$ and $w$ are common lower bounds on the two costs in [the theorem](geometry.md). Multiplication by $J_{\rm leg}$ makes each expression affine in the two exchanges. A finite-width momentum kernel requires a controlled extrapolation or an integrated first-moment calculation. A scattered count must not be assigned to a single exact wavevector.

Plan the 100 mK run to separate the sharp peak from the remaining moment at $q=0,\pi$. A measured upper bound on the peak moment ratio below the physical lower bound tests missing weight without a common absolute gain. A change of roughly 6.34% in the sensitivity cap already removes the stated guarantee. Use relative calibration well below that level and publish the observed intervals.

## Counting, backgrounds and a control with no entangled rung pairs

The [control](../examples/contrast.json) is a thermal array of independent four-spin plaquettes. Its nondegenerate ground vector has amplitudes proportional to $(1,-\sqrt3/12)$ on the product of two leg singlets and the two leg triplets coupled to total spin zero. Choose the phase for positive off-diagonal rung exchange. The Hamiltonian is $0.5\text{ meV}\,(I-|\psi\rangle\langle\psi|)$ on each plaquette. At 0.30 K the density matrix is a mixture of this projector and the identity. The ground-state dot products across the two legs are $-13/98$ on rungs and $11/98$ on short diagonals. Other cross-plaquette pairs are uncorrelated. Every reduced cross-leg pair is separable by rotation invariance, yet the response excludes the independent-leg state class. The tests compute all four cross-leg partial transposes explicitly.

[counts.json](../examples/counts.json) illustrates the same idea with artificial count targets. Its 1% family risk covers the four Poisson variables in this control. For a count $Y$ with mean $m$, Chernoff bounds give
$$m-\sqrt{2mt}\le Y\le m+\sqrt{2mt}+t$$
outside a set of probability at most $2e^{-t}$. These follow from the Poisson moment generating function $\exp(m(e^s-1))$ by exponential Markov bounds. For the lower tail use the quadratic bound for $e^{-s}$, and for the upper tail $e^s-1-s\le s^2/[2(1-s/3)]$ for $0<s<3$. The inverse envelope
$$\max(0,Y-\lceil\sqrt{2Yt}\rceil-t)\le m\le Y+\lceil\sqrt{2Yt}\rceil+2t$$
is conservative. Choose an integer $t$ with $2M e^{-t}\le\alpha$ for $M$ foreground and background variables using a finite exponential series. Independence between rows is unnecessary for this union bound. Marginal Poisson behavior must be justified. Overdispersion, uncertain monitor counts, leakage from other bins and the choice of background demand additional coverage. No confidence level automatically applies to the fitted materials.

For each row the normalized measurement is the foreground mean minus a nonnegative exposure ratio times the background mean, divided by a positive counts-per-unit interval. The code takes all interval corners. At the stated counts the common-factor lower bound exceeds 7.72%. A second calculation treats those counts as planned Poisson means. On the 99% simultaneous count event, the union of possible reported intervals still gives at least 4.31%. The inverse endpoints are monotone over those positive count ranges, so evaluating the foreground and background extremes suffices. This planning statement is conditional on those means and nuisance assumptions. It is not a power estimate for a particular neutron facility.

[Planning table](../reports/experiment.json) · [Reproduce the calculations](../tools/experiment.py)
