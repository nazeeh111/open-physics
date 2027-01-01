# Which pairs lose and regain entanglement?

A magnet contains two orthogonal sets of bonds. At zero field both can be strongly entangled, yet the density matrix obtained by erasing the orientation label can be separable. During a field sweep, one set can become separable and then recover. **An average over both orientations can conceal the whole sequence.**

[Field map](https://nazeeh111.github.io/quantum-ruler/#yb) · [Test the same bonds](https://nazeeh111.github.io/quantum-ruler/#revival) · [11-page proof by Nazeeh Abdul-Hadi](revival.pdf) · [LaTeX](../paper/revival.tex) · [arXiv source](../paper/arxiv/revival.tar.gz)

## What is predicted in Yb₂Be₂SiO₇?

[Brassington et al.](https://doi.org/10.1038/s41467-026-69258-7) measured magnetization, heat capacity and neutron spectra. Their two leading isolated-dimer fits differ in the assignment of exchange components. We used their printed parameters. The additional interactions that broaden a mode and change the heat capacity near a crossing are uncertain. No source spreadsheet or raw neutron data were used in this analysis.

Take the crystal axes $x=[110]$, $y=[\bar 1 10]$ and $z=[001]$. Apply a field along $x$. In fit 1 the switching bond is A, with exchanges $(0.19,-0.03,-0.19)$ meV and $g_x=1.64$. In fit 2 the switching bond is B, with the same exchanges and $g_x=1.71$. In each fit, the other orientation interchanges the first two exchanges. A and B follow the [stated assignment convention](../quantum_ruler/data/yb.json). Check the mapping to real displacements on a crystal.

| Temperature | Separable on A in fit 1 | Separable on B in fit 2 | Other orientation |
|---|---|---|---|
| 0.25 K | 1.8766–1.8798 T | 1.7998–1.8028 T | Entangled throughout |
| 0.40 K | 2.1163–2.1530 T | 2.0297–2.0649 T | Entangled throughout |
| 0.80 K | 2.7141–3.1547 T | 2.6030–3.0255 T | Entangled throughout |
| 1.20 K | 2.7630–4.4580 T | 2.6499–4.2755 T | Entangled throughout |

The table rounds entry and exit fields. At 0.4 K the switching interval starts over half a tesla above the ground-state crossing. The onset of separability is a property of a reduced state. It need not be a thermodynamic phase transition.

Two tests separate the assumptions behind this prediction.

* **Place the interval.** Across 1.19–1.21 K both fits give exactly one separable orientation from **3.25 to 4 T**. Both orientations are entangled at zero and at 6 T. Allow each exchange to move independently by 0.005 meV and the in-plane $g_x$ to range from 1.635 to 1.715. With additional trace distance at most 0.0001 per pair, the inner interval 3.4–3.8 T still works.
* **Allow the interval to move.** At 0.39–0.41 K, the switching orientation has a separable interval somewhere between 0 and 3.55 T even with an interacting environment under the following sufficient conditions. Use the same parameter box. Require a continuous real pair state in the fixed basis, full rank at the sign change, and equilibrium with omitted terms touching the tested pair of total spectral width at most 0.005 meV. The rest of the Hamiltonian may be arbitrary on the complement. The other orientation remains entangled.

These are deliberately chosen sensitivity budgets. Establishing them on a sample is open. The supplementary [independent check](../tools/check_revival.py) diagonalizes 22,428 nominal thermal matrices, checks each field bracket and tests 13,312 further matrices at corners of the sensitivity boxes. The proof for the full intervals uses monotonicity and [outward arithmetic](../quantum_ruler/dimer_bounds.py).

```sh
python3 -S -m quantum_ruler yb-pair --temperature .4 --field 2.13 --model 1 --sublattice A
python3 -S -m quantum_ruler yb-pair --temperature .4 --field 2.13 --model 2 --sublattice B
python3 -m tools.check_revival
```

The first answer is separable. The second is entangled. The last command needs NumPy. It reads [the atlas report](../reports/atlas.json) without importing the solver.

## What would discriminate the two assignments?

Use a single crystal at 0.4 K in zero field. Isolate the full equal-time magnetic $yy$ signal with polarized neutrons. For the trial geometry take A along $x$ with separation $d$. At room temperature the reported value is 3.239 Å. Recheck it at the measurement temperature. Compare $\mathbf Q_0=(\pi/d)\hat z$ with $\mathbf Q_\pi=(\pi/d)\hat x$, both near 0.970 Å⁻¹.

The $y$ component is transverse at both momenta. The $x$ bond changes phase by $\pi$ while the other bond keeps its phase. The self terms cancel after matching the response. In Pauli units per spin with equal orientation fractions, fit 1 predicts a difference of +2.4813 and fit 2 predicts −2.6810. A common positive scale leaves the sign unchanged.

[Try the two-momentum test](https://nazeeh111.github.io/quantum-ruler/#phase-pair) · [Example](../examples/phase-pair.json) · [Verifier](../quantum_ruler/phase_pair.py)

The `qr-phase-pair/1` input uses intervals for the first and second intensities, a positive relative gain on the second and a signed residual on the **difference**. Subtract the gain times the second reading and the residual from the first. Cover polarization leakage, form factors, absorption, unequal geometry, backgrounds, other displacements, elastic scattering and missing energy. The proposed trial has a corrected lower difference of 1.226. This sign would distinguish the two assignments subject to these assumptions. A classical product mixture can also have this sign.

## Count the same physical bonds

Resolve one orientation. Use local Pauli matrices $Z=x$, $Y=y$, $X=-z$ at both ends and throughout the sweep. The CLI field output uses lower-case **crystal** coordinates. The corresponding odd and even real coherences in the field basis are

$$
r_o=(\langle zz\rangle+\langle yy\rangle)/4,\qquad
r_e=(\langle zz\rangle-\langle yy\rangle)/4 .
$$

Obtain the four populations from both longitudinal means and the longitudinal product in the same observation. Use calibrated displacement-resolved moments or local measurements. The orientation contrast by itself is insufficient. The matched test only needs the odd coherence at the first field and the even coherence at the second. All bounds must apply simultaneously.

In [the 0.25 K trial](../examples/revival.json), the one-sided allowance on each population and real coherence is 0.001 before outward rounding. At 2.90 T very few pairs can have both spins reversed. That small population limits the amount of coherence a small subset can carry. A linear Bell test would require only 13.67% of the sample there. The population bound requires at least **76.57%**. Combining this with 97.17% at zero field forces at least **73.74%** of the same bonds to pass through separability with the path assumptions. The distinct trial for the second fit gives at least 73.63%. These are targets for future data.

| Input in `qr-revival/1` | What it must cover |
|---|---|
| `sample` and `basis` | The same physical pair labels and local product axes at every field |
| `field_T` and `temperature_K` | Two increasing field settings and the temperature describing the sweep |
| `start` and `end` | Four population caps in order 00, 01, 10, 11 and one lower bound on the real coherence at that end |
| `sampling_tv_upper` | Total variation distance between sampling measures, from 0 to 1. A value of 0.05 costs at most five percentage points |
| `regularity` in `path` | `continuous-full-rank`, `continuous` or `unspecified` for individual pair states |
| `eigenvalue_floor` | A lower bound $m$ on the minimum eigenvalue of **every pair** throughout. Use zero without a numerical bound |
| `cross_norm_upper`, `measured_y_abs_upper` | An upper limit on the length of $(\langle YX\rangle,\langle YZ\rangle)$ and one on $|\langle YI\rangle|$ throughout. A real state has both zero |
| `yy_slope_per_T_upper` | A Lipschitz bound on the individual $YY$ mean per tesla, or `null`. This concerns the full path |

The matched fraction is at least the sum of the two lower fractions minus one and minus sampling drift, clipped below at zero. The sign of $YY$ is opposite at the two ends for those pairs. Under real continuity a separable point must intervene. Full rank at the zero gives an interval, which can occur at different fields for different labels. With leakage, the tool may certify only an upper bound on negativity at a zero. With a possible jump even a zero can be skipped.

The code checks endpoint feasibility, common floor, and necessary slope and overlap constraints. It does not solve a joint inverse problem for all possible field histories. The conclusions are conditional on simultaneous feasibility. In particular, a full-rank spatial average is insufficient to guarantee full rank at each label. See [the proof](revival.pdf) for a path that retains entanglement by rotating the phase.

## What can one measured spin direction rule out?

[Interactive test](https://nazeeh111.github.io/quantum-ruler/#one-axis) · [Two-spin example](../examples/axis.json) · [Four-level region](../examples/blocks.json) · [Source](../quantum_ruler/column.py)

For `qr-axis/1` supply the Pauli mean $b$ on the measured spin, the three Pauli means $a$ on the remote spin, and their three products $c$ against the measured axis. The joint density matrix must have minimum eigenvalue at least $m$. Set $m=0$ when unknown. The largest compatible negativity is at most $n$ exactly when

$$
\left\|c-\frac{b a}{1-2m+2n}\right\|_2\le 2(m+n).
$$

Negativity is the magnitude of the negative partial-transpose eigenvalue, or zero if all are nonnegative. A separable completion with all unseen coherences zero exists for every feasible input. The upper bound tells when entanglement is impossible. In the trial, the attainable maximum lies between 0.015831239517 and 0.015831239518. The reported rank-one coherence violates a cap of 0.01. The test takes **exact conditional means**. Noisy estimates require bounds over a joint feasible set.

The `qr-blocks/1` contract allows a qubit against any finite region. Enter square Hermitian `plus` and `minus` blocks $P,Q$ in the same basis. Multiply each post-measurement state by its outcome probability first. Their traces sum to one. Each entry is an integer, a decimal or fraction string, or a pair of real and imaginary entries. The full state must dominate $I_2\otimes H$ with `floor_block` $H$. The test applies after adding $I_2\otimes L$ with `added_block` $L$. Use all-zero blocks if appropriate.

Every completion is separable after addition if and only if
$(Q+L)\otimes(P+L)-(P-H)\otimes(Q-H)$ is positive semidefinite. The code first tries a lower-dimensional rescaling test. At unresolved boundaries it uses the equivalent exact tensor test. On failure, the report supplies two vectors $u,v$ and the positive normalizer squared $N$. Set the upper-right block to $(P-H)u v^\dagger(Q-H)/\sqrt N$. The reported negative minor proves that the completed state is entangled even after addition.

```sh
python3 -S -m quantum_ruler verify examples/axis.json reports/axis.json
python3 -S -m quantum_ruler verify examples/blocks.json reports/blocks.json
python3 -S -m quantum_ruler verify examples/revival.json reports/revival.json
python3 -S -m quantum_ruler verify examples/phase-pair.json reports/phase-pair.json
```

The underlying results use [block Toeplitz separability](https://arxiv.org/abs/quant-ph/0204159), [the two-qubit PPT criterion](https://arxiv.org/abs/quant-ph/9605038), [the real two-spin correlation](https://arxiv.org/abs/quant-ph/0009063) and the [earlier thermal reentry literature](https://doi.org/10.1103/PhysRevA.69.052306). The [preprint](revival.pdf) distinguishes these results from the completion, robustness and matching arguments.
