# What the nitrogen fixes in a diamond register

Three preparations were reported in the same diamond. The five-qubit one has the best lower overlap of these three, but only **four** nuclei. Four points could make a flat sheet or a tetrahedron. Which possibilities survive the measured frequencies?

**All allowed four-site placements are tetrahedra under both principal error models.** In the wider model the minimum thickness is only 0.00104790 nm, close to a picometre. A stronger result concerns the seven-qubit preparation. Its six nuclei must span at least 1.56115811 nm and occupy a slab at least 0.35445582 nm thick. Even a variant allowing one arbitrarily wrong coupling still rules out a common plane for the five carbon sites. These are conditional deductions about a controlled register at 3.7 K. No equilibrium phase or three-dimensional electronic wave function is inferred.

[Measurements](../quantum_ruler/data/isotope.json) · [All retained placements](../quantum_ruler/data/isotope_proof.json) · [Predictions with data removed](../quantum_ruler/data/withheld.json) · [Spin and field test](gradient.md)

## First join labels, then join claims

[Bradley et al.](https://doi.org/10.1103/PhysRevX.9.031045) demonstrated entanglement on the register. [Abobeih et al.](https://doi.org/10.1038/s41586-019-1834-7) reconstructed a spin cluster and determined the nitrogen and vacancy locations. The question here is which spatial statements about **particular prepared states** survive every configuration in a declared uncertainty set, including configurations far from the published best fit.

Use the [two-frequency label match](register.md) and the identification of the intrinsic nitrogen in this same defect. The ordered preparations in [Fig. 7 and Table S8](https://arxiv.org/pdf/1905.02094v2) start with an electron. They then include successive nuclei in this order.

| Register name | C5 | C2 | C6 | ¹⁴N | C1 | C3 |
|---|---:|---:|---:|---:|---:|---:|
| Imaging label | 19 | 18 | 6 | 28 | 9 | 12 |
| First included at qubit number | 2 | 3 | 4 | 5 | 6 | 7 |

Here 28 is our name for the intrinsic nitrogen, printed as N by the authors. Directions and distances below use nuclear centers alone. No point is assigned to the electronic qubit. The labels must be correct and the state and imaging experiments must concern the same microscopic sites. In particular, retain the [caution about carbon 19](register.md) and check the identity by independent spectroscopy before a repeat. A site swap, a spin reassignment or common reference error can corrupt many edges at once.

The state hypothesis is a common reduced register density operator for each size, in calibrated two-level encodings, with leakage, selection, drift, label and readout effects covered. The nitrogen is physically a spin one. A two-level model needs validation. Take the outer hull of the printed fidelity estimates widened by twice each printed error plus 0.01 in absolute overlap. This preserves the mismatch between the two published five- and seven-qubit values. For a GHZ target the squared overlap of any product across any nontrivial split is at most one half. This follows from its two equal Schmidt coefficients on that split. Linearity then forces at least $2g-1$ weight on genuinely entangled vectors in **every** pure-state ensemble if the overlap is at least $g>1/2$.

| Qubits | Nuclear points | Assumed overlap floor | Genuine weight floor | Main width / diameter, nm | Wide width / diameter, nm |
|---|---:|---:|---:|---:|---:|
| 5 | 4 | 0.782 | 56.4% | 0.01604128 / 1.28501847 | 0.00104790 / 1.28501847 |
| 6 | 5 | 0.671 | 34.2% | 0.23602382 / 1.28501847 | 0.11133187 / 1.28501847 |
| 7 | 6 | 0.569 | 13.8% | 0.57764263 / 1.69758299 | 0.35445582 / 1.56115811 |

The overlap and spatial conditions must hold jointly. Every genuinely entangled vector on the prepared register involves all its sites. The thickness is the minimum distance between two parallel supporting planes, optimized over all normals and all feasible positions. The diameter is the greatest pair separation, minimized independently. No single pair is asserted to attain that bound in all arrangements. Discarding the electron or several helpers may erase the entanglement entirely. Changing register size changes the preparation.

**What do the printed numbers establish without calibration?** Assign the 28 sites in order to $(2i,-2i,0)$ for $0\le i\le27$, with nitrogen last. These are distinct lattice points on one line with the vacancy free. With unrestricted additive shifts, take each shift equal to the difference between its printed center and the ideal magnitude. All printed centers are then reproduced. The finite shift bounds below exclude this placement. Even perfectly trusted couplings supply no prepared-state witness by themselves. Conversely a trusted overlap can establish genuine weight on labeled qubits while leaving their geometry undetermined.

## Measurement model

Use the [carbon model and lattice derivation](lattice.md) and [all 108 carbon readings](network.md). The [nitrogen table](../quantum_ruler/data/isotope.json) transcribes the N row and column of [Supplementary Tables 2–4, PDF pp. 11–13](https://arxiv.org/pdf/1905.02095#page=11). We use the printed Table 4 means for contacts 1, 2, 6, 9 and 13 with two numerical projections. In Hz these are 1.90(2), 2.16(5), 6.64(6), 3.24(3) and 1.13(7). We do not recompute a mean or uncertainty. Missing entries supply no bound on distance.

For a lattice displacement $u=(x,y,z)$ in quarter-cell units set $D=u\cdot u$ and $s=x+y+z$. With field axis parallel to $[111]$ the magnitude predicted for one contact is
$$
 F_A(u)=A\,|s^2-D|/D^{5/2}.
$$
Use a step of at least 0.0891 nm. Each carbon edge may independently use any $A$ in $[5340,5370]$ Hz. For a nitrogen edge allow $[1525,1555]$ Hz. Equation S15 and [Supplementary Fig. 9 and its text, PDF p. 27](https://arxiv.org/pdf/1905.02095#page=27) replace one of the two gyromagnetic ratios by that of nitrogen, $2\pi\times0.3077$ kHz/G. Combined with [carbon at $2\pi\times10.705$ MHz/T](https://arxiv.org/pdf/1309.1911), the nominal ratio of scales is $3.077/10.705$, giving about 1539 Hz from 5355 Hz. The bands and step floor are hypotheses. Independent coefficients widen the feasible set beyond a shared isotope calibration.

Read $f(e)$ as the printed center $f$ and error $e$ converted to Hz. If $q$ is one unit of the last printed digit, require
$$
 |f-F_A(u)|\le 2e+0.015f+\delta+r q.
$$
Both principal searches use $\delta=0.55$ Hz and $r=1.5$ for nitrogen. Carbon uses $r=0$ in `main`, $r=1.5$ in `wide`. The extra $1.5q$ allows half a digit on the center and on each of the two copies of the printed error. The 1.5% term uses the printed center throughout. There is no assigned confidence level or coverage theorem. The carbon correction estimate in the imaging supplement does not validate transfer to every pair or to nitrogen. In particular field angle, pulse selectivity, nonsecular shifts and local lattice distortion can all bias these observations. The choices and subset comparisons were explored on the same data.

### What depends on crystal perfection?

A positive width among lattice centers is exact within the discrete model. If each true location lies within $\rho$ nm of its assigned center, subtract $2\rho$ from every width and diameter floor and truncate at zero. For each direction the two extreme projections each move by at most $\rho$. The same bound follows by the triangle inequality for each pair. This extra inference requires that the frequency changes due to displacement are **already covered** when testing the ideal centers. It supplies no such calibration itself.

At the wide five-qubit extremum a radius of about 0.524 pm per site suffices to remove the positive width guarantee. Moving points orthogonally to the midplane achieves a flat set at half the exact width if displacements alone are constrained. This geometric construction need not satisfy the raw dipole measurements after movement. At 1 pm uncertainty the wide seven-qubit width still exceeds 0.35245 nm under the same frequency assumption. The genuine-weight inference on identified qubits does not require the lattice model.

## Why the search is exhaustive

The first 12 carbon sites, coordinate convention and symmetry reduction are the ones in the [carbon proof](lattice.md). Translation, exchange of the two origin conventions by inversion, and simultaneous permutations of the three axes preserve magnitudes, widths and the vacancy rule. If the nitrogen is at $p$, reserve $p+(1,1,1)$ on the even sublattice and $p-(1,1,1)$ on the odd sublattice. The other direction along that axis would not be a nearest-neighbor lattice site. All 28 nuclear positions and the vacancy must be distinct.

From the first twelve carbons, enumerate **every** nitrogen candidate meeting its contacts with 1, 2, 6 and 9. For a positive lower frequency $L$ an anchor with coefficient at most $A_+$ gives $D^3\le(2 A_+/L)^2$, by $|s^2-D|\le 2D$. This bounds all three integer coordinates. Check each interval by squaring its nonnegative endpoints and cross multiplying integers. Reject collisions. Use the same procedure for the 15 remaining carbons, including the nitrogen contact to 13. A failed partial extension is grounds for rejection. Successful separate extensions still require a simultaneous search of all markers. The cache key contains every measured, already placed neighbor and collisions are checked again on lookup.

Project each feasible assignment onto the six listed nuclei. One full 28-site witness is saved per distinct ordered tuple in the chosen frame. This is enough for claims about these six sites. It would not justify testing a new contact involving a different marker by filtering only these representatives. Counts have no probabilistic interpretation. For a separate nonemptiness check we search for a full extension with both coefficients fixed at 5355 and 1540 Hz respectively. These are two fixed values, without imposing an exact gyromagnetic ratio.

| Scenario | Edges | Distinct tuples | Also extend at both fixed scales | Four-site subsets forced off a plane, of 15 | Minimum sixfold tetrahedral volume in lattice units |
|---|---:|---:|---:|---:|---:|
| Main | 113 | 27 | 23 | 15 | 32 |
| Wide | 113 | 176 | 71 | 14 | 4 |
| Wide plus single projections at 1 Hz | 120 | 30 | 9 | 15 | 48 |
| Wide plus single projections at 0.55 Hz | 120 | 4 | 4 | 15 | 48 |

The last column concerns the four nuclei in the five-qubit state. It is the absolute determinant of three differences from the last point. Multiply by the cube of the step and divide by six to obtain volume. The wide lower bound is 0.0004715653 nm³. For widths, [the finite set of normals](lattice.md) includes cross products of disjoint edges as well as face normals. A second implementation checks the extrema with coordinate boxes of zero size.

The last two rows add single-projection readings to sites 3, 10, 11, 14, 18, 19 and 22. Only their $\delta$ changes to the number in the row. These stronger transfer assumptions are separate sensitivities. A single electron projection need not cancel the conditional shift. Both rows give a five-qubit nuclear width floor of 0.02203716 nm. Neither row ranks as more likely on this evidence.

**A helper experiment.** In the wide 113-edge case only subset 19, 18, 9, 12 can be flat. The thickest guaranteed quartet is 6, N, 9, 12, with width at least 0.24391967 nm. The [deterministic local parity protocol](register.md) applied to one seven-qubit preparation can direct the overlap floor to any one chosen quartet by measuring the other three qubits and correcting the parity. With ideal operations this gives at least 13.8% genuine four-party weight for that output. One preparation is consumed per choice. There is no claim of 14 simultaneous output states.

## How few contacts resolve the dimension?

Fix all 108 carbon contacts at the wide bounds and choose any two of the five dual-projection nitrogen contacts. **Only 6 and 9 together exclude a plane for the four nuclei of the five-qubit state.** They leave 789 distinct ordered tuples of six nuclei. The smallest four-site thickness is 0.00096289 nm. For each of the nine other pairs the [design ledger](../quantum_ruler/data/withheld.json) gives a complete flat example. For every singleton at least one of those examples still works. Thus two is minimal within this specified menu. This concerns the lattice geometry. The overlap remains a separate required observation.

For these checks first screen the 128,000 wide carbon base assignments by the necessary condition that they admit some full carbon extension. This leaves 345. Release all marker coordinates again, then search jointly with nitrogen. If a chosen contact is to marker 13, use the other measured contact to generate a finite candidate set without imposing a second axis ordering. Place 13 later with all its constraints. A single verified flat assignment settles each negative case. For the winning pair the program exhausts all possible extensions up to projection.

### A different robustness result for the larger preparation

Keep the same 110 contacts. Now allow **any one pair reading** to be wrong by an arbitrary amount. The five carbon sites of the seven-qubit preparation still cannot share a plane.

* If a nitrogen pair fails, the 108-carbon result already excludes a plane.
* Among carbon pairs, the [single-deletion search](network.md) leaves only deletion 9–12 to check. Its eight planar carbon tuples all place sites 6 and 9 at $(0,2,-6)$ and $(2,4,-14)$ in the chosen frame.
* The nitrogen–6 band $[5.8554,7.4246]$ Hz allows 21 possible nitrogen positions relative to 6. Even ignoring all other collisions and the vacancy, their predicted nitrogen–9 magnitudes miss the open interval $(2.009152731,4.105011780)$ Hz. The whole measured band $[2.5664,3.9136]$ Hz lies inside this gap.

The three steps give a finite contradiction. The quantifier is one **pair** in this 110-edge test. A corrupt label, changed state assignment or off-lattice defect can affect many pairs. The positive width numbers for the complete table are not claimed with a deletion.

The nitrogen allowance has a sharp boundary for this relaxed 110-edge corruption test. If both nitrogen contacts use the same additive debit, no plane survives through 0.741411780 Hz. At 0.741411781 Hz the [control](../quantum_ruler/data/isotope_proof.json) supplies a full plane with 9–12 omitted and nitrogen at $(-3,3,-9)$. The candidate set grows monotonically. The separate threshold below concerns consistency of all 113 readings.

## Remove an observation before predicting it

The [second search](../tools/withheld.py) removes contacts **before** placing nitrogen. It never reuses the 176 previously compatible tuples as a candidate pool. Starting from the 345 carbon cores it refits every marker and computes the full set of ideal magnitudes allowed by each deletion. Ranges below enclose the exact endpoints outwards. They are predictions conditional on the other observed bands. The measurements were already published when we chose the tests.

| Withheld contact | Six-site tuples | Distinct predicted bands | Band intersecting the original allowance, Hz |
|---|---:|---:|---:|
| Nitrogen–1 | 176 | 1 | 1.871003031–1.907809649 |
| Nitrogen–2 | 176 | 1 | 2.101503334–2.142844384 |
| Nitrogen–6 | 1,332 | 9 | 6.273826434–6.397245971 |
| Nitrogen–9 | 349 | 6 | 3.616855073–3.688006322 |

Sites 1 and 2 have fixed coordinates in the chosen frame across the 345 extendible carbon cores. The program checks this invariance before discarding those coordinates. The first two tests are useful cross-checks. Either contact by itself can be dropped without broadening the result. Remove both together and three patterns survive, with 615 tuples in all. Only one pattern keeps both predicted magnitudes above 1.1 Hz. Agreement of the two single deletions is not two independent replications.

### The ideal coupling differs from the printed center

On deleting nitrogen–9, five of the six predicted bands lie below 0.987 Hz. The last starts above 3.61685 Hz. A calibrated true-magnitude interval wholly between 1 and 3.60 Hz would therefore **contradict the remaining 112-edge model** even if the original nitrogen–9 result were ignored. The two numerical electron projections are 3.25(2) and 3.24(3) Hz. Agreement between projections alone cannot exclude a common shift.

In all 176 wide placements the triangle on 6, 9 and N has the same pairs $(D,s^2)$.

| Pair | $D$ | $s^2$ |
|---|---:|---:|
| 6–9 | 115 | 289 |
| 6–N | 59 | 169 |
| 9–N | 40 | 16 |

Consequently the lowest possible ideal nitrogen–9 magnitude is $1525\times24/40^{5/2}$ Hz. The printed 3.24(3) permits a deviation of $0.06+0.0486+0.015+\delta_N$ Hz. Lowering the nitrogen-specific additive allowance below 0.55 can only remove placements. Thus the smallest allowance compatible with the wide carbon data and all five nitrogen measurements obeys

$$
 0.2532550738 < \delta_{N,\min} \le 0.2532550739\ {\rm Hz}.
$$

The lower endpoint fails the single required 9–N inequality for every surviving triangle. At the upper endpoint a complete assignment works even with all carbon coefficients fixed at 5355 and all nitrogen coefficients at 1525 Hz. Its zero-based index is in `calibration` of the [proof](../quantum_ruler/data/withheld.json). The digits resolve an arithmetic boundary, with no claim to this precision experimentally. This identifies tension with a **smaller** error model. It does not locate an instrumental fault, or justify increasing tolerances after seeing a discrepancy.

## Design two measurements that can change the answer

First establish the identity of carbon 19 independently. Interleave both electron projections, randomize readout order, repeat the refocusing sequences with altered pulse spacings, retain all intervals and estimate common shifts separately. Use the 1 and 2 predictions as controls. Bound the ideal 9–N magnitude with independent calibrations before using the structural result. A narrow interval around 3.24 Hz may invalidate the assumed model. Reject or revise that model before interpreting the geometry.

Next, the currently single-projection entries for 19 and 18 are 1.72(3) and 1.49(4) Hz. Their printed errors do not certify the following **prospective** intervals.

| Simultaneous new ideal-magnitude limits in Hz | Wide tuples left | Four-nucleus minimum width | Six-nucleus minimum width |
|---|---:|---:|---:|
| None | 176 | 0.00104790 nm | 0.35445582 nm |
| N–19 in [1.50,1.95] and N–18 in [1.20,1.75] | 4 | 0.02203716 nm | 0.57764263 nm |
| N–19 in [1.55,1.90] and N–18 in [1.40,1.55] | 1 | 0.07530324 nm | 0.64795091 nm |

In the final example, the 19 interval alone leaves 12 tuples, and the 18 interval alone leaves five. Applying both, witness 46 is the only six-site tuple in the chosen frame. This need not fix the other 22 labels or the laboratory orientation. For that tuple the ideal magnitude between N and 12 lies in [0.042830274, 0.043672838] Hz after outward rounding. Testing that tiny predicted frequency would require a further experiment. No new acquisition is reported here.

### Replay and supply a repeat

```sh
python3 -S -m quantum_ruler isotope --profile wide --errors 2 --bias .01
python3 -S -m quantum_ruler analyze examples/nitrogen.json
python3 -S -m quantum_ruler verify examples/resolve.json reports/resolve.json
python -m tools.verify lattice
python -m tools.verify isotopes
python -m unittest tests.test_isotope -v
```

In [`qr-isotope/1`](../examples/nitrogen.json) identify the source, kind (`design`, `simulation` or `measurement`), normalization and assumptions. Choose `main` or `wide`. Each record gives one distinct imaging carbon among 6, 9, 12, 18, 19 and two ordered nonnegative bounds on its ideal nitrogen dipolar magnitude in Hz. Use strings for decimals and fractions. Supply limits covering all errors jointly, including transfer to the ideal model.

The verifier takes the exact intersection of each squared interval with $[F_{1525}^2,F_{1555}^2]$ for that displacement and with the original measurement interval if already used. This is sufficient because the tested endpoints all belong to the retained tuple and coefficients are independently allowed per edge. `inconsistent` returns no geometry. `compatible` reports zero-based indices into the full proof. Its geometry examples are local indices into **that surviving list**. Only positions are inferred from these records. Neither an entanglement statement nor a confidence level follows from them alone.

The compact verifier reads the shipped proof and checks its input hashes. Use both full verifications above to regenerate the enumeration, carbon-deletion argument, threshold counterexamples, omitted-edge predictions and all complete witnesses from the printed observations. [Independent tests](../tests/test_isotope.py) check crystal membership in a second basis, the 21 nitrogen candidates by a separate enumeration, ordered sites, extremal widths and field slopes.
