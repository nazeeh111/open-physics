# Quantum Ruler

**How can 386 spins be required when no distant pair is entangled?**

Quantum Ruler tests which arrangements of entanglement a measurement can rule out. It lets each group of spins have an arbitrary internal quantum state. The groups can change between preparations and share unlimited classical correlations.

[Explore the two-spin map](https://nazeeh111.github.io/quantum-ruler/#pair-map) · [Read the ladder paper](docs/quantum-ruler.pdf) · [All five preprints](paper/README.md) · [Download the instrument](https://github.com/nazeeh111/quantum-ruler/releases/tag/v0.8.0)

[![One bond versus at least 193 complete rungs in the ideal zero-field ladder at 70 mK. The two circled spins are separable after tracing out the others.](docs/two-ranges.svg)](https://nazeeh111.github.io/quantum-ruler/#pair-map)

In the **ideal spin ladder fitted to DIMPY at 70 mK**, discard all but two spins. They are entangled exactly when they are nearest neighbors. Keep the whole state, and every decomposition into pure products must put some weight on a group containing **193 consecutive complete rungs**. Its position can vary. The required span is at least 192 leg steps, nominally 144.08 nm.

The [all-distance proof](docs/pairs.md) excludes more distant pair entanglement at every positive temperature in the uniform, isotropic, zero-field model. From 15 K even the nearest pairs are separable. A [different argument](docs/hot-legs.md) separates the two entire legs from 46.1 K. The bounds leave the temperatures of the changes open.

**What has been measured?** Two published peak constraints still admit [a physical state with independent legs](docs/limits.md). The 193-rung prediction uses the exchange fit and thermal assumptions. The [proposed neutron test](docs/experiments.md) would decide the leg split without fitting the exchanges if its calibrated contrast clears the threshold.

## Check the result

Run from this folder with Python 3.10 or later. These first checks need no packages or network.

```sh
python3 -S -m quantum_ruler pair-map --temperature .07 --offset 192 --legs opposite
python3 -S -m quantum_ruler pair-map --temperature .07 --offset 0 --legs opposite
python3 -S -m quantum_ruler analyze examples/unknown.json
```

The first pair is **separable**, the second **entangled** and the direct peak test **unresolved**. [Reproduce the numerical proof](docs/reproduce.md) · [Check the evidence ledger](docs/evidence.md) · [Open the measurement guide](docs/measurements.pdf) · [Browse all materials](#the-atlas)

## Can the same bond lose and regain entanglement?

[Two exchange fits for Yb₂Be₂SiO₇](https://doi.org/10.1038/s41467-026-69258-7) agree on the zero-field energies. Both predict that **only one bond orientation remains entangled from 3.25 to 4 T near 1.2 K**. They disagree about which one. A [two-momentum neutron test](https://nazeeh111.github.io/quantum-ruler/#phase-pair) would distinguish the assignments if the corrected contrast has a definite sign. The predicted field interval has not been measured.

[Compare the two field maps](https://nazeeh111.github.io/quantum-ruler/#yb) · [Read the 11-page proof](docs/revival.pdf) · [Inspect the model limits](docs/revival.md)

The same calculation gives a test for uneven samples. In a simulated 0.25 K sweep, average measurements with stated error bounds would require at least **73.6% of the same bonds** in the resolved orientation to lose and recover entanglement. The test requires continuous real pair states in a fixed basis. Different bonds can pass through separability at different fields.

```sh
python3 -S -m quantum_ruler yb-pair --temperature .4 --field 2.13 --model 1 --sublattice A
python3 -S -m quantum_ruler yb-pair --temperature .4 --field 2.13 --model 2 --sublattice B
python3 -S -m quantum_ruler verify examples/revival.json reports/revival.json
```

The first pair is separable and the second entangled under their respective fits. [Change the measurement errors](https://nazeeh111.github.io/quantum-ruler/#revival) or [test what one spin direction can settle](https://nazeeh111.github.io/quantum-ruler/#one-axis).

## Two tests that go beyond pairs

**What can a 68-point neutron scan decide?** In [copper nitrate](https://nazeeh111.github.io/quantum-ruler/#line-scan), the assumed energy resolution conflicts with two triples of readings. Their only common point is row 3. Allow one arbitrary row and three listed errors elsewhere. At a calibration gain of **0.8894**, independent dimers can explain all 67 retained points. At **0.8898** or higher, the [matched three-axis test](docs/scan.md) forces at least four spins in one group. The archived scale uncertainty spans both possibilities. Allowing each energy to move by 0.0015 meV raises the sufficient gain to 0.928.

**How many spins must meet across a cut?** The [two-sided test](https://nazeeh111.github.io/quantum-ruler/#both-sides) counts the minimum number of spins from each side in the same group. In a 28-spin thermal example every triple agrees with one fully separable preparation. The dynamical response still requires at least **three spins on each side**. The [proof](docs/cut.md) extends this separation to arbitrarily large groups and specifies an experiment for the two legs of DIMPY. The example is a simulation.

Check both results from the source directory.

```sh
python3 -S -m quantum_ruler verify examples/scan.json reports/scan.json
python3 -S -m quantum_ruler verify examples/cut.json reports/cut.json
python3 -S -m quantum_ruler cut-family --m 32
```

[Reconstruct every point from the original table](docs/scan.md#reproduce-the-result) · [Inspect the calibration alternatives](reports/copper-scan.json) · [See why an even-channel upper bound matters](examples/even-total.json)

## Preprints by Nazeeh Abdul-Hadi

| Paper | Read | Inspect or rebuild |
|---|---|---|
| When the same spin pairs must lose and regain entanglement | [PDF · 11 pages](docs/revival.pdf) | [LaTeX](paper/revival.tex) · [arXiv source](paper/arxiv/revival.tar.gz) |
| Counting spins on both sides of an entanglement cut | [PDF · 8 pages](docs/cut.pdf) | [LaTeX](paper/cut.tex) · [arXiv source](paper/arxiv/cut.tar.gz) |
| A four-spin threshold for neutron spectroscopy with uncertain calibration | [PDF · 10 pages](docs/scan.pdf) | [LaTeX](paper/scan.tex) · [arXiv source](paper/arxiv/scan.tar.gz) |
| Nearest-neighbor concurrence and a 193-rung bound on entanglement structure in a spin ladder | [PDF · 19 pages](docs/quantum-ruler.pdf) | [LaTeX](paper/quantum-ruler.tex) · [arXiv source](paper/arxiv/quantum-ruler.tar.gz) |
| How many bonds lose entanglement on heating? | [PDF · 9 pages](docs/bonds.pdf) | [LaTeX](paper/bonds.tex) · [arXiv source](paper/arxiv/bonds.tar.gz) |

These are AI-assisted research preprints for independent scrutiny. All five [source archives](paper/README.md) compile offline with a standard TeX Live installation. No external peer review is claimed.

## Which bonds must lose entanglement as a crystal warms?

A falling signal alone cannot establish loss. Match the **same physical bonds** at both temperatures. Bound what must be entangled at the start and what could still be entangled at the end.

* [Copper nitrate](https://nazeeh111.github.io/quantum-ruler/#series). Seven published neutron estimates and a thermal bound at the last point force **at least 35.20%** of the sampled bond weight to go from entangled near 0.293 K to separable near 7.006 K. This [conditional result](docs/series.md) allows arbitrary cold states, a common unknown gain, twice each listed error, ±0.05 K and specified warm exchange limits. Allowing 10% gain drift leaves 26.68%. These allowances have no assigned confidence level.
* [A test without a Hamiltonian](https://nazeeh111.github.io/quantum-ruler/#change). With a separate cold calibration and rotation-invariant warm pairs, **mean concurrence falls by at least 0.082465**. Every previously entangled pair could still be entangled. The [additional tensor measurement](docs/pair-change.md) needed to force a change of membership is specified, including a sharp error threshold.
* [Twisted chains in a copper vanadate](https://nazeeh111.github.io/quantum-ruler/#vanadate). A second route uses the entropy of the spins. Under [specified energy and total entropy bounds](docs/vanadate.md), at least **21.00%** of the chain links lose pair entanglement from 0.4 to 20 K. The printed heat integral needs clarification. Its literal lower limit conflicts with the tested allowances. [Recheck the integral](https://nazeeh111.github.io/quantum-ruler/#heat) before using this interpretation.

## The atlas

| Material | Question | Evidence in this release |
|---|---|---|
| [DIMPY](docs/geometry.md) | [Pair range](docs/pairs.md), independent legs, minimum rectangles and [missing first moment](docs/pole.md) | Exchange fits and peak summaries. Full direct leg test open |
| [Germanium](docs/valence.md) | Can side tests bound both unmeasured diagonals? | Six reported joint means, independent-frame pair bounds, drift analysis and a proposed reversal |
| [Diamond at room temperature](docs/echo.md) | Can one phase scan distinguish two possible states? | Raw photon counters, two indistinguishable explanations and a [follow-up test](docs/tags.md) |
| [Diamond, cryogenic](docs/network.md) | Does one prepared group occupy three dimensions? | Measured overlaps and [113 nuclear frequencies](docs/isotope.md), with conditional spatial bounds and a proposed [four-site challenge](docs/blind.md) |
| [Sr₂CuO₃](docs/occupancy.md) | How many orbital sites are required when charge fluctuates? | Reported X-ray thresholds at 35 and 220 K, with assumptions about spin response and missing weight |
| [Yb₂Be₂SiO₇](docs/revival.md) | Which bond orientation becomes separable and recovers? | Two fitted exchange assignments, parameter sensitivity and a two-momentum discrimination test |
| [BPCB](docs/plaquettes.md) | Do two neighboring rungs remain genuinely four-spin entangled after discarding the rest? | Two fitted models across 6–7 T at 0.35 K, including [opposite leg twists](docs/twists.md) |
| [KYbSe₂](docs/directions.md) | Can every group fit inside a small triangular patch? | Reported neutron peak at three temperatures with directional sensitivity |
| [KYbSe₂ and RbYbSe₂](docs/levels.md) | Can any fixed displacement retain an entangled average pair? | Entropy plateau with explicit allowance for other crystal-field levels |
| [BaNa₂Cu(VO₄)₂](docs/vanadate.md) | Which chain averages must change? | Low-temperature exchange and high-temperature entropy sensitivities with a separate heat audit |
| [KCuF₃](docs/evidence.md) | Group size and diameter from a neutron peak | Corrected reported Fisher density with normalization sensitivity |
| [Copper nitrate](docs/matching.md) | Pair bounds and [four-site change](docs/bridges.md) | [68-point scan](docs/scan.md), seven temperatures, bond fits, magnetic work estimate and thermal models |
| [CFTD](docs/plane.md) | Do arbitrarily long nonbranching groups suffice? | Conditional exchange models at 1.5, 1.9 and 8 K |

The [source ledger](docs/evidence.md) separates published measurements, assumptions, fitted models and simulations. No neutron facility event data were reduced here.

## More results and experiments

<details>
<summary>DIMPY measurements, the role of a magnetic field and a decisive follow-up</summary>

## Can individual quantum chains explain DIMPY?

**Yes for the two selected uncalibrated peak constraints.** A rotationally invariant four-spin thermal state with separable legs satisfies them and predicts an additional weak line near 0.301 meV. Its other predictions have not been matched to the whole experiment. The available channel maps leave the full independent-leg question open. [Construct the alternative](docs/limits.md) or [test a proposed measurement](https://nazeeh111.github.io/quantum-ruler/#scans).

**The equilibrium model makes a stronger prediction.** At 70 mK and zero field, throughout the stated two-exchange box, every pure product decomposition assigns positive weight to a factor containing both legs of **193 consecutive rungs**. That is 386 spins and a nominal end-to-end span of 144.08 nm. At least 65.38% of 64-rung windows share one factor on average. An illustrative allowance for additional interactions reduces the 193-rung guarantee to 24.

The position can vary. This is a lower bound on the spatial support of a global factor. It does not establish entanglement between specified endpoints or entanglement of a reduced rectangle. [Shape theorem](docs/geometry.md) · [Thermal assumptions](docs/thermal.md) · [Numerical proof](docs/numerics.md)

**The experiment to do next.** Match the odd and even probes, bound interference and include elastic weight in the even budget. At 70 mK with a 0.25 meV true odd energy floor and unseen even weight capped at 20% of seen even weight, a corrected lower ratio strictly above 1.20001 excludes arbitrary independent legs. At 1.50 K a sufficient ratio is 2.14821, again with strict inequality. [Measurement plan](docs/experiments.md)

**A second route through magnetometry.** For a complete isotherm starting at zero polarization, divide the field-weighted pickup by the full pickup. The unknown pickup gain cancels. At 1.5 K a center strictly above 19.3221028 T suffices to rule out independent legs under the stated ideal exchange and resonance calibration bounds. The published pulse conditions do not supply this integral. Dynamic pulses require heat accounting and the chronological sequence of field crossings. [Proof and measurement contract](docs/sweep.md) · [False-positive control](examples/pulse.json)

A uniform field along a conserved spin component can hide entanglement. In the 70 mK model at 40 T, a finite window still requires a joined group, yet its state lies within 5.085 × 10⁻⁷⁴ in trace distance of a polarized product. The [finite-window proof](docs/filter.md) specifies what could actually be distinguished. [Explore temperature and field](https://nazeeh111.github.io/quantum-ruler/#thermal).

</details>

<details>
<summary>Germanium spin qubits and nuclear registers in diamond</summary>

## Can two measurements rank six pairs?

The [germanium square](https://nazeeh111.github.io/quantum-ruler/#germanium) has four spin qubits. On one set of copies, test whether **both horizontal pairs** read singlet. On another set, test both vertical pairs. [Wang et al.](https://arxiv.org/html/2208.11505) report mean probabilities 0.78 and 0.66 after a horizontal-start ramp. Neither test directly measures a diagonal.

Under a common-input assumption and a total error of at most 0.03 per mean, **every side pair must be more entangled than either diagonal**. The quantity is concurrence after discarding the two other spins.

| Original pair | Concurrence required |
|---|---:|
| Each horizontal | At least 0.50 |
| Each vertical | At least 0.26 |
| Each diagonal | At most 0.21401 |

The [upper bound](docs/order.md) accounts for arbitrary mixed inputs and independently oriented maximally entangled bond analyzers. A constructed state attains all six worst cases at once. The order holds up to a common debit just below 0.036854. Above the exact boundary the two lower floors alone allow a tie or a reversal.

The [readout analysis](docs/valence.md) treats the assignment of the vertical pair labels, sequential measurement and preparation drift explicitly. The simultaneous error cap is a sensitivity assumption. The printed means also admit two entirely split preparations when the input depends on the measurement. We did not reduce the original germanium shots.

Three related tests are available.

* [Change the pair order](https://nazeeh111.github.io/quantum-ruler/#order). A later diagonal coincidence floor strictly above 0.75 forces the opposite order on that later state. A [proposed run](docs/shots.md) needs 20,418 trials under the stated power prescription. [Try the count test](https://nazeeh111.github.io/quantum-ruler/#shots). No diagonal result is claimed.
* [Compare an output from each preparation](docs/valence.md#one-operational-change-that-needs-no-common-input). Even with different readout ensembles and ±0.05 on each mean, the horizontal-start program would supply at least 0.12 more concurrence than a separate exchange-pulse program after a specified random choice of edge and spin rotation. A [third matching](docs/routing.md) could test which orientations can supply entanglement.
* [Test the whole ring](docs/cover.md). Two complete pairings forming one alternating cycle give a sharp bound on the share of any pure ensemble that must join every site. On four spins, floors of 0.76 and 0.64 require **60% genuine four-spin weight**. The two-setting test also places a lower limit on the weight with high rank across several cuts simultaneously. [Explore 4 to 16 spins](https://nazeeh111.github.io/quantum-ruler/#cycle).

## What the nitrogen reveals in diamond

Take a seven-qubit preparation whose genuine entanglement was demonstrated by [Bradley et al.](https://doi.org/10.1103/PhysRevX.9.031045). Match its nuclei to [Abobeih et al.](https://doi.org/10.1038/s41586-019-1834-7) by measured precession frequencies. Under the wider error assumptions, **every placement allowed by 113 measured couplings puts the six nuclei in a slab at least 0.35445 nm thick, with diameter at least 1.56115 nm.** The search retains 176 possible tuples and a complete 28-nucleus assignment for each. No fitted position enters the search.

Two nitrogen contacts resolve an ambiguity left by the carbon-only calculation. Even if **any one of the 110 pair readings** in this smaller test is arbitrarily wrong, the five carbon sites cannot all lie in a plane. This result requires a calibrated lattice model. The numerical width and diameter above require the full error budget with no arbitrary deletion. The state inference additionally requires trusted identities and joint fidelity bounds.

[Rotate the thinnest placements](https://nazeeh111.github.io/quantum-ruler/#nuclei) · [Change the measured intervals](https://nazeeh111.github.io/quantum-ruler/#nitrogen) · [Check the proof](docs/isotope.md) · [Download the witnesses](quantum_ruler/data/isotope_proof.json)

**A way to falsify the geometry.** Remove the nitrogen–9 reading before searching. Five predicted bands lie below 0.987 Hz. The sixth starts above 3.61685 Hz. The published center is 3.24 Hz. A calibrated repeat putting the true ideal coupling wholly inside 1–3.60 Hz would contradict the remaining model. The original readings require over 0.253255 Hz of additive nitrogen allowance beyond the other stated terms.

## What one more measurement could settle

| Start here | What the evidence says | What would change the answer |
|---|---|---|
| [DIMPY](https://nazeeh111.github.io/quantum-ruler/#sweep) | Two peak constraints admit independent chains. The full direct test remains open. | A matched neutron contrast or the first moment of a calibrated magnetic pickup trace |
| [Copper nitrate](https://nazeeh111.github.io/quantum-ruler/#bridges) | Three conditional models predict genuine four-spin entanglement at 0.30 K and separability between dimers at 7 K. The published bond bands admit both a product of singlet dimers and a genuinely entangled average quartet. | Bound two local correlations together and check the polarized energy reference on one specimen |
| [Diamond at room temperature](https://nazeeh111.github.io/quantum-ruler/#echo) | A separable mixture and a maximally entangled pair give the same ideal readout and both fit an archived detector scan. | Add an orthogonal electron axis with a bound on where the phase pulse acts |

**Try to break a claim.** [Change the four-spin correlations](https://nazeeh111.github.io/quantum-ruler/#quartet) or [test a five-setting pulse sequence](https://nazeeh111.github.io/quantum-ruler/#tags). Every worked input and its matching report ship with the source.

## A four-site test with a hidden field pattern

Choose two spins to receive a positive phase and two a negative one. Draw both the pairing and the overall sign after preparing the probe. Announce the pairing only after one pulse. Even an arbitrary joint measurement cannot guess the sign above **76.7500%** on average if the four sites are split into two or more groups in every component. A four-spin Dicke state reaches about **78.0242%** at the proposed phase. The [sharp bounds and local readout](docs/blind.md) allow changing partitions and classical correlations.

These are theoretical scores for a new experiment with a trusted query. The sites C6, N, C1 and C3 give the smallest worst-case phase slope among 15 four-site choices under the wider geometry model. Their slab width is at least 0.24391 nm. A [separate sign test](docs/gradient.md) with the pairing known before preparation uses the five-qubit GHZ overlap reported for a different group. No sign scores have been measured here.

[Test a hypothetical score](https://nazeeh111.github.io/quantum-ruler/#blind) · [Adjust the phase](https://nazeeh111.github.io/quantum-ruler/#gradient) · [Inspect every readout branch](tests/test_blind.py)

## What the carbon-only readings establish

In diamond, [Bradley et al.](https://arxiv.org/pdf/1905.02094) demonstrated genuine entanglement of seven qubits. Five are carbon nuclei. We match the spin labels to [a second experiment](https://arxiv.org/pdf/1905.02095) and search every placement allowed by 108 measured dipolar frequencies. No fitted position enters that search.

**Under the main error limits, the five carbon sites must span at least 1.6975 nm. Even the thinnest slab containing them must be at least 0.2809 nm thick.** The two minima are computed separately. With extra rounding allowance they fall to 1.5611 and 0.0609 nm. A separate overlap calculation gives a 13.8% lower bound on the weight of genuinely seven-qubit entangled vectors in every pure-state ensemble under the example fidelity limits.

The inference uses a diamond lattice, a point-dipole model and simultaneous error bounds on positions, state preparation and measurement. It concerns a prepared register in a solid. It does not establish that the five carbons by themselves remain entangled after the other two qubits are discarded. The error budgets are sensitivity assumptions, with no assigned confidence level.

**A carbon-only prediction.** Remove any one reading under the main limits and coplanarity remains impossible. Under the wider limits only the deletion of pair 9–12 permits a plane. Every surviving plane predicts a dipolar magnitude below 0.82437674 Hz for this pair. The published mean is 2.52(6) Hz. An independent repeat with controlled systematics can test that gap.

[Rotate an allowed placement](https://nazeeh111.github.io/quantum-ruler/#diamond) · [Test a repeat](https://nazeeh111.github.io/quantum-ruler/#repeat) · [Study the geometry proof](docs/network.md) · [Inspect the state test](docs/register.md) · [See the actual placements](quantum_ruler/data/embedding.json)

</details>

<details>
<summary>Four-spin groups, counter data and the limits of spectral reconstruction</summary>

## Four spins without an entangled pair between dimers

A [sharp local test](docs/quartet.md) gives the least genuine four-spin weight consistent with two spin correlations over a low-triplet range. It includes physicality checks, all seven cuts and explicit attaining states. In the [design example](examples/bridge.json), the minimum is exactly 1609/9750. Under spin rotation symmetry all four cross pairs are separable.

For [copper nitrate](docs/bridges.md), the three models force at least 3.61%, 3.76% and 10.65% genuine weight respectively at 0.30 K in the exchange-weighted mean quartet. At 7 K a separate expansion establishes separability across the cut between any two dimers. Neither result locates the temperature of the change. The network and exchange bounds need experimental validation.

A separate audit of a published 270 mK magnetization integral finds a discrepancy of at least 2.3777 microelectronvolts per spin with the narrow exchange profile, even after removing the paper’s polarized reference. This requires transfer of the magnetic work and Zeeman calibration between specimens. A discrepancy tests the assumptions and cannot supply entanglement evidence.

## What the photon counter can miss

The [room-temperature diamond replay](docs/echo.md) reads 174,549 photons and 2,699,997 line identifiers from the authors’ public detector file. Both candidate states predict the same curve at all phases, even with unlimited precision. This concerns one measurement family. It leaves the preparation and other gate measurements as independent sources of information.

A [phase-filter test](docs/tags.md) can require an electron and several named nuclei to belong to one factor, allowing unobserved spins in the decoder and unknown local rotation angles. The [long-schedule control](examples/long-echo.json) shows how a coherent pulse error can fake an exclusion if the wrong error budget is applied.

## When can even perfect spectra fail?

Two [eight-spin Hamiltonians](docs/rungs.md) have identical spin spectra in every polarization at every temperature and in every field shared within each rung. Even three-spin time correlations agree. Yet in zero field one becomes entangled across the legs at a higher temperature than the other. A product of four spin outcomes can distinguish the models.

[Move through the two thresholds](https://nazeeh111.github.io/quantum-ruler/#swaps) · [Inspect the spin matrices](tests/test_rungs.py) · [Explore other counterexamples](docs/limits.md)

A complementary [probe search](docs/probes.md) chooses weights to detect a specified spatial pattern. A separate exact checker verifies the result. In a constructed state with every pair separable, uniform magnitudes fall short and the optimized probe forces a three-site intersection spanning at least four lattice steps. [Compare the probes](https://nazeeh111.github.io/quantum-ruler/#probe)

</details>

## Run the instrument

Open [atlas/index.html](atlas/index.html) from a checkout or use the single-file download. Eighteen calculators cover field sweeps, incomplete pair states, polarized bond contrasts, parity channels, group counts across a cut, bond averages, Fisher density, two four-spin tests, carbon and nitrogen repeats, phase tags, a hidden-pattern sign score, original pair order, joint counts, cycles, entropy and heat integrals. The atlas runs offline. External sources require a connection.

From a checkout with Python 3.10 or later, these commands need no installation.

```sh
python3 -S -m quantum_ruler verify examples/unknown.json reports/unknown.json
python3 -S -m quantum_ruler hot-legs --temperature 46.1
python3 -S -m quantum_ruler verify examples/series.json reports/series.json
python3 -S -m quantum_ruler analyze examples/heat-audit.json
python3 -S -m quantum_ruler order --horizontal .75 --vertical .63
python3 -S -m quantum_ruler valence --error .02 --distance .10
python3 -S -m quantum_ruler cycle --pairs 4 --first .55 --second .55
python3 -S -m quantum_ruler order-plan
python3 -S -m quantum_ruler verify examples/order-counts.json reports/order-counts.json
python3 -S -m quantum_ruler isotope --profile wide
python3 -S -m quantum_ruler verify examples/resolve.json reports/resolve.json
python3 -S -m quantum_ruler blind --tan-half 3/11
python3 -S -m quantum_ruler verify examples/blind.json reports/blind.json
python3 -S -m quantum_ruler bridges --temperature 0.30
python3 -S -m quantum_ruler work-audit --profile narrow
python3 -S -m quantum_ruler analyze examples/sweep.json
python3 -S -m quantum_ruler verify examples/tags.json reports/tags.json
python3 -S -m quantum_ruler twins
python3 -S -m quantum_ruler swaps
python3 -S -m quantum_ruler remeasure --lower 1.7972 --upper 3.2428
python3 -S -m quantum_ruler verify examples/window.json reports/window.json
python3 -S -m quantum_ruler moment --above 6 --response trace --retain .90 --tail .10
python3 -S -m quantum_ruler dimpy --temperature 0.07
```

For the full calculation use a clean environment with NumPy and a C++17 compiler supporting 128-bit integers.

```sh
python -m pip install .
python -m tools.fetch_archive
python -m tools.replay
python -m unittest discover -v
python -m tools.verify all
```

The most expensive spin comparison covers 601,080,390 central-sector states using 4,714,154 symmetry classes. The diamond calculation independently regenerates the placement and deletion records. [Detailed instructions](docs/reproduce.md)

## Bring a measurement

For thermal data start with [magnetic entropy](docs/entropy.md), [the amount of concurrence](docs/amount.md), [a single bond in an arbitrary environment](docs/pair-heat.md) or [matched bonds](docs/pair-change.md). For scattering choose a [spectrum](docs/spectroscopy.md), [count or channel contrast](docs/experiments.md), [grid comparison](docs/grids.md), [orbital intensity ratio](docs/occupancy.md) or [spatial probe](docs/probes.md). For other inputs see [magnetic work](docs/sweep.md), [two-dimer channels](docs/quartet.md), [electron readout](docs/echo.md) and [site-specific phase tags](docs/tags.md). For joint readouts see [pair order](docs/order.md), [count-based decisions](docs/shots.md), [two coverings](docs/cover.md) and [three singlet probabilities](docs/routing.md). Each worked input has a matching report. Store the two together.

```sh
python3 -m quantum_ruler analyze examples/contrast.json > my-report.json
python3 -m quantum_ruler verify examples/contrast.json my-report.json
```

An exclusion rules out a specified class under the stated assumptions. An unresolved result leaves it open. An inconsistent input requires an audit. The verifier checks the certificate without optimizing. It cannot validate a physical calibration. The [interference example](docs/interference.md) shows how a fully separable state can fool a simpler reduction.

## Status and reuse

[Open Physics](https://github.com/nazeeh111/open-physics) includes the papers and a runnable release. Development and the live atlas are maintained in [Quantum Ruler](https://github.com/nazeeh111/quantum-ruler). No claim of priority is made. [Checks and limitations](docs/checks.md) · [Contribute a material](CONTRIBUTING.md) · [Citation](CITATION.cff)

Use the 0.4.1 atlas or later for the nitrogen view. [One label in the archived 0.4.0 HTML](docs/checks.md#correction-after-040) named the wrong contacts. The correct pair is 6 and 9. Use the verifier in 0.2.0 or later. [A correction to the 0.1.0 verifier](docs/checks.md#correction-after-010) prevents an invalid null report from triggering a new optimization. The original scientific results are unchanged.

Code and original notes use the [MIT license](LICENSE). Public Sans has its own [terms](atlas/fonts/LICENSE.md). Upstream data and research papers remain subject to their original terms. Cite the experimental papers and data providers alongside the software.
