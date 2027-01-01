# Quantum Ruler

**Which spins must be entangled to explain a measurement?**

[Open the atlas](https://nazeeh111.github.io/quantum-ruler/#plateau) · [Download the instrument](https://github.com/nazeeh111/quantum-ruler/releases/tag/v1.0.0) · [Read the preprints](paper/README.md) · [Check the experimental evidence](docs/evidence.md)

Quantum Ruler tests whether a simpler preparation can explain the data. It lets spins inside a group share any quantum state. Groups can change between preparations and share unlimited classical correlations. Each result comes with its hypotheses and a calculation you can repeat.

## Can two fields replace an exchange fit?

**Yes, if the interaction geometry is known.** In a uniform antiferromagnetic spin-½ Heisenberg ladder at zero temperature, divide the field where magnetization first rises by the field where it saturates. A ratio of at least **0.481** forces at least **68.86% of the rungs** to be entangled below the first field. Neither exchange strength is needed.

The [BPCB NMR study](https://arxiv.org/pdf/0804.2639#page=2) reports two fields whose ratio clears that threshold. It also resolves coupling between ladders. The theorem applies to an isolated ladder. **The percentage is a model bound.** Even perfect uniform magnetometry leaves an ambiguity. With a different arrangement of bonds, two independent chains have the same bulk free energy at every field and temperature.

[Read the proof in Section 5](docs/plateau.pdf#page=6) · [Try two finite readings](docs/plateau.md#two-fields) · [Check the numerical bounds](reports/two-fields.json)

## What can a single magnetization reading tell us?

A [BPCB experiment](https://arxiv.org/pdf/2002.10168#page=3) reports a flat magnetization curve below 6.6 T at 100 mK. One upper bound inside that plateau can locate entanglement on the short bonds between the legs of the ladder. The strength of the common rung exchange can be unknown.

[![BPCB sensitivity at 6.4 tesla under the common exchange assumptions. At a 3% response cap the required entangled fraction decreases from 53.23% to 6.63% as the allowance for omitted energy grows from zero to 1.5 K per rung.](docs/plateau.svg)](https://nazeeh111.github.io/quantum-ruler/#plateau)

**Conditional result.** With a 3% cap on the response at 6.4 T and the [specified interaction and temperature limits](docs/plateau.md), at least **38.67% of the rungs** must be entangled as pairs. The bound applies at the measured field and at each lower field on the same isotherm. The identities of the pairs can change. The calculation uses the reported plateau and chosen tolerances. The authors’ scatter does not establish a hard 3% ceiling.

[Change the error limits](https://nazeeh111.github.io/quantum-ruler/#plateau) · [Read the revised proof](docs/plateau.pdf) · [Verify the input](examples/plateau.json)

## Can every cut be entangled while the interval is biseparable?

**Yes.** In an ideal chain fitted to CoNb₂O₆ at 8 T, keep the same 100,000 spins and discard everything outside. At 7 K every fixed split cuts an entangled neighboring pair. The full interval can still be prepared by isolating a different spin in different terms of a mixture.

| Temperature | What the model requires for the interval | Entangled pairs |
|---|---|---|
| 0.35 K | At least 46.15% of every pure ensemble is genuinely entangled | First and second neighbors |
| 7 K | A mixture of split preparations suffices | Nearest neighbors |
| 8 K | A mixture of split preparations suffices | None |

The [experiment](https://doi.org/10.1038/ncomms8611) measured heat capacity. The coldest row extrapolates below its temperature range. **No 100,000-spin interval has been certified in the crystal.**

A [separate theorem](docs/interval.md) works for any stationary chain of spin halves. Two local averages can force genuine entanglement of a specified interval. An explicit alternative preparation shows the best possible growth rate of the length inferable from the two numbers on the thermal example.

[Explore the two fields](https://nazeeh111.github.io/quantum-ruler/#ising) · [Try the two averages](https://nazeeh111.github.io/quantum-ruler/#interval) · [Read the proof](docs/interval.pdf)

## Can the two legs of DIMPY be independent?

**The published peak summary still permits it.** A [four-spin thermal state](docs/limits.md) satisfies the selected experimental constraints while separating the legs. This construction makes no claim to reproduce the full experiment.

The [new neutron test](https://nazeeh111.github.io/quantum-ruler/#shapes) permits different gains in the two channels and unrestricted missing high-energy intensity. What remains decisive is the **unobserved low-energy and elastic weight in each channel**, together with an exchange constraint. [See the proposed limits](docs/plateau.md#two-spectral-shapes-for-dimpy) or [use the direct contrast](docs/experiments.md) when the channels share a calibration.

Under the [ideal ladder fit at 70 mK](docs/quantum-ruler.pdf), the situation is clearer. Every pure product decomposition needs some weight on a factor containing **193 consecutive complete rungs**, yet the only entangled pairs are nearest neighbors. The position of the large group can vary. [Compare the two length scales](https://nazeeh111.github.io/quantum-ruler/#pair-map).

## Run the instrument

With Python 3.10 or later, run from the source directory. These examples need no installation.

```sh
python3 -S -m quantum_ruler verify examples/plateau.json reports/plateau.json
python3 -S -m quantum_ruler analyze examples/unknown.json
python3 -S -m quantum_ruler analyze examples/shapes.json
python3 -S -m quantum_ruler ising --field 8 --temperature 7 --sites 100000
```

The DIMPY peak record stays open. The proposed limits would exclude independent legs. The last command returns a biseparable interval with entangled nearest neighbors.

[Reproduce the calculations](docs/reproduce.md) · [Read the 53-page measurement guide](docs/measurements.pdf) · [Explore the worked cases](docs/cases.md) · [What remains open](docs/research-status.md)

## Preprints by Nazeeh Abdul-Hadi

| Paper | Read | Inspect or rebuild |
|---|---|---|
| Spatial entanglement in spin ladders from magnetization and neutron spectra | [PDF · 13 pages](docs/plateau.pdf) | [LaTeX](paper/plateau.tex) · [arXiv source](paper/arxiv/plateau.tar.gz) |
| Two spin averages force genuine entanglement of long intervals | [PDF · 15 pages](docs/interval.pdf) | [LaTeX](paper/interval.tex) · [arXiv source](paper/arxiv/interval.tar.gz) |
| When the same spin pairs must lose and regain entanglement | [PDF · 11 pages](docs/revival.pdf) | [LaTeX](paper/revival.tex) · [arXiv source](paper/arxiv/revival.tar.gz) |
| Counting spins on both sides of an entanglement cut | [PDF · 8 pages](docs/cut.pdf) | [LaTeX](paper/cut.tex) · [arXiv source](paper/arxiv/cut.tar.gz) |
| A four-spin threshold for neutron spectroscopy with uncertain calibration | [PDF · 10 pages](docs/scan.pdf) | [LaTeX](paper/scan.tex) · [arXiv source](paper/arxiv/scan.tar.gz) |
| Nearest-neighbor concurrence and a 193-rung bound on entanglement structure in a spin ladder | [PDF · 19 pages](docs/quantum-ruler.pdf) | [LaTeX](paper/quantum-ruler.tex) · [arXiv source](paper/arxiv/quantum-ruler.tar.gz) |
| How many bonds lose entanglement on heating? | [PDF · 9 pages](docs/bonds.pdf) | [LaTeX](paper/bonds.tex) · [arXiv source](paper/arxiv/bonds.tar.gz) |

These are AI-assisted research preprints for independent scrutiny. All seven [source archives](paper/README.md) compile offline with a standard TeX Live installation. No external peer review is claimed.

## The atlas

| Material | Question | Evidence in this release |
|---|---|---|
| [CoNb₂O₆](docs/interval.md) | Genuine entanglement of a reduced interval and the range of pair entanglement | Ideal thermal chain over two fitted field ranges. Two proposed direct tests |
| [DIMPY](docs/geometry.md) | [Pair range](docs/pairs.md), independent legs, minimum rectangles and [missing first moment](docs/pole.md) | Exchange fits and peak summaries. Full direct leg test open |
| [Germanium](docs/valence.md) | Can side tests bound both unmeasured diagonals? | Six reported joint means, independent-frame pair bounds, drift analysis and a proposed reversal |
| [Diamond at room temperature](docs/echo.md) | Can one phase scan distinguish two possible states? | Raw photon counters, two indistinguishable explanations and a [follow-up test](docs/tags.md) |
| [Diamond, cryogenic](docs/network.md) | Does one prepared group occupy three dimensions? | Measured overlaps and [113 nuclear frequencies](docs/isotope.md), with conditional spatial bounds and a proposed [four-site challenge](docs/blind.md) |
| [Sr₂CuO₃](docs/occupancy.md) | How many orbital sites are required when charge fluctuates? | Reported X-ray thresholds at 35 and 220 K, with assumptions about spin response and missing weight |
| [Yb₂Be₂SiO₇](docs/revival.md) | Which bond orientation becomes separable and recovers? | Two fitted exchange assignments, parameter sensitivity and a two-momentum discrimination test |
| [BPCB](docs/plateau.md) | How many rungs must be entangled? Can [four spins](docs/plaquettes.md) survive tracing out their neighbors? | Reported plateau with explicit assumptions and two [four-spin models](docs/twists.md) |
| [KYbSe₂](docs/directions.md) | Can every group fit inside a small triangular patch? | Reported neutron peak at three temperatures with directional sensitivity |
| [KYbSe₂ and RbYbSe₂](docs/levels.md) | Can any fixed displacement retain an entangled average pair? | Entropy plateau with explicit allowance for other crystal-field levels |
| [BaNa₂Cu(VO₄)₂](docs/vanadate.md) | Which chain averages must change? | Low-temperature exchange and high-temperature entropy sensitivities with a separate heat audit |
| [KCuF₃](docs/evidence.md) | Group size and diameter from a neutron peak | Corrected reported Fisher density with normalization sensitivity |
| [Copper nitrate](docs/matching.md) | Pair bounds and [four-site change](docs/bridges.md) | [68-point scan](docs/scan.md), seven temperatures, bond fits, magnetic work estimate and thermal models |
| [CFTD](docs/plane.md) | Do arbitrarily long nonbranching groups suffice? | Conditional exchange models at 1.5, 1.9 and 8 K |

The [source ledger](docs/evidence.md) separates published measurements, assumptions, fitted models and simulations. No neutron facility event data were reduced here.

## Bring a measurement

Choose a [magnetization bound](docs/plateau.md), [neutron spectrum](docs/spectroscopy.md), [correlation measurement](docs/interval.md), [temperature series](docs/pair-change.md) or [another input](docs/reproduce.md). Keep the input, its calibration and the resulting report together. A verifier checks the calculation. It cannot validate the physical assumptions.

## Status and reuse

[Open Physics](https://github.com/nazeeh111/open-physics) includes the papers and a runnable release. Development and the live atlas are maintained in [Quantum Ruler](https://github.com/nazeeh111/quantum-ruler). No claim of priority is made. [Checks and limitations](docs/checks.md) · [Contribute a material](CONTRIBUTING.md) · [Citation](CITATION.cff)

Use the 0.4.1 atlas or later for the nitrogen view. [One label in the archived 0.4.0 HTML](docs/checks.md#correction-after-040) named the wrong contacts. The correct pair is 6 and 9. Use the verifier in 0.2.0 or later. [A correction to the 0.1.0 verifier](docs/checks.md#correction-after-010) prevents an invalid null report from triggering a new optimization. The original scientific results are unchanged.

Code and original notes use the [MIT license](LICENSE). Public Sans has its own [terms](atlas/fonts/LICENSE.md). Upstream data and research papers remain subject to their original terms. Cite the experimental papers and data providers alongside the software.
