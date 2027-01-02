# Reproduce Quantum Ruler

**Revised ladder paper.** The [two-field research supplement](plateau.md#two-fields) is in the [plateau-v2 source](https://github.com/nazeeh111/quantum-ruler/tree/plateau-v2). It requires Python and NumPy. From that checkout run

```sh
python3 -m tools.two_fields | diff - reports/two-fields.json
python3 -m tools.check_two_fields
python3 -m unittest discover -s tests -p test_two_fields.py
python3 -S -m tools.manuscripts --only plateau
```

The first comparison should produce no differences. The last command also requires TeX Live. The original software release and its nine-page paper are preserved separately.

## Version 1.0.0

For the complete experiment use the [source release](https://github.com/nazeeh111/quantum-ruler/releases/tag/v1.0.0). The wheel contains the installed instrument, its material parameters and numerical constants. The source also contains the examples, proof reconstruction, papers, atlas and tests. The standalone HTML needs no Python installation.

## Check one claim without installing anything

With Python 3.10 or later, run these commands at the top of the source directory. The `-S` option disables package initialization. No optimization package or access to the network is needed.

```sh
python3 -S -m quantum_ruler verify examples/unknown.json reports/unknown.json
python3 -S -m quantum_ruler analyze examples/unknown.json
python3 -S -m quantum_ruler analyze examples/interference.json
python3 -S -m quantum_ruler analyze examples/static.json
```

A verified report can say **unresolved**. Verification checks the arithmetic for the supplied intervals, including the solution or bounds offered by the linear program. It cannot validate an experimental calibration. Try changing the signal in one input while retaining the report. The checker should fail. The [measurement contract](spectroscopy.md) defines the variables and units.

| Example and matching report | Origin | Expected decision or implication |
|---|---|---|
| [plateau](../examples/plateau.json) | BPCB plateau with chosen caps | At least 38.67% of rungs entangled under the stated limits |
| [shapes](../examples/shapes.json) | Proposed 0.10 K spectral budgets | Independent legs excluded if both ratios and the moment bound hold |
| [interval](../examples/interval.json) | Hypothetical Pauli floors | Positive genuine weight for 32 to 224 spins |
| [mode](../examples/mode.json) | Hypothetical binary probe counts | At least 14.31% weight at 100 sites for the conditional mean state |
| [revival](../examples/revival.json) | 0.25 K endpoint targets from an isolated-dimer fit | At least 73.74% of the same bonds pass through a separable interval under the path assumptions |
| [axis](../examples/axis.json) | One measured axis, polarized two-spin control | A missing coherence can give negativity above 0.01 |
| [blocks](../examples/blocks.json) | Noncommuting four-level control | Every allowed completion is separable across the measured qubit |
| [phase-pair](../examples/phase-pair.json) | Simulated equal-time intensities | Sign of the x bond is positive under the contrast assumptions |
| [scan](../examples/scan.json) | Processed neutron points, reference response model and gain floor 0.90 | Conditional depth at least four, sole possible arbitrary row 3 |
| [cut](../examples/cut.json) | Simulated thermal 28-spin control | At least three spins on each side of one group |
| [even-total](../examples/even-total.json) | Separable coherent control with a fixed even ceiling | Unresolved |
| [pair-map](../examples/pair-map.json) | Fitted ideal DIMPY at 70 mK and zero field | Separable spins 192 columns apart, every nearest bond entangled, 193-rung factor requirement |
| [hot-legs](../examples/hot-legs.json) | Ideal DIMPY fit at a temperature floor | A mixture of whole leg products exists from 46.1 K upward |
| [field-filter](../examples/field-filter.json) | Ideal DIMPY at 40 T, 70 mK | 167-rung requirement inside 2,542,438 rungs, with a visibility bound |
| [pair-heat](../examples/pair-heat.json) | Local model near 3.99 K | Concurrence at least 0.0123319 for one specified strong bond |
| [series](../examples/series.json) | Seven processed copper points, last-point model | At least 35.20% matched loss between first and last |
| [tensor](../examples/tensor.json) | Proposed two-class measurement | Relative root mean square spread at most 0.016463 |
| [pair-change](../examples/pair-change.json) | Copper, proposed 2% tensor cap and zero one-spin means on each warm bond | At least 24.20% matched loss with a separate cold anchor |
| [entropy](../examples/entropy.json) | Ladder heat design | Only rung pairs may be entangled |
| [entropy-work](../examples/entropy-work.json) | Proposed matching and warm entropy | At least 2.64% change to separability |
| [levels](../examples/levels.json) | Reported selenide plateau and assumed occupation cap | Separable displacement-averaged pair after endpoint selection |
| [vanadate](../examples/vanadate.json) | Total entropy interpretation, cold model and warm reversal symmetry | At least 21.00% pair loss, biseparable warm triple mean |
| [heat-audit](../examples/heat-audit.json) | Separate literal 2–20 K integral test | Incompatible under the stated energy and heat caps |
| [unknown](../examples/unknown.json) | DIMPY peak summary | Unresolved. No absolute scale floor |
| [copper](../examples/copper.json) | Fitted scalar with an assumed 0.40 total error | At least half of the specified dimers have entangled marginals |
| [contrast](../examples/contrast.json) | Thermal four-spin control | Cross-leg separability excluded despite separable pairs |
| [static](../examples/static.json) | Constructed 16-rung state | A static test also works with separable cross-leg pairs |
| [interference](../examples/interference.json) | Separable tilted pairs | Unresolved when coherent leakage is admitted |
| [relative](../examples/relative.json) | Matched channel design | Excludes independent legs for the proposed intensities |
| [counts](../examples/counts.json) | Planned foreground and background | Common-factor fraction above 7.72% for the displayed counts |
| [comb](../examples/comb.json) | Alternating grid control | Some factor must span at least six steps |
| [orbital](../examples/orbital.json) | Sr₂CuO₃ at 220 K, assumed transfer | Ratio above 36/11 forces at least six orbital sites |
| [window](../examples/window.json) | Constructed diluted singlets | Score above 2.02140912 requires three sites and span at least four |
| [bridge](../examples/bridge.json) | Dimer channels with a common gain | At least 16.50% genuine four-spin weight, with attaining local states |
| [sweep](../examples/sweep.json) | Synthetic isotherm | 10, 9 and 1 consecutive rungs at 0, 3 and 6 T |
| [pulse](../examples/pulse.json) | Aligned product control | All three visits to 20 T remain unresolved |
| [echo](../examples/echo.json) | Two calibrated Pauli products, design | At least 6.19% entangled weight on the reduced pair |
| [five](../examples/five.json) | Five-setting design | At least 7% weight on a factor joining the two named spins |
| [tags](../examples/tags.json) | Randomized design with signed binary outcomes | At least 38.96% joined weight at the stated risk and bias |
| [long echo](../examples/long-echo.json) | Coherent pulse error on a product | The appropriate error budget prevents an exclusion |
| [nitrogen](../examples/nitrogen.json) | Two proposed broad nitrogen repeats | Four tuples in the 113-edge wide lattice model |
| [resolve](../examples/resolve.json) | Two proposed finer repeats | Tuple 46 alone |
| [challenge](../examples/challenge.json) | Known-pairing phase game, synthetic scores | All three batches clear the separate and trusted-parity ceilings |
| [blind](../examples/blind.json) | Hidden pairing and sign, synthetic score | Joined factor weight at least 22.00%, allowing other systems in the factor |
| [cover](../examples/cover.json) | Printed Ge means with a 0.02 debit | At least 60% genuine four-site weight under a common input |
| [skew](../examples/skew.json) | Synthetic unequal floors | Rank at least three across all pair cuts in more than 92.63% of every ensemble |
| [eight](../examples/eight.json) | Proposed eight-site coincidence test | Over 76.12% genuine weight |
| [order](../examples/order.json) | Ge ramp with a prospective diagonal readout | A conditional reversal, with later advantage over 0.08109 |
| [order-counts](../examples/order-counts.json) | Hypothetical three-batch counts | All five tests pass, with no calibration conflict |
| [transfer](../examples/transfer.json) | Ge means, separate ensembles, ±0.05 | Randomized output concurrence decreases by at least 0.12 |
| [pair-counts](../examples/pair-counts.json) | Four hypothetical counts, aligned input per program | Exported concurrence decreases by at least 0.28176 |
| [routing](../examples/routing.json) | Side intervals and a proposed third measurement | Entangled randomized outputs change from sides to diagonals |
| [ring](../examples/ring.json) | Partial thermal spectrum of an eight-spin control | Above 46.99% of adjacent positions share a factor on average |

```sh
for specimen in examples/*.json
do
  python3 -S -m quantum_ruler verify "$specimen" "reports/${specimen##*/}" || exit 1
done
```

A nonzero exit signals a malformed input, failed verification or other error. The status of the physical test is a field in the report. For a new input use `python3 -m quantum_ruler analyze input.json > my-report.json` followed by `python3 -m quantum_ruler verify input.json my-report.json`. Keep the original and the report together.

## One field reading, two spectral shapes and reduced intervals

The following two checks need NumPy. The worked inputs run with the standard library alone.

```sh
python3 -S -m quantum_ruler verify examples/plateau.json reports/plateau.json
python3 -S -m quantum_ruler verify examples/shapes.json reports/shapes.json
python3 -S -m quantum_ruler verify examples/interval.json reports/interval.json
python3 -S -m quantum_ruler verify examples/mode.json reports/mode.json
python3 -S -m quantum_ruler ising --field 8 --temperature .35 --sites 100000
python3 -S -m quantum_ruler ising --field 8 --temperature 7 --sites 100000
python3 -m tools.check_plateau
python3 -m tools.check_interval
```

The [field and channel tests](plateau.md) start from the stated input budgets. Change `magnetization_upper` to `".161"` in a copy of the plateau file and use `analyze`. The decision opens. In the shapes record change `temperature_upper_K` to `"1.5"`. That test opens too. A finite two-rung control requires its discrete kernel. The field proof requires the bulk geometry.

For the [interval test](interval.md), compare `--field 6.5` and `--field 8` at `--temperature 1`. The second-neighbor pair changes from separable to entangled across the two ideal fits. At `--field 8 --temperature 7.455` the first pair must stay open across the ratio box. `tools.check_interval` compares all 46 rows with an independent Fourier calculation, checks Gaussian moments and validates the two designs. `tools.check_plateau` verifies five exchange inequalities by exact elimination on the symmetry orbits and checks the thermal neutron control in the spin basis.

## Check the calibration and the cut

```sh
python3 -S -m quantum_ruler verify examples/scan.json reports/scan.json
python3 -S -m quantum_ruler verify examples/cut.json reports/cut.json
python3 -S -m quantum_ruler verify examples/even-total.json reports/even-total.json
python3 -S -m quantum_ruler cut-family --m 32
python3 -S -m quantum_ruler cut-target --each 3 --axes 3 --temperature .07 --energy .25 --even .20 --tail .20
```

See [the cut test](cut.md) for the difference between an absolute bound on the even spectrum and a ratio to its observed portion. The first command checks a reduced set of intervals sufficient for the spectral proof. To verify all 68 archived points and the explicit alternatives, use the original tables.

```sh
python3 -S -m tools.fetch_archive --only copper
python3 -S -m quantum_ruler copper-replay .cache/copper
python3 -S -m quantum_ruler yb-pair --temperature 1.2 --field 3.6 --model 1 --sublattice A
python3 -S -m quantum_ruler verify examples/revival.json reports/revival.json
python3 -S -m tools.check_scan
```

The decimal checker reads the pinned measurements with no import of the instrument. It must print a three-row width ceiling below 0.00541 meV for rows 2–4 and below 0.01671 meV for rows 1, 3 and 5. The signed interior bound at 0.03686 meV must be negative. The thermal systems must reproduce all 67 retained values within the specified intervals. [Vary the calibration and response](scan.md).

## Check the range of pair entanglement

```sh
python3 -S -m quantum_ruler pair-map --temperature .07 --offset 192 --legs opposite
python3 -S -m quantum_ruler pair-map --temperature .07 --offset 1 --legs same
python3 -S -m quantum_ruler pair-map --temperature 15 --offset 0 --legs opposite
python3 -S -m quantum_ruler.pair_grid
python3 -S -m tools.overview
```

The first query gives zero concurrence at opposite ends of a 193-rung window. The second gives a floor of 0.2813722 on one nearest leg bond. The third excludes all two-spin entanglement. These three results require the [ideal zero-field Hamiltonian](pairs.md). The fourth command verifies all 896 closed cells of the continuum argument against the supplied pressure table. Use the full `ranges` comparison below to regenerate the finite bounds themselves. The last command checks the README figure against the reported example.

## Temperature, field and entanglement loss

```sh
python3 -S -m quantum_ruler hot-legs --temperature 46.1
python3 -S -m quantum_ruler field-window --temperature .07 --field 40 --rungs 167
python3 -S -m quantum_ruler pair-heat --temperature 3.99 --allowance .05
python3 -S -m quantum_ruler entropy --lower 5.2 --symmetry symmetric-ladder
python3 -S -m quantum_ruler doublets --outside .01 --debit .5
python3 -S -m quantum_ruler vanadate --cost .08 --debit .25 --reversal
```

The [whole-leg proof](hot-legs.md) is uniform above the stated floor. The [field result](filter.md) is a positive-weight statement in an ideal equilibrium model. The [single-pair calculation](pair-heat.md) permits an arbitrary exterior subject to the specified contacts. The last three examples require magnetic entropy in joules per mole of spins per kelvin. Check the spin space, entropy integration, nonmagnetic subtraction and equivalence of the sites before interpreting the answer. Compare the two [vanadate interpretations](vanadate.md) independently.

After fetching the copper tables below, the notebook check is optional. It reads the pinned cell as text without executing upstream code.

```sh
python3 -S -m tools.fetch_archive --only notebook
python3 -S -m quantum_ruler copper-audit .cache/copper --notebook
python3 -S -m quantum_ruler copper-change .cache/copper --anchor .50 --relative .02 --absolute 0
```

The [series audit](series.md) tests a model at the last point alone and a separate set of full-temperature fits. The [2% spread](pair-change.md) is a proposed measurement requirement. No warm tensor data were supplied. The [entropy theorem](entropy.md) and [concurrence costs](amount.md) give a separate route from heat measurements.

## Pair order, complete cycles and experimental design

```sh
python3 -S -m quantum_ruler order --horizontal .78 --vertical .66
python3 -S -m quantum_ruler order --horizontal .75 --vertical .63 --after-diagonal .77
python3 -S -m quantum_ruler cycle --pairs 2 --first .995 --second .312
python3 -S -m quantum_ruler cycle --pairs 4 --first .55 --second .55
python3 -S -m quantum_ruler valence --error .02 --distance .10
python3 -S -m quantum_ruler order-plan
python3 -S -m quantum_ruler verify examples/order-counts.json reports/order-counts.json
python3 -m unittest tests.test_order tests.test_order_counts tests.test_cover tests.test_valence tests.test_routing -v
```

The first run puts the diagonal maximum between 0.041205654471 and 0.041205654472. These are endpoints for the **maximum**, not a lower bound on the actual pair. The second run uses a hypothetical new measurement. The asymmetric example shows why an optimized witness can be stronger than the sum. The [cycle verifier](cover.md) reads the proposed mixture and support direction from a report. It checks both without optimizing. The `valence` command applies the separate distance allowance only to the mismatch fields. The example forces at least 0.20 genuine weight in each input under those assumptions.

The [fixed-sample design](shots.md) uses 5,641, 8,746 and 6,031 independent trials. When comparing to a run, preserve the predeclared direction, risk, error allowances, site labels, counts and trial totals. The [source summary](../quantum_ruler/data/valence.json) is separate. The new diagonal inputs and all worked germanium counts are hypothetical.

## Diamond, counterexamples and orbital sites

```sh
python3 -S -m quantum_ruler register --errors 2 --bias .01
python3 -S -m quantum_ruler isotope --profile wide
python3 -S -m quantum_ruler analyze examples/nitrogen.json
python3 -S -m quantum_ruler gradient --overlap .782 --error .002 --offset .004 --channel .001 --bias .001
python3 -S -m quantum_ruler blind --tan-half 3/11
python3 -S -m quantum_ruler blind-setting --pattern '++--' --outcomes 1 -1 1
python3 -S -m quantum_ruler assist --lower .921
python3 -S -m quantum_ruler remeasure --lower 1.7972 --upper 3.2428
python3 -S -m quantum_ruler remeasure --lower .820 --upper .823
python3 -S -m quantum_ruler twins
python3 -S -m quantum_ruler swaps
python3 -S -m quantum_ruler moment --above 6 --response trace
python3 -S -m quantum_ruler moment --lower 6 --response trace
```

* The seven-qubit register floor is 0.569 and its genuine weight floor is 0.138. The separate three-qubit assistance gain is at least 0.30252. The register command uses coordinate boxes. The independent lattice proof uses dipolar frequencies. Both are described in [the state and position analysis](register.md).
* The [nitrogen search](isotope.md) uses printed Tables 2–4. `isotope` consumes the projected proof. Run `tools.verify lattice` and `tools.verify isotopes` to reconstruct it independently. The wide 113-edge limits leave 176 tuples. A lone carbon–nitrogen calibration inconsistency cannot supply entanglement evidence.
* [Known pairing](gradient.md) and [late pairing](blind.md) are different games and require different inputs. In both, use the planner's `decision_risk` in the corresponding score file when relying on a miss budget. At the default risks the former fine design uses 235,299 trials per setting. The latter example uses 453,566 in total under its noise assumptions. Its local decision branch names the sites in the proposed register.
* The two carbon-only repeat cases give `excluded` and `admitted` respectively. These are examples of true-coupling intervals. An unrealistically large lower limit such as 50 Hz returns `feasibility unverified`. For all deletion counts, run `python3 -S -m quantum_ruler lattice > placement-replay.json`. This takes longer. Compare the decoded JSON with [embedding.json](../quantum_ruler/data/embedding.json), or use the automatic `lattice` check below.
* [Twins](limits.md) returns the folded-mass ratio near 18, the single-component band construction and the bond contrast. [Swaps](rungs.md) gives distinct leg-separability decisions at Boltzmann ratio 7/6 and the exact fractions behind the example.
* The two orbital commands return 15 and 14 sites. The strictness of an input has scientific consequences. The [assumptions](occupancy.md) must justify it.

## Repeat the measured-data reduction

Use a clean virtual environment. Running from source with just NumPy installed also works. The reference environment used Python 3.12, NumPy 2.3.5 and Apple Clang. Git is needed to fetch the two processed tables and the detector example. A C++17 compiler with 128-bit integers is needed for the full tests and the two spin comparison kernels.

```sh
git clone --branch v1.0.0 --depth 1 https://github.com/nazeeh111/quantum-ruler.git
cd quantum-ruler
python3 -m venv .venv
. .venv/bin/activate
python -m pip install .
python -m tools.fetch_archive
quantum-ruler archive .cache/copper
quantum-ruler echo-archive .cache/penn
python -m tools.replay
python -m unittest discover -v
```

The [fetcher](../tools/fetch_archive.py) reads three files from two pinned Git revisions. It never runs the upstream notebooks or acquisition software. It checks the SHA-256 values against [the copper ledger](../quantum_ruler/data/inputs.json) and [the photon ledger](../quantum_ruler/data/echo.json), reuses matching files and preserves a mismatching local file. Offline users with the same bytes can run `python -m tools.replay --archive /path/to/tables --penn /path/to/detector`.

The energy scan has 68 bins with 24 negative central intensities. Using the upstream integration convention gives 2.3445047, with 0.0190081 from independent statistical errors and 0.469286 with an illustrative additional 20% scale error in quadrature. Negative bins stay in this floating-point replay. The seven-temperature table uses rational arithmetic for the common-scale sensitivity analysis. See [the evidence ledger](evidence.md) before interpreting either output.

`tools.replay` reconstructs the static control, optimizes and verifies every example, recomputes the experiment design and regenerates [the material table](../reports/atlas.json) **in memory**. It exits with an error if the saved text differs. `--write` replaces those files and is for deliberate updates. `quantum-ruler atlas --archive .cache/copper` prints the material table alone. Without an archive directory it omits the two-table reduction.

### Check the detector reconstruction

The [independent reader](../quantum_ruler/echo_archive.py) expects the [pinned MATLAB file](../quantum_ruler/data/echo.json). The first two lines give the bright and dark calibrations on the photon channel. A second hardware channel supplies acquisition indices. The [reconstruction](../reports/acquisition.json) must have 2,699,997 intervals and 174,549 photons. The final phase line has three fewer exposures than the other lines. The paper's overall preparation claim is outside this single-scan comparison.

```sh
python3 -m tools.fetch_archive --only echo
python3 -m quantum_ruler echo-archive .cache/penn
python3 -m unittest tests.test_echo -v
python3 -S -m quantum_ruler tag-setting 257 --signs=++- --phase 0
```

The setting compiler should return repeats 1, 3, 4 and the negative X analyzer. The actual randomized protocol requires independent uniform symbols for each shot. [The measurement contract](tags.md) gives the unknown-angle proof and distinguishes the longer schedule's larger error budget. The CLI atlas uses the small verified photon ledger. `tools.replay` additionally requires the pinned counters, even for an otherwise offline run.

### Recheck the four spins and the field trajectory

```sh
python3 -S -m quantum_ruler bridges --temperature .30
python3 -S -m quantum_ruler bridges --temperature 7
python3 -S -m quantum_ruler work-audit --profile narrow
python3 -S -m quantum_ruler sweep-target --temperature 1.5
python3 -S -m quantum_ruler sweep-target --temperature .48 --rungs 10
python3 -S -m quantum_ruler analyze examples/pulse.json
python3 -m tools.verify bridges
```

* The dispersion model gives at least 0.036131616 genuine four-spin weight in the exchange-weighted quartet at 0.30 K. At 7 K the proof gives separability between dimers. See [the model and magnetic work comparison](bridges.md). The narrow-model magnetic work floor clears the proposed upper endpoint by 0.0023777519 meV per spin when the printed reference is subtracted.
* The sweep targets require more than 0.625432950 and 0.63006040 in the two ideal isothermal examples. The [chronological pulse test](sweep.md) gives three open answers at 20 T. None of these numbers is a direct DIMPY work measurement.
* The [quartet contract](quartet.md) accepts simultaneous intervals on corrected full spin traces sharing a common gain. A chain translation hypothesis triggers a separate necessary compatibility test. Chain extendibility is unverified even if this test passes.

## Interrogate the assumptions

```sh
quantum-ruler dimpy --temperature 0.07
quantum-ruler dimpy --temperature 0.07 --dm 0.026 --other 0.0045
quantum-ruler pole
quantum-ruler bpcb --temperature 0.35 --fields 6 6.25 6.5 6.75 7
quantum-ruler twists --field 7
quantum-ruler twists --field 7 --other 0.003
quantum-ruler saturation --temperature 0.35 --field 17
quantum-ruler copper --error 0.40 --cut 1
quantum-ruler cftd --temperature 1.5
quantum-ruler fisher --lower 3.20 --response trace --triangle
```

* The DIMPY bulk calculation gives 193 and 24 consecutive complete rungs in the two cases. `window_fractions` lower-bounds the mean fraction of windows sharing a factor in **every** pure product ensemble. `--columns` changes the system to a finite even periodic ladder. A finite open crystal needs a boundary analysis.
* At 7 T the isotropic BPCB model gives 0.3927934 for the mean rung concurrence lower bound and 0.1597991 for the genuine four-spin weight. In the alternative tensor model the latter lower bound is just over 0.00732, then zero with the 0.003 K per spin debit. Calling this loss of physical entanglement would misinterpret a one-sided test.
* The triangular test assumes a calibrated three-axis average in the specified true momentum box. It forces some factor to contain six or more spins and either cross layers or have in-plane diameter at least three steps. The same statistic clears both ceilings, so a mixture of factors that each evade one of the two conditions is also excluded.

The following are inputs for direct tests, independent of the material-fit commands. Negative numbers in exponential notation can confuse some command-line parsers. Use `--upper=-0.47` with an equals sign.

```sh
quantum-ruler energy ladder --bulk --ratio 20/37 --upper=-0.47
quantum-ruler energy square --upper=-0.62
quantum-ruler plaquette --upper=-4.85
quantum-ruler polarization --lower 0.93 --axial
```

These four inputs are illustrations. See [rectangles](geometry.md), [square nets](plane.md) and [four-site marginals](plaquettes.md) for their normalization.

## Rebuild the numerical comparisons

```sh
python -m tools.verify all
```

This is the expensive independent reconstruction. Use a 64-bit machine with several gigabytes free. Setting `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1` or `VECLIB_MAXIMUM_THREADS=1` as appropriate can prevent oversubscription. Set `CXX` to the compiler executable if `c++` is unavailable. The compiler builds into `build/`. Allow the largest step to run without output. Run only one part by replacing `all` with a name from the table.

| Part | Checks rebuilt from source |
|---|---|
| `simple` | Three integer trial states, boundary penalties, the 14-site staggered comparison and the square-net trial and curve |
| `triangle` | Six caps over triangular patches, including all 329 translated representatives of size at least four below diameter three |
| `twists` | The rotated plaquette bound, 4,096 field and direction vertices, 192 pressure comparisons |
| `periodic` | Four couplings on 16 periodic rungs. Each uses 4,714,154 representatives covering 601,080,390 central-sector configurations |
| `bridges` | All 172 signed stars, local cuts and both translated pair tests, with exact integer or rational acceptance |
| `ranges` | All 91 secant comparisons, 85 open sections, four tilted periodic ladders and 896 interval tests in the all-distance pair proof |
| `heat` | Three four-dimer free-energy comparisons by integer traces |
| `entropy` | Conditional two-spin entropy inequality used for paths |
| `chain` | Open-chain trial, bulk energy, six-site cost, ring pressures and warm example |
| `lattice` | Every stage of the 27-carbon geometry, the uncertainty stress tests and 216 one-reading deletions |
| `isotopes` | Complete mixed-isotope projections, thresholds, flat controls, and searches with specific readings withheld. Run after `lattice` to verify the carbon foundation too |
| `thermal` | All sectors of the finite reference partition functions, including the square-net comparison |

Each part must print its corresponding `PASS` lines and exit successfully. The spin comparisons use [certificate.json](../quantum_ruler/data/certificate.json). The lattice comparison requires full equality with [the recorded search](../quantum_ruler/data/embedding.json). The last digits of a proposed vector or a diagnostic may change with the linear algebra library. A failed reconstruction supplies no warrant to loosen a cap. The [numerical proof](numerics.md) explains the integer checks. The exploratory [trial search](../tools/fit_trial.py) is unnecessary for verification.

## Rebuild the reader interfaces

```sh
python -m tools.atlas_data
python -m tools.standalone
python -m pip install '.[paper]'
python -m tools.paper
python3 -S -m tools.manuscripts
```

The first command compares the checked tables with `atlas/records.js`. Use `--write` only to refresh that file after a verified change. The second writes `dist/Quantum-Ruler.html` with local fonts, licenses, code and display data embedded. The measurement guide uses ReportLab 4 and the bundled fonts with a fixed document timestamp. A build with different ReportLab or font versions can have a different binary digest.

The last command builds all seven monochrome preprints from the [arXiv source archives](../paper/README.md). It needs pdfLaTeX with the listed packages. Use `--match` to check byte equality with the reference TeX Live 2026 outputs. The sources can be read and the instrument used without TeX.

The optional DOM test uses Node.js and LinkeDOM. Install `linkedom` in an isolated development environment accessible to Node or supply a path to its standalone worker module as the first argument. Run `node tools/test_atlas.mjs` after building the standalone file. This tests navigation, input changes, chart generation and parity with the embedded scripts. It does not test browser layout. For a manual check open the single file, navigate all material and calculator tabs, change the temperature, field and error budgets, then export a report and check it in the CLI where the interface offers a measurement input.

An optional second argument to the DOM test selects an existing output directory. Compare the 1,884 exported measurement records and 276 interval choices with Python. Keep both `atlas-caloric.json` and `atlas-ising.json` in that directory. The checks include 150 plateau settings, 25 channel ratios, 48 interval designs, 720 scan settings, 72 cut contrasts and 238 two-site queries.

```sh
mkdir -p build/atlas-check
node tools/test_atlas.mjs /path/to/linkedom/worker.js build/atlas-check
python3 -S -m tools.check_calorimetry build/atlas-check/atlas-caloric.json
python3 -m tools.check_revival
```

## Check a downloaded release

Compare the release assets with `SHA256SUMS` from the same tag using `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` in a directory containing all the listed assets. This checks file integrity. Match the release tag to the commit and inspect the underlying sources independently for any scientific use.
