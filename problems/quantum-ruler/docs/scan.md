# Can a neutron scan rule out every three-spin explanation?

[Explore the scan](https://nazeeh111.github.io/quantum-ruler/#line-scan) · [Read the preprint](scan.pdf) · [Point data](https://github.com/asche1/EntanglementWitnessesTutorial/blob/9b1d5ebeb066cd1de029c0edf9eedb516d6f7274/CopperNitrate_dimer/CopperNitrate_Swq_2pid.dat) · [Complete audit](../reports/copper-scan.json)

A peak in the [processed copper nitrate scan](https://arxiv.org/abs/2409.15249) is large enough that the absolute calibration matters. **The calibration available here leaves the four-spin question open for the specimen.** The instrument can put a number on how much better it must be.

For the reference assumptions below, a thermal spin system composed entirely of independent pairs fits at gain **0.8894**. At gain **0.8898 or higher** the same intervals force a group of at least four spins, provided the response represents a three-axis average. The result means that some positive weight must involve such a group in every pure product decomposition. It does not identify four particular spins or certify their reduced state.

## Exactly what is being compared?

The file has 68 energy coordinates in meV, processed intensities in inverse meV and listed errors. It includes 24 negative central intensities, all retained. The authors' [experiment](https://arxiv.org/pdf/cond-mat/0207678#page=6) and the [tutorial reduction](https://arxiv.org/pdf/2409.15249#page=6) describe the measurement and the conversion. These are point estimates. The experiment's resolution estimate at 0.8 meV does not give a width calibration at every energy.

The comparison assumes all of the following.

1. The system consists of spin halves in equilibrium at or below 0.35 K. The response is averaged over opposite momenta, in a common normalized momentum window at every energy. Use an equal mean over three orthogonal spin axes or establish the physical equivalence of this reduction. A single-axis result has a weaker interpretation.
2. The positive gain multiplies the reported table units to give physical units per spin. The reference spectrum uses all signed energies. Each true line is convolved with a unit-area Gaussian of standard deviation between 0.030 and 0.050 meV, with a center shift of at most 0.010 meV. A line can use a mixture of these responses. Each response component applies across the whole scan. The line weights can be completely unknown.
3. Up to one point may be arbitrary. At every other point allow three times the listed error for **all** intensity errors together. This is a simultaneous sensitivity envelope with no assigned confidence level. For the reference calculation use the tabulated energy coordinates. A second calculation allows each coordinate to move independently by 0.0015 meV.

The original illustrative 20% scale uncertainty spans both sides of the boundary. A narrower sensitivity study cannot establish its own premises. No result here shows that a reported measurement is erroneous.

## What the data rule out before testing entanglement

Suppose a nonnegative spectrum produces an intensity curve $R(x)$ by Gaussian broadening with every standard deviation at least $s$. The function $R(x)\exp[x^2/(2s^2)]$ is log convex. To see why, each rescaled Gaussian has a convex quadratic or affine logarithm. Hölder's inequality then passes the upper interpolation bound through an arbitrary nonnegative mixture.

Apply this condition to the allowed ordinates of three points at a time. Counting data rows from one and excluding the header, **rows 2, 3, 4** cannot all be valid. Neither can **rows 1, 3, 5**. Under the one-exception assumption their intersection forces row 3 at 0.1938053 meV to be the exception. This remains true under the stated energy-coordinate allowance. The verifier never picks an exception by its effect on a depth estimate.

A second test puts signed weights on rows 8, 11, 12, 15 and 16. The weighted intensity must be nonpositive for every true line if every width is at least 0.03686 meV. Yet the allowed points would give a strictly positive sum. Gaussian convolution proves the bound for every larger width. The signed test's support misses the first two triples. One bad row is now insufficient.

Conversely, a thermal four-spin construction fits all 67 retained points at a constant width of 0.03685 meV. The narrow bracket concerns the greatest possible **common lower limit** on widths for fixed abscissae. It is not the precision of a resolution measurement. Changing the coordinates can remove this obstruction. The [independent decimal checker](../tools/check_scan.py) uses a different mesh and arithmetic for the reference tests.

## How the intensity bound works

Quantum Fisher information is a measure of how distinguishable a state becomes under a small rotation. In equilibrium, each contribution to the magnetic second moment is multiplied by four and a thermal factor $\tanh^2(|E|/(2k_{\rm B}T))$ to obtain the Fisher density. A line at zero energy has no such contribution, yet its tails can reach a measurement at positive energy.

The [spectral certificate](../examples/scan.json) places positive weights on ten rows and subtracts a small multiple of row 7. The signed combination of response functions stays below the thermal factor for **every** possible true energy. The subtraction controls the elastic tail. For higher energies, the verifier uses an upper bound between mesh nodes from the second derivative, followed by the Gaussian convolution identity. Missing lines are unrestricted.

| Energy-coordinate budget | Fisher density per unit gain, at least | Sufficient gain for depth four |
|---|---:|---:|
| Tabulated coordinates | 2.24774050 | 0.8898 |
| Independent ±0.0015 meV | 2.15521279 | 0.9280 |

For a single spin axis, exceeding two forces a group of at least three. A stronger [trimer bound](directions.md#why-the-spin-trace-can-skip-depth-three) excludes three-spin factors under the three-axis response. The bound holds for arbitrary spatial phases and arbitrary internal trimer states. When sites are organized in disjoint dimers, a factor with four or more sites has to touch at least two dimers. No separation beyond that follows from the scan alone.

## Check that an explanation really exists

A positive set of spectral lines need not be the spectrum of a spin system. The [thermal alternatives](../quantum_ruler/scan_archive.py) close this gap in the examples. Each block contains two or four spins with equal halves at opposite Fourier phases. Couple each half to its maximum spin and then the two halves to a singlet. Give all orthogonal states a common excitation energy, which may differ between blocks. The code accounts for both energy signs, transitions between degenerate levels and the remaining fraction of blocks placed at a high energy. These alternatives fit the specified mode. They need not fit the crystal geometry, the dispersion, or the [other table of correlations](series.md).

The 0.8894 dimer construction uses less than 0.999969 of the available sites before adding the remainder. Its maximum retained discrepancy is below 2.99501 listed errors. The unit-gain four-spin system is a feasible witness for the reference measurement model. Under the three-axis assumptions its data require depth at least four, and its construction has depth at most four. The release checks eight completions including an explicit fit with shifted coordinates and a test with a broader response on the weaker peak.

## Reproduce the result

The first command checks the saved input without fetching a data file. The rest fetch the pinned tables if needed, verify their hashes and reconstruct the measurement-level conclusions.

```sh
python3 -S -m quantum_ruler verify examples/scan.json reports/scan.json
python3 -S -m tools.fetch_archive --only copper
python3 -S -m quantum_ruler copper-replay .cache/copper
python3 -S -m tools.check_scan
python3 -S -m quantum_ruler copper-scan .cache/copper --gain .8898
python3 -S -m quantum_ruler copper-scan .cache/copper --gain .8898 --one-axis
python3 -S -m quantum_ruler copper-scan .cache/copper --gain .928 --sample-error .0015
python3 -S -m quantum_ruler copper-scan .cache/copper --min-width .03686
```

The first two gain tests give four and three spins respectively. The shifted-coordinate test gives four. The final width test is incompatible with the assumed allowance and yields no depth claim.

## Use a different scan

Use `qr-scan/1` with the exact units in [the example](../examples/scan.json). Every sample is `[row, nominal_energy, lower_intensity, upper_intensity]`. Energy-coordinate error and response-center error have separate fields. Enter exact numbers as integers or strings. Select either the spin trace or the single-axis convention. Use zero or one arbitrary row.

Each triple lists three row identifiers and a supporting slope. A signed test lists a trial lower width and signed coefficients. It can only be used at fixed coordinates and when its trial width is at most the assumed lower width. Positive coefficients and the separate guard define the Fisher certificate. The three cuts split the positive absolute energy axis into four parts. If any possible arbitrary row is still used by the score, the program withholds the inference. A list of proposed tests is not a full feasibility solver. Weak or missing tests can leave the answer open, and a positive bound alone does not prove that all input assumptions are consistent. Supply an independent feasibility check before asserting a physical result.

[The paper](scan.pdf) gives the inequalities, coefficients and numerical enclosures. The [unit tests](../tests/test_scan.py) include an elastic-only input where using the wrong endpoint of the guard interval would create a false claim. For a new experiment prioritize the background near 0.194 meV, the response around 0.4 meV, a common absolute standard, and the spin and momentum weighting.
