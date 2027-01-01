# Quantum Ruler 0.6.0

## One bond or 193 rungs?

Pick any two sites in the ideal zero-field DIMPY ladder at 70 mK. Only nearest neighbors remain entangled after all the other spins are discarded. Keep the full state, and every decomposition must sometimes put at least **386 spins on 193 consecutive rungs** in one factor. The location can change.

[Try the two-spin map](https://nazeeh111.github.io/quantum-ruler/#pair-map) · [Check the all-distance proof](https://github.com/nazeeh111/quantum-ruler/blob/v0.6.0/docs/pairs.md) · [Open Physics](https://github.com/nazeeh111/open-physics)

This is a computer-assisted result for the fitted model. Two published peak constraints admit a [leg-separable alternative](https://github.com/nazeeh111/quantum-ruler/blob/v0.6.0/docs/limits.md). The direct question about the specimen remains open. The [measurement design](https://github.com/nazeeh111/quantum-ruler/blob/v0.6.0/docs/experiments.md) specifies which additional counts and controls would decide it.

## Two preprints by Nazeeh Abdul-Hadi

* [Nearest-neighbor concurrence and a 193-rung bound on entanglement structure in a spin ladder](https://raw.githubusercontent.com/nazeeh111/quantum-ruler/gh-pages/v0.6.0/quantum-ruler.pdf) · [arXiv source](https://raw.githubusercontent.com/nazeeh111/quantum-ruler/gh-pages/v0.6.0/quantum-ruler.tar.gz)
* [How many bonds lose entanglement on heating?](https://raw.githubusercontent.com/nazeeh111/quantum-ruler/gh-pages/v0.6.0/bonds.pdf) · [arXiv source](https://raw.githubusercontent.com/nazeeh111/quantum-ruler/gh-pages/v0.6.0/bonds.tar.gz)

Both preprints use monochrome LaTeX, with the figures and bibliography included in the source. The papers and software are AI-assisted research for independent scrutiny. No external peer review or arXiv submission is claimed.

## Experimental questions

* [Copper nitrate](https://nazeeh111.github.io/quantum-ruler/#series). Seven processed neutron estimates plus a local thermal model at the last point require at least 35.20% matched loss from 0.293 to 7.006 K. The [audit](https://github.com/nazeeh111/quantum-ruler/blob/v0.6.0/docs/series.md) states the common gain, error bands, temperature and coupling assumptions. A [second calculation](https://nazeeh111.github.io/quantum-ruler/#change) shows how a smaller mean can leave every previously entangled bond entangled.
* [Magnetic field](https://nazeeh111.github.io/quantum-ruler/#thermal). In the ideal ladder at 70 mK and 40 T, a finite window still requires a long entangled group. Even a collective test would need more than 4.5 × 10⁷³ copies to distinguish that window from a polarized product with 95% success and equal prior probabilities.
* [Heat measurements](https://nazeeh111.github.io/quantum-ruler/#entropy). Entropy bounds how many bonds can remain entangled. The [selenide test](https://nazeeh111.github.io/quantum-ruler/#levels) allows occupation of higher crystal-field levels. A separate [vanadate audit](https://nazeeh111.github.io/quantum-ruler/#heat) finds a conflict under the tested interpretation of the published integration limit.

## Download and verify

[Offline atlas](https://raw.githubusercontent.com/nazeeh111/quantum-ruler/gh-pages/v0.6.0/Quantum-Ruler.html) · [46-page measurement guide](https://raw.githubusercontent.com/nazeeh111/quantum-ruler/gh-pages/v0.6.0/measurements.pdf) · [Complete source ZIP](https://raw.githubusercontent.com/nazeeh111/quantum-ruler/gh-pages/v0.6.0/quantum-ruler-0.6.0.zip) · [Python wheel](https://raw.githubusercontent.com/nazeeh111/quantum-ruler/gh-pages/v0.6.0/quantum_ruler-0.6.0-py3-none-any.whl) · [Checksums](https://raw.githubusercontent.com/nazeeh111/quantum-ruler/gh-pages/v0.6.0/SHA256SUMS)

The single HTML file contains 40 views across eleven materials and fourteen measurement tools. Save it locally to use the instrument offline. The source includes 42 worked inputs and their matching reports. The detector data and copper nitrate tables are fetched separately from their original providers. The wheel needs Python 3.10 or later and NumPy.

To verify all eight artifacts, save the named files from the [download directory](https://github.com/nazeeh111/quantum-ruler/tree/gh-pages/v0.6.0) and run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` there. Use the named ZIP for this comparison. [Reproduction guide](https://github.com/nazeeh111/quantum-ruler/blob/v0.6.0/docs/reproduce.md) · [Sources](https://github.com/nazeeh111/quantum-ruler/blob/v0.6.0/docs/evidence.md) · [Checks and limits](https://github.com/nazeeh111/quantum-ruler/blob/v0.6.0/docs/checks.md)
