# Quantum Ruler preprints

**Nazeeh Abdul-Hadi** · [Open Physics](https://github.com/nazeeh111/open-physics) · [Reproduction guide](../docs/reproduce.md)

## Spatial entanglement in spin ladders from magnetization and neutron spectra

[Read the paper](../docs/plateau.pdf) · [Inspect the source](plateau.tex) · [Download the arXiv source archive](arxiv/plateau.tar.gz)

**Revised paper.** A plateau reaching 48.1% of saturation in field forces entangled rungs in a uniform antiferromagnetic ladder at zero temperature. The ratio removes both exchange scales. Two finite readings can bound the entanglement lost across the legs. Rewiring the ladder into two independent chains explains why uniform thermodynamics alone cannot identify the cut. [Reproduce Section 5](../docs/plateau.md#two-fields).

A variational comparison preserves the energy of an unknown rung interaction. One magnetization cap can then locate entanglement on rungs. A second test lets two neutron channels have unrelated intensity scales. The BPCB result is conditional. The DIMPY test needs a new low-energy bound. [Inspect the field assumptions](../docs/plateau.md) · [Try the spectral test](https://nazeeh111.github.io/quantum-ruler/#shapes)

## Two spin averages force genuine entanglement of long intervals

[Read the paper](../docs/interval.pdf) · [Inspect the source](interval.tex) · [Download the arXiv source archive](arxiv/interval.tar.gz)

Two spin averages constrain a specified interval after its surroundings have been removed. A matching construction limits what can follow from those numbers. An ideal thermal example becomes biseparable while retaining entanglement across every fixed cut. [Read the scope](../docs/interval.md) · [Try the two tests](https://nazeeh111.github.io/quantum-ruler/#interval)

## When the same spin pairs must lose and regain entanglement

[Read the paper](../docs/revival.pdf) · [Inspect the source](revival.tex) · [Download the arXiv source archive](arxiv/revival.tar.gz)

Which physical bonds must change during a field sweep? The paper gives a sharp test for all missing coherences after measuring one qubit direction, a bound on the fraction of matched bonds that must pass through separability, and a field test for two exchange assignments in Yb₂Be₂SiO₇. [Explore the predicted intervals](https://nazeeh111.github.io/quantum-ruler/#yb) · [Check the limitations](../docs/revival.md)

## Counting spins on both sides of an entanglement cut

[Read the paper](../docs/cut.pdf) · [Inspect the source](cut.tex) · [Download the arXiv source archive](arxiv/cut.tar.gz)

The sharp contrast bound counts how many sites a single factor has to visit on **each** side. In a thermal family, all triples admit the same preparation using independent spins. A sum of fourth-order correlators excludes separate sides. The dynamic response requires a group that grows with system size. [Inspect the numerical control](../docs/cut.md) · [Try the measurement](https://nazeeh111.github.io/quantum-ruler/#both-sides)

## A four-spin threshold for neutron spectroscopy with uncertain calibration

[Read the paper](../docs/scan.pdf) · [Inspect the source](scan.tex) · [Download the arXiv source archive](arxiv/scan.tar.gz)

A bound for factors of up to three spins holds at arbitrary Fourier phases. The paper applies it to a processed copper nitrate scan. An independent-dimer spectrum and a four-spin exclusion bracket the calibration threshold under explicit resolution and error hypotheses. The present calibration leaves the material question open. [Test the measured points](../docs/scan.md) · [Inspect the feasibility checks](../reports/copper-scan.json)

## Nearest-neighbor concurrence and a 193-rung bound on entanglement structure in a spin ladder

[Read the paper](../docs/quantum-ruler.pdf) · [Inspect the source](quantum-ruler.tex) · [Download the arXiv source archive](arxiv/quantum-ruler.tar.gz)

Two questions have different answers for the same equilibrium state. In the fitted ideal zero-field DIMPY ladder at 70 mK, only nearest bonds retain two-spin entanglement. Every decomposition must nonetheless include positive weight on a factor spanning both legs of 193 consecutive rungs. The paper gives a counterexample for the limited spectral input and a design for an exchange-independent test. [Inspect the pair result](../reports/pair-map.json) · [Check the continuum bound](../docs/pairs.md)

## How many bonds lose entanglement on heating?

[Read the paper](../docs/bonds.pdf) · [Inspect the source](bonds.tex) · [Download the arXiv source archive](arxiv/bonds.tar.gz)

A decrease in mean concurrence can leave the entire set of entangled pairs unchanged. The paper derives the least variation needed for that to remain possible, gives explicit matching populations and tests seven processed copper nitrate estimates. The numerical loss bounds refer to distinct thermal or measurement assumptions. [Inspect the archive audit](../docs/series.md) · [Recheck the proposed tensor test](../docs/pair-change.md)

## Build

Each gzip-compressed tar archive contains one LaTeX file at its root. Figures and bibliography are part of that file. All seven papers use `amsart`, Latin Modern, AMS mathematics, `mathtools`, `booktabs`, `microtype`, `geometry`, TikZ and `hyperref`. A full TeX Live installation supplies these packages. No shell escape, external images, generated bibliography, online service or local style file is required.

Run from the project root.

```sh
python3 -S -m tools.manuscripts
python3 -S -m tools.manuscripts --only scan
```

The checker compares the source in each archive with the readable file, runs pdfLaTeX three times in a fresh directory and rejects unresolved references, missing glyphs, box warnings and other build diagnostics. With the same TeX stack, `--match` also compares the resulting PDFs byte for byte. The reference build used pdfTeX 1.40.29 from TeX Live 2026. Different versions can produce different binary digests. To refresh the papers after a deliberate edit, `--write` requires two independent builds to agree.

The archive layout follows [arXiv’s TeX instructions](https://info.arxiv.org/help/submit_tex.html). A source archive is a distribution format. These links carry no arXiv identifier, submission or endorsement. The papers describe the numerical methods and the use of AI assistance. Experimental data remain attributable to their original sources.
