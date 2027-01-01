# Quantum Ruler preprints

**Nazeeh Abdul-Hadi** · [Open Physics](https://github.com/nazeeh111/open-physics) · [Reproduction guide](../docs/reproduce.md)

## Nearest-neighbor concurrence and a 193-rung bound on entanglement structure in a spin ladder

[Read the paper](../docs/quantum-ruler.pdf) · [Inspect the source](quantum-ruler.tex) · [Download the arXiv source archive](arxiv/quantum-ruler.tar.gz)

Two questions have different answers for the same equilibrium state. In the fitted ideal zero-field DIMPY ladder at 70 mK, only nearest bonds retain two-spin entanglement. Every decomposition must nonetheless include positive weight on a factor spanning both legs of 193 consecutive rungs. The paper gives a counterexample for the limited spectral input and a design for an exchange-independent test. [Inspect the pair result](../reports/pair-map.json) · [Check the continuum bound](../docs/pairs.md)

## How many bonds lose entanglement on heating?

[Read the paper](../docs/bonds.pdf) · [Inspect the source](bonds.tex) · [Download the arXiv source archive](arxiv/bonds.tar.gz)

A decrease in mean concurrence can leave the entire set of entangled pairs unchanged. The paper derives the least variation needed for that to remain possible, gives explicit matching populations and tests seven processed copper nitrate estimates. The numerical loss bounds refer to distinct thermal or measurement assumptions. [Inspect the archive audit](../docs/series.md) · [Recheck the proposed tensor test](../docs/pair-change.md)

## Build

Each gzip-compressed tar archive contains one LaTeX file at its root. Figures and bibliography are part of that file. Both papers use `amsart`, Latin Modern, AMS mathematics, `mathtools`, `booktabs`, `microtype`, `geometry`, TikZ and `hyperref`. A full TeX Live installation supplies these packages. No shell escape, external images, generated bibliography, online service or local style file is required.

Run from the project root.

```sh
python3 -S -m tools.manuscripts
python3 -S -m tools.manuscripts --only bonds
```

The checker compares the source in each archive with the readable file, runs pdfLaTeX three times in a fresh directory and rejects unresolved references, missing glyphs, box warnings and other build diagnostics. With the same TeX stack, `--match` also compares the resulting PDFs byte for byte. The reference build used pdfTeX 1.40.29 from TeX Live 2026. Different versions can produce different binary digests. To refresh the papers after a deliberate edit, `--write` requires two independent builds to agree.

The archive layout follows [arXiv’s TeX instructions](https://info.arxiv.org/help/submit_tex.html). A source archive is a distribution format. These links carry no arXiv identifier, submission or endorsement. The papers describe the numerical methods and the use of AI assistance. Experimental data remain attributable to their original sources.
