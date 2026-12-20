# Single-entry synthesis for multivariable quantum signal processing

Nazeeh Abdul-Hadi · December 2026 · Research preprint

[PDF](projection.pdf) · [LaTeX](projection.tex) · [Source archive](arxiv/projection.tar.gz) · [Exact examples](../checks/README.md) · [Lean proof](../lean/README.md)

The 15-page article is self-contained. It includes the proof of the criterion, constructive recovery, the size and cost bounds, a counterexample for a prescribed first entry, and two appendices on absolute factorization and formalization. Its bibliography is in the source.

The gzip-compressed tar archive has one root TeX file, `projection.tex`. Its [ancillary files](https://info.arxiv.org/help/ancillary_files.html) are in `anc/checks/` and `anc/lean/`, each with its own README. The paper builds with pdfLaTeX without shell escape, a bibliography program, Python, Lean or network access. There is no manuscript PDF in the source archive.

## Reproduce

From this directory, use `python3 -B build.py` to compare all archive members with their sources and typeset the extracted archive in a temporary directory. It runs three passes and fails on final warnings, missing characters and overfull or underfull boxes. Two optional modes follow.

* `python3 -B build.py --match` also requires the rebuilt PDF to be byte-identical to the checked-in PDF. The reference build used TeX Live 2026. Font or package changes may produce different bytes.
* `python3 -B build.py --write` regenerates the archive and PDF only after direct and archive builds agree.

For a manual build, extract the archive in an empty directory and run `pdflatex -no-shell-escape -halt-on-error projection.tex` three times there. For the ancillary results follow the two READMEs under `anc/`. The code and proof are independent of the TeX build.

The distributed PDF was compared byte for byte with the rendered copy inspected on all 15 pages. The bundle is prepared for submission. No arXiv endorsement, posting or external review is implied.
