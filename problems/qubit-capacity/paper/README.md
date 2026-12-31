# When can two qubit channels transmit together?

[Read the 112-page research draft](capacity.pdf) · [Portable LaTeX sources](capacity-source.tar.gz) · [Main file](capacity.tex) · [Verification guide](../checks/README.md)

The proposed two-use test is in Section 4. Section 2 explains why a fixed damping channel suffices as a partner whenever a zero-capacity qubit channel lacks a symmetric extension. Section 18 states the remaining solo problem.

## Rebuild

Use a TeX installation with pdfLaTeX, AMS classes, Latin Modern, geometry, microtype, TikZ, booktabs, bookmark and hyperref. From this directory run

```sh
pdflatex -halt-on-error -no-shell-escape capacity.tex
pdflatex -halt-on-error -no-shell-escape capacity.tex
pdflatex -halt-on-error -no-shell-escape capacity.tex
```

There is no external bibliography step. The archive uses flat relative paths. The same three commands work in an empty directory after unpacking it.

To regenerate the chart used in the repository guide, compile [threshold.tex](threshold.tex) in this directory, then use Poppler.

```sh
pdflatex -halt-on-error -no-shell-escape threshold.tex
pdftoppm -png -r 260 -singlefile threshold.pdf threshold-map
```

The chart and the first figure use the same [TikZ source](threshold-map.tex). Run `python3 -B package.py` to reconstruct and check the source archive. The reference build used TeX Live 2026 with `SOURCE_DATE_EPOCH=1798675200`, `FORCE_SOURCE_DATE=1` and `TZ=UTC`. PDF bytes can vary across TeX distributions.
