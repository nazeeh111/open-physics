# Improving the Gaussian clock lower bound

[Main proof](offsets.pdf) · [Residual-mass supplement](residual.pdf) · [Main source](offsets.tex) · [Supplement source](residual.tex)

The combined result is a lower bound of **5.11122** for full perimeter
density in three-dimensional Kelvin partitions. Every cell has volume
one. No periodicity, diameter or connectivity assumption is made.

## Why a second clock helps

Place a Gaussian at a point in the foam. Each cell receives a
probability, given by its share of the Gaussian mass. The
[Novaga–Song comparison](https://arxiv.org/pdf/2611.34898v2#page=5)
uses a race of exponential clocks to estimate the perimeter of the
resulting Gaussian partition. It relies on the
[Milman–Neeman multi-bubble theorem](https://doi.org/10.4007/annals.2022.195.1.2).

When one cell receives more than half the probability, first run
the optimal race between that cell and all the others together.
Divide the second clock among those other cells. The gain from
splitting it is convex, so the two-stage race improves the
original score and gives a concave comparison that is exact for
every two-cell mass vector.

The supplement uses the fact that a pair of cells cannot occupy
all the Gaussian mass. At the chosen smoothing scale at least
0.0013 lies outside any two unit-volume cells. Keeping a positive
part of the resulting covariance raises the bound further.

| Argument | Certified lower endpoint |
| --- | ---: |
| Optimal two-label race and splitting | 5.111022366888 |
| Additional residual-mass comparison | 5.111225676158 |

Both numbers are downward roundings of lower estimates. They
give no upper bound or proof identifying the best foam.

## Reproduce

Use Python 3.11 or newer with assertions enabled. From this directory
run both scripts in order.

```sh
python3 -B check.py
python3 -B residual.py
```

[check.py](check.py) integrates the corrected score using 610
Gauss–Legendre nodes and 1,400 radial chords. Floating point proposes
an inverse-normal test point. The checker accepts it only after a
separate integer verification. [Recorded output](check.txt)

[residual.py](residual.py) imports those normal and logarithm
enclosures. It checks a covariance bound on 297 intervals of the
Gaussian offset and integrates an additional nonnegative term.
It uses the baseline integral certified by the first script.
[Recorded output](residual.txt)

Compile each standalone TeX file with three passes of pdfLaTeX.
