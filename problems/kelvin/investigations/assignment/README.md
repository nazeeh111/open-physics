# Weighted directions and assignment costs

[The AMS note](assignment.pdf) proves a mean Gaussian interaction deficit of at least
**0.000160931136** for every finite cube partition into pieces of normalized
volume at most one. With the companion Gaussian comparison this gives
**full perimeter density greater than 5.112010188235** for arbitrary
unit-volume partitions in three dimensions. Each interface is counted
twice. A proof of optimality for any particular foam remains open.

The proof transfers signed mass to the sphere, charging only the mass
already transferred on each ray. It uses a higher price for points
missing inside a ball. The resulting quadratic estimate is integrated
using twelve truncations. For each truncation the area covered by a
neighbor's angular band determines its weight in a polynomial bound
on the sphere.

## Reproduce the checks

From this directory use Python 3.10 or later with assertions enabled.

```sh
python3 -I -B check.py
```

[The captured output](verification.txt) includes the radial interval
count, the twelve lower sums from Table 1, and the arithmetic combining
them. The script uses integer interval arithmetic and exact fractions.
It reads no data files and imports only the standard library. The
headings specify the scale of each floor in the output.

The script checks the new estimates and uses the input
`5.111225676158` for the Gaussian score on the ball. The analytic
comparison, the input integral and the concavity after subtracting
`0.68 u(1-u)` are treated separately in the
[heavy-label](../offsets/offsets.tex), [residual mass](../offsets/residual.tex)
and [rearrangement](../invariants/rearrangement.tex) manuscripts.
Their numerical inputs can be checked from this directory with

```sh
(cd ../offsets && python3 -B check.py && python3 -B residual.py)
(cd ../invariants && python3 -B curvature.py)
```

To build the [source](assignment.tex) run pdfLaTeX twice.

```sh
pdflatex -halt-on-error -no-shell-escape assignment.tex
pdflatex -halt-on-error -no-shell-escape assignment.tex
```
