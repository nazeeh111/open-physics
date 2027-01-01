# What changes when a patch checks triples?

[Proof](graphdual.pdf) · [LaTeX source](graphdual.tex) · [Exact checker](check.py) · [Recorded output](results.txt)

A fractional cover assigns a nonnegative weight to every candidate
cell, with the weights covering each voxel summing to one. It can
imitate the pair probabilities of translated balls while respecting
the exact volume of every candidate. This remains true even if a
second model supplies genuine random partitions in every patch of
radius one quarter of the unit-volume ball radius. The patch laws
agree on overlaps, and every outcome can individually be completed
to an exact unit-volume assignment. The two models agree on every
pair. Their predictions for triples must differ.

## A finite comparison

At $n=32768$ in the [two-scale graph](../sampling/README.md), the
following bounds hold on the same $2^{225}$ voxels.

| Test on the local partition laws | Certified statement |
| --- | --- |
| Share all pair probabilities with the cover | A cover of cost below 4.8376 exists |
| Add one averaged inequality using three-point agreement | Every feasible cover has cost above 4.8400049375 |
| Compare the original translated-ball cover against any patch laws sharing its pairs | Mean triple agreement differs by more than $1/12000$ on the specified samples |

A seven-point test gives the extra inequality. Three of its points
sample the labels. The other four supply six collinear tests whose
expected costs depend only on the shared pairs. The proof uses one
price for this inequality and the same price per voxel for coverage.
An analytic estimate verifies these prices for every candidate cell
at once. There is no need to generate the graph.

The resulting lower bound for the unrestricted full perimeter density is

$$K\ge 1.000835(36\pi)^{1/3}>4.84001.$$

The [tensor argument](../stronger/prices.tex) gives a stronger
numerical estimate. The point here is to identify information that
a graph relaxation can use, and to certify its effect without
optimizing over all partitions. The proof gives no convergence claim
for this strengthened relaxation.

## Reproduce

From this directory, use Python 3.11 or newer with assertions enabled.

```sh
python3 -B check.py
pdflatex -no-shell-escape -halt-on-error graphdual.tex
pdflatex -no-shell-escape -halt-on-error graphdual.tex
pdflatex -no-shell-escape -halt-on-error graphdual.tex
```

The Python checker uses only the standard library. It verifies all
877 seven-point equality patterns, the signed radial moments,
the decreasing majorant, the coarea error estimates and the
numerical inequalities with rational arithmetic. On a separate
grid with 8,000 voxels per cell it constructs the 33-site local
law, checks all 528 pairs against direct overlaps and verifies
three restrictions. The full-size claims follow from the proof
and its arithmetic checks.
