# A graded partition and bounds from its triple curves

[Seven-page AMS proof](refinement.pdf) · [LaTeX source](refinement.tex) · [Rational controls](graded66.json)

The construction keeps the Weaire–Phelan neighbours. It concentrates small triangles near the endpoints of each triple curve, relaxes the geometry and rounds shared controls together. Both exact checks include a rational adjustment of one interior control per twelve–fourteen fan to make every volume one. The adjustment is part of the construction.

| Comparison | Verified mean full area per unit volume |
| --- | --- |
| Explicit partition with 9,936 physical patches | 5.288338993087123494677276 to 5.288338993087123494677277 |
| Any filling of its labelled, fixed triple curves | At least 5.288338907786260 |
| Matched triple curves displaced at most 0.0001, each at most 1.5 times its old length | At least 5.288331174218 |

Only the first row gives a bound on the unrestricted Kelvin value. It improves on the [earlier explicit witness](../../checks/area.md) by at least 3.32085900979511 × 10⁻¹⁰. It remains about 0.00000899309 above 5.28833. Neither area check identifies a smooth equilibrium.

The other rows allow the film interiors to move freely. Each film has the prescribed oriented boundary in the infinite lift and contributes once to each adjacent chamber. The films form an actual unit-volume partition with the labelled incidences. The moving comparison uses endpoint-compatible Lipschitz parametrizations. The conclusions cover repeats of the reference period and aperiodic partitions with chambers uniformly localized near their labels. See Sections 3–6 for the hypotheses. A test with displacement 0.0002 and length factor 1.2 gave an insufficient lower estimate. That test supplied no competing partition.

## Arithmetic replay

Run from the Kelvin project root with Python 3.11 or later and assertions enabled. These commands need only the standard library. Each reads the saved controls. The last two also read [stream functions](streams.json).

```sh
python3 -B proofs/curved.py investigations/refinement/graded66.json 8
python3 -B investigations/refinement/audit.py
python3 -B investigations/refinement/dual.py
python3 -B investigations/refinement/junctions.py
```

- The [primary calculation](curved66.txt) uses homogeneous Bernstein polynomials and an integral of squared residuals. Its mean area endpoints have denominator 4 × 10¹⁸.
- The [independent calculation](audit.txt) uses the unweighted Voronoi skeleton, formal incidence labels, Cartesian power polynomials and positive rational square quadrature from [the second checker](../../checks/area.md). It solves the scalar volume equation by an integrated first variation. Both checks recover 177,200 common controls and the same correction. The narrower enclosure lies strictly inside the primary one.
- The [flux calculation](dual.txt) checks the divergence and norm of a polynomial vector field on each face cylinder, then integrates a polynomial one-form around its boundary. A projection estimate in Lemma 3 controls portions of films outside the cylinders.
- The [junction calculation](junctions.txt) assembles all 92 oriented edge triples and bounds the mismatch of the three face fields through a derivative estimate between samples. The full-area loss is bounded by 5/16 times the displacement times the length-weighted mismatch.

## Optional discovery run

The solver uses NumPy. The recorded [run](proposal.txt) used Python 3.12.16 with NumPy 2.3.5 and one BLAS thread. The command below selects the existing project interpreter. On another installation, point `KELVIN_PYTHON` to a Python interpreter with NumPy and choose a new output directory. The run reproduced both archived JSON files byte for byte on that installation. Last digits can depend on numerical libraries. The proofs depend only on the supplied rational data.

```sh
KELVIN_PYTHON=.venv/bin/python ./run investigations/refinement/propose.py .scratch/refinement/proposal-$(date +%s)
```

The program starts from [the previous fan controls](../../results/fans64.json), applies the grading in Figure 1 and solves a reduced volume-constrained Newton system. It fits the transverse components of the fields by area-weighted least squares with the divergence built in. The pressure is a chosen rational parameter of the inequality. There is no equilibrium assumption.

Compile the article twice with pdfLaTeX. The figure is drawn directly in the source.
