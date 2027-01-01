# How much can a finite graph tell us about an infinite foam?

[Read the paper](sampling.pdf) · [LaTeX](../../paper/arxiv/sampling.zip) · [Run the checks](#reproduce)

Two points a short distance apart usually see the same cell. When
they disagree, a wall separates them. With a suitable random distance,
the frequency of disagreement divided by the scale estimates full
perimeter. Look again with the scale tripled. The estimate can drop
where a longer segment crosses several walls. The drop controls how
much a rounding step can cost at a three-cell junction.

## What a graph certifies

- **Every resolution gives an interval.** Theorem 1.1 gives explicit
  formulas using two graph minima with a price for oversized blocks.
  A third minimum with a constraint on enlarged blocks can narrow the
  interval. All weights inside each graph are nonnegative. No smooth
  equilibrium or conjectured optimal topology enters the formulas.
- **The interval converges.** A telescoping sum proves termination at
  any positive tolerance. Taking all voxel samples at one common
  random position gives a one-sided quadratic bound on excess cost.
  Sampling can still lower the cost substantially.
- **A smaller graph suffices in principle.** Theorem 1.2 gives an
  asymptotic vertex bound of $O(\varepsilon^{-15/2})$ for interval
  width $\varepsilon$. The proof uses [the bounded capped partition](../profile/profile.pdf),
  [regularity of minimizers of the pair energy](../correlations/optimized/minimizers.pdf)
  and [a bound on the volume near triple junctions](../correlations/optimized/endpoint.pdf).
  Constants in that rate are qualitative. The stopping test itself
  uses only the computed values. Enumeration of graph partitions
  can still take exponential time.

## Where exact graph optimization misleads

Theorem 6.1 uses mesh 1/2 and an excess-volume price of eight. It
solves the entire graph problem on the infinite grid and on every
even side of at least eight grid steps. The best blocks are
$2\times2\times2$ cubes. The average cost of each noncubic block
exceeds the minimum by at least 0.0048 in the finite comparison.
Infinite averages can be unchanged by defects of zero density.

| Measurement scale | Graph minimum, rounded | Full perimeter of the resulting unit cubes |
| --- | ---: | ---: |
| 1/4 | 5.092816824376197 | 6 |
| 3/4 | 3.467424533349366 | 6 |

The two graph values measure pair disagreements. Neither is a continuum
upper bound by itself. A [different, curved partition](../refinement/README.md)
costs less than 5.289. This example shows why a coarse optimum needs an
error estimate. The specific mesh in the table is separate from the
sequence used for the convergence theorem.

## Reproduce

From this directory, run the two programs with Python 3.11 or newer.

```sh
python3 -B spherical.py
python3 -B animals.py
```

[The first transcript](../../results/spherepair.txt) gives the number
of offsets and checks four exact moments at each of eight radii. For
every single block, reflecting occupied sites toward the center in one
coordinate cannot increase its cost. This leaves a list of shapes
whose rows, columns and slices are nested. [The second transcript](../../results/animals.txt)
records all 5,946 shapes through size 13, the projection cutoff for
the larger shapes, and the two enclosing pairs of integers. Divide the
endpoints in each `best` pair by $10^{16}$. The proof also bounds
the cost of undoing the last reflection into a cube. No floating-point
geometry, solver or hidden input is required.
