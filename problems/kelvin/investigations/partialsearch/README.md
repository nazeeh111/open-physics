# Small chambers and transfers at a vertex

[AMS paper](partial.pdf) · [LaTeX source](partial.tex) · [Numerical search](pockets.txt)

**No construction tested here beats 5.28833.** Starting from the
[graded unit-volume reference](../refinement/README.md), one can enlarge
the host cells, retain at most one unit of material per host and fill the
gaps with smaller chambers. The proof rules out an improvement by this
procedure for arbitrary cuts at every common scale when the new pieces
have volume at most **0.144**. Pieces can touch, cross many old walls or
be disconnected. Grouping pieces preserves area if their perimeter measures add on every bounded open set.

For a bounded cluster filling a union of whole host cells, the cost
counts each wall including the exterior once. The bound is the reference
half-density times the filled volume, plus 0.44 times exposed area and
at least 0.002 times the new volume. In space the full perimeter density
counts each shared wall twice. Under the same containment and volume
conditions it is at least the full density of the graded reference,
which exceeds 5.288338993087123.

The estimates give several ways to test larger replacements.

- All new pieces may have volumes up to **1/4** if the new pieces collectively
  share at least 70 percent of their summed perimeter with one another.
  With the host at its original or a smaller scale, enclosed new pieces
  up to volume 1/4 work even for an arbitrary exposed boundary.
- If each new piece stays in one of the [vertex regions](stars.txt)
  defined in the paper, there is no separate upper limit needed on
  its volume. The proof covers all shapes and gives an excess of at least
  0.050 per unit of new volume, counting walls once.
- A second change assigns all selected wall patches around a junction
  to one of its original neighbours. The [projection test](mergers.txt)
  charges the new cuts against the erased area and the volume moved
  between the two old chamber types. It covers every receiver at every
  tested depth under the trace and contact hypotheses of the paper.
  The cuts add at least 15 percent of the erased area. At least
  7.6 percent remains after accounting for the volume transfer.

These statements constrain which material stays with each old chamber.
General rearrangements across old walls are still open. A cut that is
later erased by joining labels must be charged its area. No optimality
of the reference partition follows.

## What the search measured

The experiment tried 338,253 combinations of vertex classes, cut depths
and two independently variable radial exponents. After each replacement
all lengths were rescaled until the largest chamber had volume one.
The least full density was **5.2889443892**, with very small insertions
at the six vertices touching only fourteen-faced cells. Larger
insertions reached volume 0.1756 and were much more expensive.
These are quadrature values. The proof compares all the shapes allowed
by the vertex regions, independently of this search.

The easiest shape to insert at an ideal tetrahedral junction has cost
about **2.25050** times volume to the power two thirds, counting walls
once. It is the intersection of four unit balls, resized to the desired
volume. The paper proves this sharp benchmark even when the four old
labels can rearrange locally. The least raw insertion cost in the
shallowest search was about 2.36452 in the same units.

## Exact checks

Run these commands from the Kelvin project root, with assertions enabled.
Python 3.11 or later and a C++17 compiler supporting signed 128-bit
integers and overflow traps are sufficient.

```sh
python3 -B investigations/partialsearch/certify.py
python3 -B investigations/partialsearch/support.py
python3 -B investigations/partialsearch/stars.py
python3 -B investigations/partialsearch/mergers.py
```

- [Polynomial fields](certificate.txt) use the [integer coefficients](coefficients.json).
  The driver reconstructs the exact correction in the reference,
  checks the divergence and all signed symmetries, and builds
  [the interval program](enclose.cpp) in a temporary file. The degree-seven
  check bounds both sides of every representative wall throughout the
  cones. The lower-degree row measures the improvement from degree five.
- [Geometric checks](support.txt) give the radial support and normal
  bounds for the exact unit jump construction.
- The last two scripts count the vertex orbits and integrate the
  individual volumes and the vectors of projected areas. They use
  integer or rational arithmetic throughout.

The proof uses the earlier [exact enclosure](../refinement/audit.txt)
for the reference mean. It does not assume the reference is stationary.
The new calculations start from the existing
[control net](../refinement/graded66.json) and the
[polynomial routines](../../proofs/curved.py).

## Search and independent checks

The numerical scripts additionally use NumPy. The reported runs used
Python 3.12 and NumPy 2.3.5 on one CPU thread.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
.venv/bin/python -B investigations/partialsearch/pockets.py
.venv/bin/python -B investigations/partialsearch/crosscheck.py
```

[The first script](pockets.py) compares orders 16 and 32. The
[second](crosscheck.py) tests the field by exact direct evaluation at
all 864 triangle corners and [recalculates seven cases](crosscheck.txt)
with different coordinates and direct differentiation at order 40.
Last digits of the numerical results can vary. Compile the paper
twice with pdfLaTeX.
