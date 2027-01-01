# Cubic cells and rotating site pairs

Can different coordination numbers or a change of orientation improve
on A15? Two exact calculations and a numerical search address restricted
versions of this question. **No tested construction reached 5.28833.**
All areas here are mean full surface areas at unit volume, counting
each wall for both adjacent cells.

## A cubic arrangement of 40 cells

The [rational construction](forty.md) has 32 thirteen-faced cells,
eight sixteen-faced cells and 272 shared walls per repeat. Its flat
equal-volume area lies between **5.322027940357 and 5.322027941660**.
The site coordinates were found by screening combinations of cubic
symmetry orbits and then rounded for the proof.

A separate numerical comparison starts with floating-point power diagrams.
It runs the same [periodic film solver](../../src/stacks.py) for each
row, allowing the lattice to change shape at fixed volume. Each planar
polygon is divided into triangles meeting at its center. The last two
columns use linear and quadratic surface patches respectively.

| Starting arrangement | Cells | Flat power cells | Linear patches | Quadratic patches |
| --- | ---: | ---: | ---: | ---: |
| A15 | 8 | 5.296950417 | 5.290585273 | 5.288370814 |
| Body-centered cubic | 2 | 5.314739700 | 5.314739700 | 5.306784413 |
| Cubic 13/16 | 40 | 5.322027941 | 5.316740145 | 5.312590350 |
| C15 | 24 | 5.327903886 | 5.325139448 | 5.324226650 |

The [film ledger](films.jsonl) gives the coordinates, convergence
residuals and volume errors. These stationary film values are numerical.
They give no lower bound on the cost of each topology.

## Tilting the site pairs

Keep the body-centered core sites of A15 fixed and let each pair of
remaining sites rotate about its midpoint in a coordinate plane.
The [spacing argument](argument.md) works even without periodicity.
At minimum spacing one, all pairs must follow one of two global cycles.
Each can then tilt independently by up to about 17.11 degrees.

For equal absolute tilts in the eight-site repeat, and a specific
alternation in a 16-site repeat, an [integer interval calculation](branch.txt)
proves that any nonzero allowed tilt **increases the flat area**.
It covers the full range of angles allowed by spacing one.
No spacing constraint is assumed in Kelvin's problem.

In the [numerical film trials](pair-films.jsonl), a uniform tilt at the
limiting angle gave 5.288370804. The change from the A15 row is about
one hundred-millionth. The finite patch spaces depend on the starting
face normals. Both values exceed the [explicit curved construction](../../README.md)
by about 0.000032. The reciprocal arrangement at the sharp spacing
threshold produced an oversized Newton step. Allowing the sites to move
before the film solve returned all four patterns to within $1.1\times10^{-8}$
of A15 after alignment.

[Proofs for the tilted pairs](argument.md) · [Proof for 40 cells](forty.md) · [Reproduction guide](REPLAY.md)
