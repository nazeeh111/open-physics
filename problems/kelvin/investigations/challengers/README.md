# What happens when two triangular strips cross?

**Crossing the strips lowers area relative to the parallel arrangement.**
For two explicit curved, equal-volume partitions with the same cell
counts and wall counts, the saving is between **0.001305792632 and
0.001305870484 per cell**. Neither improves on Weaire–Phelan.
All areas count each physical wall twice, once for each unit-volume
cell that touches it.

## A matched comparison

Place a rectangular patch of unit squares in a planar tiling. Strips
of equilateral triangles run along its sides. Where the strips meet,
a square turned through 30 degrees closes the gap. Decorate this tiling
with sites at four different heights. [The construction](crossing.md)
specifies the positions and period vectors. A numerical relaxation moves
the walls, junctions and lattice at fixed volume. A separate
[integer calculation](certificate.md) rounds the quadratic surfaces,
closes their seams, repairs every cell volume and encloses the area.

| Explicit quadratic partition | Cells per repeat | Mean full area, lower | Upper |
| --- | ---: | ---: | ---: |
| A15 control | 8 | 5.288370799185 | 5.288370830504 |
| Parallel strip control | 15 | 5.295527228966 | 5.295527266119 |
| Parallel strip with three squares | 31 | 5.291842100451 | 5.291842135183 |
| Crossed strips, one square in the central patch | 30 | 5.294221395635 | 5.294221436334 |
| Crossed strips, nine squares in the central patch | 122 | 5.293326018692 | 5.293326055459 |

Compare one 30-cell crossing with two parallel repeats. Each side has
ten 12-faced cells, sixteen 14-faced cells and four 15-faced cells,
with 180 pentagonal and 22 hexagonal walls. In the crossing only two
hexagons connect pairs of 15-faced cells. In the parallel arrangement
four do. These counts refer to the cyclic boundaries of the constructed
walls.

The [area breakdown](interval-comparison.txt) localizes the gain.
Across 30 cells the 12-faced cells save more than 0.04838 units of
full area. The other two classes together use about 0.00921 more.
The number of 15-faced neighbors per 12-faced cell averages 2.4 in
both arrangements. Its variance drops from 2.24 to 0.64. A
[planar counting argument](crossing.md) explains why the smaller
crossing attains the minimum number of triangle-to-triangle contacts
allowed in the tiling. The counts alone do not determine a foam's area.

There is also a [second comparison at 186 cells](matched.txt). Six
31-cell parallel repeats use 0.041118765632 to 0.041131715774 more
total full area than the 122-cell crossing plus eight A15 repeats.
Each side counts 54 twelve-faced, 120 fourteen-faced and 12 fifteen-faced
cells. This adds up areas from separate periodic examples. It does
not assert that joining two different foams costs zero.

## What one cell can tell us

The [independent calculation](second.txt) compares the 122-cell
crossing against four A15 blocks, four 15-cell parallel blocks and one
30-cell crossing. Count the oriented combinatorial boundary of each
cell, labelling each face by its neighbor’s number of faces. Both sides
have the same nine types in **exactly the same multiplicities**.

Yet the 122-cell crossing uses between **0.000366866454984 and
0.000366905746508 less total area**. No sum of values depending
only on these labelled boundary types can give the exact area on
all four examples. The comparison uses separate periods, and the
cells differ geometrically. It leaves open estimates using metric
data, larger neighborhoods or different relaxations.

## What the other tests show

In six [numerical comparisons](comparison.txt), each crossing saves
between 0.0391 and 0.0412 in **total** full area after matching counts.
The largest has the lowest mean because it also contains more A15-like
material. A predictor based on two old parallel controls and the number
of adjacent triangles misses the six means by less than 0.000039
per cell. This is an empirical observation.

The [certified intervals](certificates.txt) concern individual partitions.
They provide no lower bound over all relaxations of their graphs.
The [higher-degree A15 construction](../../proofs/witness.md) has mean
area below 5.288339, so even the best crossing here misses that benchmark
by more than 0.00498.

[Additional layer tests](variations.md) · [Independent numerical integrations](audit.txt) · [Reproduction guide](REPLAY.md)
