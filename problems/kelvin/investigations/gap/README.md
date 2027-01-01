# Periodic volume comparison

The geometric equality of the periodic and unrestricted Kelvin infima remains open in these notes.

- [Volume mixtures and finite bounds](gap.pdf) gives a common test on the distribution of chamber sizes and a convergent pair of finite linear programs for the periodic value. Blocks from different windows can form one label. The program charges any error in the resulting volume.
- [Volume correction after random rounding](rate.pdf) adds a finite upper bound that uses regularity tests on the voxels. With the companion regularity results, a graph with \(O(\varepsilon^{-15/2})\) vertices per window suffices for width \(\varepsilon\). No such bound is asserted for the number of variables or the running time.
- [A limitation of volume profiles](model.pdf) gives an abstract pair of costs. Their capped and equal-volume infima differ despite dilation, arbitrary mixtures, positive pressure bounds and uniform quadratic correction. This example has no geometric realization established here.

The first two notes count every wall twice. The third uses its own normalization. The finite intervals use the elementary estimates in [the sampling paper](../sampling/sampling.tex). The continuum distribution test and the size estimate use further companion results identified in the manuscripts.

## Reproduction

Run the following command in this directory using Python 3.10 or newer.

~~~sh
python3 -B check.py
~~~

The checker imports the project's [interval weight implementation](../sampling/spherical.py) and otherwise uses only the standard library. It verifies the two-window example on the actual 32,768-voxel graph, 524,799 pattern inequalities, the signs of six polynomials in the abstract model, and the rate constants for a marked unit grid using its analytic counts. The full linear programs over all voxel partitions have not been solved. The two-window calculation certifies only the restricted example.

The three source files compile individually with pdfLaTeX in two or three passes. Their bibliographies are embedded.
