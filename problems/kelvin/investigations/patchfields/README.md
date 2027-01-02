# How far must a better foam move?

[Eight-page AMS paper](fields.pdf) · [Source](fields.tex) · [Integer certificate](transcript.txt) · [Independent check](independent.md) · [Reference geometry](../refinement/README.md)

**A partition beating 5.28833 cannot agree with the graded Weaire–Phelan partition outside one part in two million of the volume.** It can split old cells into many new cells or change which cells touch. Each new label can be assigned to whichever old cell matches it best. Even assigning many labels to one cell is allowed.

The stronger use of the test allows **different orientations in different balls**. At a point, look within radius six and choose the translation, rotation or reflection and naming of cells that match the most material. Use the probability weight from Section 6, which gives more importance to points near the center. Repeat the observation elsewhere, starting from scratch.

Let $D$ be the average probability left unmatched. In growing balls or cubes the full area density has the following lower bounds. Take the upper limiting error along the same sequence as the lower limiting density.

| Test | Error used for $D$ | Full area lower bound | Example of an excluded mismatch |
| --- | --- | --- | --- |
| One placement | Ordinary unmatched volume fraction | $5.288337861-15.44D$ | $D\le 5\cdot10^{-7}$ |
| Independent placements | Mean weighted mismatch in the balls | $5.288337808-18.6D$ | $D\le 4\cdot10^{-7}$ |

For the second test there is also an unweighted sufficient condition. Compute the smallest **absolute** unmatched volume in each observation ball. A mean of at most 0.0000078 suffices. Another consequence is that a foam below the target must fail the weighted test at tolerance $10^{-7}$ at more than one observation in 900,000 in the lower limit, provided its upper limiting density is at most 5.28833.

These estimates do not assume an exact stationary foam. The construction used as a reference has full area just above 5.288338993. The gap below that value left by the comparison is a loss in the proof. No new partition of lower area follows.

## Why it works

Each label has a vector at each point. All the vectors together have diameter at most one. On an arbitrary new wall the difference of the vectors on its two sides can therefore charge at most the area of the wall. On an old wall we want that difference to point along the normal. At a triple curve the three differences must add to zero. An orthogonal fit at every node of the reference gives compatible directions. The resulting list extends into the chambers.

The first checker integrates the flux and bounds the largest loss per unit volume of a wrong label. The second reconstructs the polynomials and tests the same data with a different method of integration. Both checked **1,430,784 fine triangles** on the original curved surfaces. The final step averages the flux with a radial density whose translates along the cubic lattice add to almost a constant. Its symmetry permits the changing orientations.

## Reproduce the tests

Start in the research root. The two field checks use Python 3.11 or newer with the standard library. The radial window check uses NumPy for integer matrix products after bounding the largest possible intermediate sum.

~~~sh
python3 -B investigations/patchfields/verify.py 12 investigations/patchfields/fields12.xz
python3 -I -B investigations/patchfields/independent.py 12 investigations/patchfields/fields12.xz
./run investigations/roundwindow/radial.py
~~~

Compare the [primary output](transcript.txt), [independent output](independent.txt) and [radial output](../roundwindow/transcript.txt). See also the [independent method](independent.md). The primary bound of 7.715024 on the divergence difference rounds up to the 7.72 used in the paper. The independent implementation obtains a smaller ceiling of 7.661220 by carrying the vector components together.

To repeat the numerical design, choose an unused filename. Different singular value routines can round the last digit of a vector differently. The integer checks must be run on the proposed file before using it.

~~~sh
./run investigations/patchfields/design.py 12 .scratch/new-fields.xz
python3 -B investigations/patchfields/verify.py 12 .scratch/new-fields.xz
~~~

