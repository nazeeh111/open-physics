# How far can a sampling rule push the Kelvin lower bound?

[Layer comparison](transport.pdf) · [Radial change of measure](radialmap.pdf) · [Independent integral check](../layercheck/README.md) · [Interactive tables](https://nazeeh111.github.io/open-physics/)

**Every unit-volume partition has lower limiting full perimeter density greater than 5.180253** under the measurable partition convention in the papers. This includes unbounded chambers, disconnected pieces and nonperiodic arrangements. A wall shared by two cells contributes to both. The minimizing shape remains unknown.

## How the table works

Pick a position in space. Give each cell a probability equal to its local share under a smooth sampling density. A theorem for Gaussian partitions gives a perimeter bound from a competition among labels. The winning probability of each label must be right. Its chance to win **at a particular time** can change.

Split the waiting time of an exponential clock into 50 equally probable intervals. Decompose a three-dimensional Gaussian into a mixture of uniform balls and split their radii into 50 equally probable bands. Each row of the table assigns a distribution of radii to one time interval. Near cells can count more early in the race. The entries are integers in billionths of the rate.

- In [allocation.txt](allocation.txt), the rows and columns all sum to one after scaling. Every label retains its correct Gaussian probability.
- In [free.txt](free.txt), only the rows must sum to one. The new spatial density requires moving the points of the original Gaussian. The upper bound for the resulting area factor is **1.024125381010**.
- [Assignment costs](../assignment/assignment.pdf) give a further gain. Balls separately give a favorable score for each cell, but they cannot all fit together. The mixed estimate in Section 3 of [the second paper](radialmap.pdf) retains part of this loss for the two tables.

The layer paper also gives converging finite tests for the best bound among the specified couplings at a fixed scale. Exact optimization of this family would still leave a separate geometric question about its sharpness for actual foams.

## Reproduce the lower estimates

Use Python 3.11 or newer with assertions enabled from the project root. Keep each transcript in the same order as the corresponding program.

```sh
python3 -B investigations/transportclock/verify.py
python3 -B investigations/transportclock/free.py
python3 -B investigations/transportclock/cost.py
python3 -B investigations/assignment/check.py
python3 -B investigations/transportclock/gain.py
python3 -B investigations/layercheck/certify.py
python3 -B investigations/layercheck/certify.py --free
```

The last two runs require a C++17 compiler with 128-bit integers. All other checks in this block use the standard library alone. The first three reuse the normal and logarithm routines in [offsets/check.py](../offsets/check.py). The two final programs use a separate implementation. The combination program uses conservative printed constants as inputs, so the individual score and cost verifications are essential.

| Calculation | Certified result | Record |
| --- | ---: | --- |
| Balanced matrix, two lower chords | Full density above 5.178702815699 | [Log](verification.txt) |
| Free matrix, two lower chords | Numerator above 5.305131527638 | [Log](numerator.txt) |
| Upper bound on radial cost | 1.024125381010 | [Log](cost.txt) |
| Geometric loss for disjoint labels | Mean deficit at least 0.000160931136 | [Log](../assignment/verification.txt) |
| Balanced matrix, independent thresholds | Full density above 5.178816464223 | [Log](../layercheck/transcript.txt) |
| Free matrix, independent thresholds | Numerator above 5.305181159430 | [Log](../layercheck/free-transcript.txt) |
| Free matrix after cost and geometric gain | Full density above 5.180253 | [Log](gain.txt) |

The two free-matrix numerators are dimensionless inputs to the estimate. They must be divided by the area factor before comparison with a cell perimeter. The proof by lower chords alone gives **5.180205** with the geometric term. The independent quadrature makes **5.180206** possible even without that term.

The [Lean module](../../formal/Layers.lean) checks the finite algebra, signed chord inequalities and conditional lower endpoints using the conservative inputs. Its last comment gives the replay for all 5,000 table entries. [Axiom report](../../results/lean-layers.txt). The Gaussian theorem, rearrangement, area formula, packing argument and quadrature estimates are mathematical inputs to this module.

## Repeat the exploratory search

The floating-point search requires NumPy and SciPy. On the reference run NumPy 2.5.5 and SciPy 1.18.1 reproduced every entry. A solver difference on another machine can change the proposed matrix. The integer checks read the archived candidates directly.

```sh
./run investigations/transportclock/search.py
./run investigations/transportclock/free_search.py
```

Compare [the balanced run](search.txt) and [the free run](free_search.txt). The search maximizes a numerical integral by repeated linearization. One step solves a linear assignment for the balanced matrix or selects a single band per row for the free matrix. The reference code prints the maximum integer difference from the archived data and leaves both files untouched. Only the arithmetic and analysis above provide certified bounds.
