# The ten small-square comparisons

[SquareProved](certificates/CQC/SquareProved.lean) assembles the ten
integer certificates into the small-square input of the
[all-rank reduction](CQC/TileTarget.lean). The regional conclusion is
`CQC.Cover.Weyl.small_region`, with coefficient $1/4000$ for
$0\le x\le z\le1/5$. The argument uses no lower spectral bound on the
qutrit density. The [closed square theorem](Regions.md) applies this
result to all ranks, including the boundary.

## Finite tests

The two parameters at a vertex are

| $i$ | $L_i$ | $G_i$ |
| ---: | ---: | ---: |
| 0 | $1$ | $0$ |
| 1 | $41/40$ | $0$ |
| 2 | $1$ | $87/10000$ |
| 3 | $41/40$ | $87/10000$ |

We use the same [vertex definitions](CQC/SmallCorners.lean) for each
order of the scores. In [the unit-mean reduction](SquareTrace.md),
write $P_{ij}$ for `Square.target i j`. The two orders enter additively,
so one shared polynomial and six increments suffice.

$$
 P_{ij}=P_{00}+(P_{i0}-P_{00})+(P_{0j}-P_{00}).
$$

All seven expressions are checked as trace identities. Summaries of
the underlying trace words are evaluated at the actual qutrit Fourier
coefficients. For each $0\le j\le i<4$ the trace list represents
$-mP_{ij}$ with a positive integer $m$ common to all ten comparisons.
Its summary negates this value and sums over the 36 reflections and
translations. The resulting real part is $36m\operatorname{Re}P_{ij}$.

Four positive forms are checked at each vertex. The original 75-column
forms have singular directions. A certificate proves positivity on
64 coordinates and checks the full 75-column form by a congruence.
Each additional term is a multiple of one of the two centering equations.
Thus the four form summaries and the two centering summaries together
have nonpositive real part. Their sum cancels the trace summary by
an exact integer identity. This proves $\operatorname{Re}P_{ij}\ge0$.

The result of the ten checks is `CQC.Cover.Weyl.Square.all_vertices`.
The [unit-mean theorem](CQC/WeylSquare.lean) treats signed nonzero
means by homogeneity and zero means by continuity, including the
case where both vanish. The [regional argument](CQC/SmallRegion.lean)
uses the resulting `SmallChecks` without any residual numerical premise.

## Reproduction

Use the pinned Lean project with Python 3.10 or newer. With the
dependencies installed, run the following from the Lean directory.

~~~sh
lake build CQC.GramLift CQC.WeylSquareCheck
out="$(mktemp -d)"
lake env python3 -B certificates/square_replay.py "$out/square"
cmp "$out/square/reports.txt" certificates/square-axioms.txt
~~~

The [driver](certificates/square_replay.py) reconstructs 197 modules
from the [original archive](../checks/cover/small.gz). The
[source list](certificates/square-source.sha256) fixes their order and
contents. The driver checks these files and then the assembly theorem.
The [dependency report](certificates/square-axioms.txt) records the
printed declarations. Adding `--generate-only` checks source reproduction
without running Lean.

Nazeeh Abdul-Hadi directed the investigation. Codex formalized the proof
with one development supplying the small-square physical and scalar
estimates and the other supplying the signed reduction, exact Gram
checks and coefficient identities. The witnesses are those of
[Appendix B](../paper/cover.tex).
