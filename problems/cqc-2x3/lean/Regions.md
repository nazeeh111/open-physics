# Closed-region information inequalities at every rank

Write $G=I(A:B)-I(Q_A:Q_B)-I(R_A:R_B)$ in bits. The inputs are an
arbitrary positive semidefinite complex $6\times6$ matrix of trace one
and two pairs of projective bases, mutually unbiased within each party.
Let $x\le z$ be the absolute qubit means in increasing order. In each
setting the signed mean is the probability of the first qubit outcome
minus that of the second.

[ClosedSmallProved](certificates/CQC/ClosedSmallProved.lean) and
[ClosedCapProved](certificates/CQC/ClosedCapProved.lean) prove
$G\ge0$ and classify equality for $z\le1/5$ and $z\ge1999/2000$,
respectively. Both thresholds are included. Equality holds exactly for
products or a [record](CQC/CoverRecord.lean) in one of the two settings.
For $x>0$ only products give equality.

The [relative estimates](ClosedSmall.md) retain the coefficients
$k=1/4000$ on the small square and $k=1/500$ on the cap. In either region

$$
 G\ \ge\ \frac{kx^2(1-z^2)}{1+kx^2(1-z^2)}I(A:B).
$$

The estimate follows from the crossed variance bound on the entire
small square and on the cap for $x>0$. At $x=0$ the relative estimate
reduces to the sign assertion. No strictly positive lower bound on the
spectrum is assumed. The [white-noise argument](ClosedSmall.md) stays
inside the closed square. The [cap argument](CapBoundary.md) also
uses a rotation at the lower boundary.

The [positive-support formulation](Support.md) spells out the Born-table and
spectral sums in bits, including empty columns and zero eigenvalues.

## What the joint theorem assumes

[SpecialRegions](certificates/CQC/SpecialRegions.lean) supplies the ten
[small-square comparisons](SquareProof.md) and two [cap endpoints](CapProof.md)
to the [global deduction](Tiles.md). In `CQC.Cover.Application` the theorems
`all_from_rectangle_inputs`, `relative_from_rectangle_inputs` and
`cqc_bits_from_rectangle_inputs` retain precisely two comparison premises
in addition to the state and bases.

* `AtomTests` requires the [77 fixed comparisons](RectCatalog.md).
* `TileConditions` requires the [scalar tests](CQC/AssembleCertificate.lean)
  uniformly on the specified tiles.

[AllFixed](certificates/CQC/AllFixed.lean) applies the [77 proofs](FixedComparisons.md)
to discharge `AtomTests`. Its conclusion still assumes `TileConditions`.
The unrestricted [paper](../paper/cover.pdf) uses separate
[exact arithmetic checks](../checks/cover/README.md).

## Replay

The [driver](certificates/regional_replay.py) regenerates the inputs in
a new directory and checks 260 Lean modules. From the pinned Lean project
with the dependencies installed, use Python 3.10 or newer.

~~~sh
lake build CQC.GramLift CQC.WeylRecords CQC.WeylSquareCheck
lake build CQC.TileTarget CQC.CapClassification CQC.ClosedSmall
out="$(mktemp -d)"
lake env python3 -B certificates/regional_replay.py "$out/regions"
cat certificates/cap-axioms.txt certificates/square-axioms.txt \
    certificates/cap-rank-axioms.txt certificates/square-rank-axioms.txt \
    certificates/regional-axioms.txt > "$out/expected.txt"
cmp "$out/regions/reports.txt" "$out/expected.txt"
~~~

The [five small-square reports](certificates/square-rank-axioms.txt)
cover the variance bound, relative bound, sign, off-axis product criterion
and full equality classification. The [last four reports](certificates/regional-axioms.txt)
cover the relative cap estimate and the three conditional conclusions.
A dependency report records the logical axioms used. The arguments of
each theorem are part of its type.

Nazeeh Abdul-Hadi directed the investigation. Codex developed the
density-matrix reduction, entropy estimates, singular limits and cap
rotation in one development, and the integer certificates, signed
trace comparisons, all-rank square application and relative bounds
in the other. Both developments derived the white-noise argument.
