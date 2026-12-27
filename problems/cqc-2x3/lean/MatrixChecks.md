# Uniform matrix tests on a rectangle

[Exact reduction](MatrixReduction.md) · [Dyadic arithmetic](Grid.md) · [Theorem list](MatrixCheckAcceptance.lean) · [Axiom report](matrixcheck-axioms.txt)

For an [entry](CQC/TileEntry.lean) $r$, the Boolean [check](CQC/BoundRoute.lean) takes a binary tree of cuts with expansion lengths and pivot orders at the leaves. Lean proves

$$
  \operatorname{corners}(r)=\mathrm{true}\ \land\
  \operatorname{check}(r,p)=\mathrm{true}
  \quad\Longrightarrow\quad
  r.\mathrm{Throughout}(\mathrm{Entry.Matrices}).
$$

The conclusion covers every admissible real point of the rectangle. The [whole-cover theorem](CQC/BoundRoute.lean) takes the existence of successful trees for the recorded entries as a hypothesis. It also requires the disk estimates and the discrete tests. This file describes the proof of the implication. It makes no assertion of a successful numerical run on the entire cover.

The [full input table](MatrixArchive.md) has passed a separate integer sweep and a Lean check of its dimensions. The [replay instructions](MatrixTrials.md) give the checked domain examples, proposal generator and an independent integer implementation of the matrix tests.

## Coordinates and enclosures

The two interpolation coordinates range over the closed unit square. [Splitting a cell](CQC/JetTree.lean) includes the common edge in both children. [BoundLeaf](CQC/BoundLeaf.lean) converts leafwise statements into a statement for the square and restricts to $0<x\le z$ and $x^2+z^2<1$, where $x,z$ are the ordered absolute qubit means. The fair case $x=0$ has a [separate proof](Sector.md).

Each [enclosure](CQC/JetCarrier.lean) pairs an integer quadratic polynomial and an error interval with its real value at *every* represented point. [BoundInput](CQC/BoundInput.lean) puts the interpolated parameters, the two qubit means and the comparison matrices on this same domain. Thus, for example, the variable entry used in the first unrestricted moment matrix is the same entry used in its cancellation.

For each active atom, the [scale test](CQC/JetRatio.lean) checks the relevant branch of the spectral scale and verifies safe interval division. The [bounded family](CQC/JetBoundedAtoms.lean) includes both orientations. In the [unrestricted family](CQC/JetFreeAtoms.lean), the sum of the degrees of the first feature selects one of three signed moment weights. A weight that is zero at all four vertices gives an identically zero contribution.

The [curvatures](CQC/MatrixCurvature.lean) and [mixed score](CQC/MatrixW.lean) use finite sums with a one-sided [remainder bound](CQC/MatrixSeries.lean). For a nonnegative argument bounded above by $r<1$, that bound is $r^n/(1-r)$. In the curvature calculation the argument is the square of the relevant qubit mean. For the mixed score the radius bounds $x^2+z^2$. The tests require a strict upper bound below one. They work at zero radius and permit any finite truncation length.

## Cancellation before enclosure

In the trial data, a column carries a factor $a/h$ and a moment matrix carries $a^2/h$, where $h>0$ is the trial height. [RawLifts](CQC/RawLifts.lean) and [RawPlan](CQC/RawPlan.lean) cancel $h$ before interval multiplication. The bounded trials have $a=1$. In the other two systems $a=x$.

In the forward unrestricted trial, subtracting the leading square and leading row leaves a factor $x^2$ in both expressions. In the reverse trial the initial form contains $x^2$ and the row contains $x$. The polynomial identities are proved in [UnitFirst](CQC/UnitFirst.lean) and [UnitScale](CQC/UnitScale.lean). Only the [identification with the normalized expressions](CQC/UnitElim.lean) divides out these factors.

The first unrestricted matrix also contains the credit $\xi=b/x^2$. In the second matrix the two terms containing $\xi$ [cancel](CQC/UnitStrip.lean). In the first, write $D_x=\operatorname{diag}(1,x,1,1,1)$ and let $e$ be the second coordinate vector. The [congruence calculation](CQC/UnitCredit.lean) is

$$
 D_x\left(A+\tfrac32\xi ee^T\right)D_x
   = D_x A D_x + \tfrac32 b ee^T.
$$

The checker uses the numerator $b$ directly. This avoids evaluating a reciprocal on a closed cell that touches $x=0$.

## Certification

Each leaf checks two symmetric matrices by the nine [Bernstein controls](CQC/JetMatrix.lean) of each quadratic enclosure. The pivot list must include every coordinate and every lower pivot bound must be strictly positive. The proof recovers the upper triangle by symmetry. The exact row deletions and the nonzero diagonal rescaling are justified separately in [MatrixReduction](MatrixReduction.md).

| Trial | Dimensions | Construction | Uniform conclusion |
|---|---:|---|---|
| Bounded | 5, 9 | [BoundB](CQC/BoundB.lean) | [bounded_checked](CQC/BoundCheckB.lean) |
| Tail | 4, 6 | [BoundTail](CQC/BoundTail.lean) | [tail_checked](CQC/BoundCheckT.lean) |
| Unrestricted | 5, 8 | [BoundFree](CQC/BoundFree.lean) | [unrestricted_checked](CQC/BoundCheckU.lean) |

Run the following in the pinned Lean project.

```sh
lake build CQC.BoundRoute
lake env lean -DwarningAsError=true MatrixCheckAcceptance.lean > matrixcheck.actual
cmp matrixcheck.actual matrixcheck-axioms.txt
```
