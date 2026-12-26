# Exact interval and matrix tests

[Paper, Sections 6–8](../paper/cover.pdf) · [Interval arithmetic](CQC/DyadicInterval.lean) · [Controls](CQC/JetMatrix.lean) · [Moment example](CQC/TileMomentSample.lean)

This part of the formalization proves rules for checking a scalar or a matrix uniformly over a rectangular cell. It includes a kernel calculation for both trial signs at a vertex of the published data. Proving the [tile conditions](Tiles.md) requires verifying the actual interpolants, matrix conditions and disk tests throughout the cover.

## Rounding and interval semantics

The [integer grid](CQC/DyadicGrid.lean) has unit $D=2^{43}$. An interval $[a,b]$ represents the real numbers between $a/D$ and $b/D$. The implementation uses arbitrary-size integers. It rounds products outwards, takes the hull of all four endpoint products, and permits division only with a proof of positive lower endpoint for the denominator. Negative numerators use floor division. The [tests](GridAcceptance.lean) include the enclosure of $-1/3$ and both signs of a half-unit rounding tie.

A [quadratic polynomial](CQC/JetPolynomial.lean) has a constant, three linear coefficients and six quadratic coefficients. Its [interval remainder](CQC/JetProduct.lean) accounts for every omitted term. With $L_p,H_p$ denoting the sums of absolute linear and quadratic coefficients in stored integer units, set $S_p=|p_0|+L_p+H_p$. Let $E_p$ bound the magnitude of the stored remainder. The symmetric remainder radius for a product is

$$
 \left\lceil\frac{
 L_pH_q+H_p(L_q+H_q)+S_pE_q+(S_q+E_q)E_p+5D}{D}\right\rceil.
$$

The first two terms cover the cubic and quartic products. The next two cover both input errors, including their product. The final $5D$ follows from [ten independent roundings](CQC/JetRounding.lean), each with error at most half an output unit. [Range extraction](CQC/JetBounds.lean) uses nonnegativity of the square monomials. [Input normalization](CQC/JetInputs.lean) permits zero-width intervals.

[Division by an interval](CQC/JetDivide.lean) either multiplies by an enclosure of the reciprocal or divides each coefficient independently and keeps the signed quotient of the old remainder. For the [polynomial reciprocal](CQC/JetInverse.lean), the constant is first made positive and the relative variation $v$ is checked to have lower bound greater than $-1$. The proof uses the exact equality

$$
\frac{1}{1+v}=1-v+v^2-\frac{v^3}{1+v}.
$$

The same check proves that the input cannot vanish.

## The nine controls

At $-1,0,1$ the [quadratic Bernstein weights](CQC/DyadicBernstein.lean) on a coordinate $x\in[-1,1]$ are

$$
 \left(\frac{(1-x)^2}{4},\frac{1-x^2}{2},\frac{(1+x)^2}{4}\right).
$$

They are nonnegative with sum one. They reproduce $x$ using the controls $(-1,0,1)$ and $x^2$ using $(1,-1,1)$. [JetControl](CQC/JetControl.lean) takes the tensor product of the two sets of weights. The third coordinate is excluded by checking that all of its coefficients vanish. The same actual error belongs to the interval added at each control. Consequently every matrix entry is a convex combination with the **same** nine weights, which allows passage to an arbitrary real quadratic form.

[DyadicSchur](CQC/DyadicSchur.lean) proves the Schur step by subtracting a rank-one term. Its pivot row and column vanish. [DyadicEliminate](CQC/DyadicEliminate.lean) checks each pivot on intervals and proves nonnegativity on the set of visited indices. [JetMatrix](CQC/JetMatrix.lean) requires a complete index set for each of the nine matrices. A proposed permutation, or a proposed choice of which factor to divide first, cannot replace the positive-pivot tests. An unsuccessful check is inconclusive about the true sign.

## A test using the archived data

[JetMoment](CQC/JetMoment.lean) and [JetBlock](CQC/JetBlock.lean) connect the two five-by-five matrices to the signed moment inequalities used by the trial. [TileMomentSample](CQC/TileMomentSample.lean) takes the first vertex of the first rectangle in [B01](../checks/cover/tiles/B01.gz), forward trial, with weight $98720227615/10^{11}$. For each sign, the kernel checks all five interval pivots in order $4,3,2,0,1$ and concludes the normalized moment inequalities. Replacing the first diagonal by $-1$ makes the check fail. The [independent reader](certificates/moment_sample.py) reads the integers back, constructs the two exact rational matrices and verifies them in the original index order. This example concerns two matrices at one vertex.

## Replay

~~~sh
lake build CQC.JetInverse CQC.TileMomentSample
python3 -IB certificates/moment_sample.py
lake env lean -DwarningAsError=true GridAcceptance.lean > grid-check.txt
cmp grid-axioms.txt grid-check.txt
lake env lean -DwarningAsError=true GridMomentAcceptance.lean > moment-check.txt
cmp gridmoment-axioms.txt moment-check.txt
~~~

The [grid report](grid-axioms.txt) and [moment report](gridmoment-axioms.txt) give the checked dependencies. The interval and arithmetic proofs follow the archived [interval](../checks/cover/interval.hpp) and [matrix](../checks/cover/matrices.hpp) tests. Nazeeh Abdul-Hadi directed the investigation. Codex implemented and checked the formalization and rational readback.
