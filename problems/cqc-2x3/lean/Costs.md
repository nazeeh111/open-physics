# Auxiliary costs on the recorded rectangles

[The two remaining types of estimate](CQC/LastTests.lean) · [Exact control replay](certificates/cost_controls.py) · [Lean audit](CostAcceptance.lean) · [Dependency report](cost-axioms.txt)

For the unbounded systems, the [moment reduction](Fifth.md) retains two additional estimates. They are the tail weight bound and inequality (25) with the budget $\kappa\lambda$ in Section 5.3 of the [paper](../paper/cover.pdf). Both have finite integer tests on the original rectangles.

## Tail weight

Write $x,z$ for the ordered means and $X,Z$ for their respective upper endpoints on one rectangle. For a spectral pivot $p$ the scale of the second observable equals $(1-p)/(1-z)$ when $z\le p$, and $(1+p)/(1+z)$ otherwise. It lies in $[0,1]$. In the coefficient $\theta$ the squared scale multiplies the product of two nonnegative numbers, namely the lower diagonal vertex weight and the mixed coefficient of the comparison. Replacing the squared scale by one therefore gives an upper bound $\bar\theta$.

The expression

$$
 h=\frac32\left(\theta(1+2x/3+x^2)
          +\frac32\beta(1+x)^2(1+z)^2+x^2\xi\right)
$$

increases weakly when $(x,z,\theta)$ is replaced by $(X,Z,\bar\theta)$. The resulting bound is linear in the three interpolated coefficients. Four corner checks at those same upper endpoints give $h\le 1/5$ throughout the rectangle. [Integer conversion](CQC/TailWeightCheck.lean) uses the common positive denominator $4ABM^4$ with $A=10^{13}$, $B=10^{11}$ and $M=10^8$. [Interpolation](CQC/TailWeightWhole.lean) includes the boundary $x=0$.

## The unrestricted ceiling

With the zero-based coefficient indexing of the verifier, put $a=D_{12}$, $g=D_{15}$ and let $f$ denote trial parameter 2. We need

$$
 \bigl(|g|+|a-zg|+|x(f-g)|+|x(zg-a-zf)|\bigr)^2\le\lambda\kappa.
$$

The [first varying entry](CQC/CeilingPivot.lean) has one spectral denominator. The second entry has two factors of that denominator, as in the [forward moment test](Fifth.md). With $P=M(1+z)$ and $Q=M(1-z)$, multiply the four arguments of the absolute values and the two diagonal entries by $M^2ABP^2Q^2$. This is positive on the domain in use. The [expanded numerators](CQC/CeilingInput.lean) have degree at most two in the normalized horizontal coordinate $u$ and at most six in the normalized vertical coordinate $v$. After homogenization each is a sum of 21 integer coefficients against the same nonnegative weights

$$
  (1-u)^{2-i}u^i (1-v)^{6-j}v^j,\qquad 0\le i\le2,\quad 0\le j\le6 .
$$

At a control write $s$ for the sum of the four absolute values, $l$ and $k$ for the two diagonal entries. Test $l>0$ and $s^2\le lk$. These imply $2ts\le t^2l+k$ for all $t\ge0$. Sum with the displayed weights and use the triangle inequality on each component. The sum of the first diagonal entries is positive because at least one weight is positive. Taking $t$ equal to the resulting sum of absolute values divided by that positive diagonal entry proves the desired bound.

Lean checks the [scalar implication](CQC/CeilingSum.lean), [homogeneous multiplication](CQC/CeilingLinear.lean), [bivariate expansion](CQC/CeilingTensor.lean) and [application to the exact input](CQC/CeilingGrid.lean).

## Reproduction and scope

```sh
lake build CQC.LastTests
lake env lean -DwarningAsError=true CostAcceptance.lean > cost.actual
cmp cost.actual cost-axioms.txt
python3 -IB certificates/cost_controls.py ../checks/cover/tiles
```

The Python replay checks all 10,101 controls for the 481 unrestricted rectangles. It compares the expanded expressions against direct rational evaluations at 1,443 points and rejects a zero pivot and an oversized mixed term. The 280 tail cases are independently checked by taking separate maxima of the three coefficients.

The Lean theorem `forms_and_support` assumes the integer tests on the supplied records. After those tests, the two remaining predicates are `Across L Entry.Forms` for the main matrix inequalities and `Across L Entry.Supports` for the scalar disk estimates. These are uniform inequalities at real points. Neither is implied by the 1,443 spot comparisons.
