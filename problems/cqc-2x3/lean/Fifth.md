# The forward unrestricted moment matrix

[Affine trials](Corner.md) · [Integer data](Records.md) · [Remaining conditions](CQC/FifthRest.lean) · [Dependency report](fifth-axioms.txt)

The forward unrestricted trial contains one non-affine entry. With zero-based matrix indices its value is

$$
 (V_1)_{02}=\frac{100}{79}D_{15}-\frac{j_2}{3}.
$$

The [catalogue identities](CQC/FifthLabels.lean) express $D_{15}$ using the lower diagonal component $d_i$ of each interpolated weight. The relevant first-coordinate degree is two, and the spectral factor also occurs squared. The same identities prove nonnegativity of the mixed coefficient in both the unrestricted and tail systems, since all 33 catalogue coefficients used there are nonnegative.

## Two spectral denominators

Let $u,v\in[0,1]$ be the normalized coordinates. At fixed $v$ the unnormalized moment matrix is affine in $u$, so it suffices to work on each of the two edges $u=0,1$. Let $M=10^8$, $A=10^{13}$ and $B=10^{11}$. The spectral coordinate $z$ runs from $\ell/M$ to $h/M$. Write $P=M(1+z)$ and $Q=M(1-z)$. Both are positive on the part of the rectangle used by the theorem.

For each active label the pivot $p_i/M$ is at or beyond an endpoint of that interval. At a vertex the raw lower weight is $d_i$ in units $1/B$, and the catalogue entry is $c_i$ in units $1/A$. Form

$$
 L=\sum_{p_i\le\ell} d_i c_i(M+p_i)^2,\qquad
 H=\sum_{p_i>\ell} d_i c_i(M-p_i)^2 .
$$

Interpolate each of $L,H$ linearly along the edge. In the second sum either $h\le p_i$ or the weight vanishes. The [pivot proof](CQC/FifthPivots.lean) includes equality at both endpoints. The [edge identity](CQC/FifthEdge.lean) gives

$$
 D_{15}=\frac{1}{AB}\left(\frac{L}{P^2}+\frac{H}{Q^2}\right).
$$

## Six integer controls per edge

Multiply the full matrix by $237ABP^2Q^2$. Each ordinary raw entry $y$ becomes $237A y P^2 Q^2$. The special entry becomes

$$
 300(LQ^2+HP^2)-79A y_{10}P^2 Q^2 ,
$$

where the raw parameter $y_{10}$ gives $j_2=y_{10}/B$. Express each affine factor as a homogeneous polynomial of degree one in $(1-v,v)$. Multiply the two cubic terms by $((1-v)+v)^2$ to give degree five. All six coefficient matrices are integral. Their coefficients include the binomial factors. Thus the representation uses $(1-v)^{5-i}v^i$ without a further factor.

[Polynomial multiplication](CQC/FifthControls.lean) and the [control formulas](CQC/FifthRow.lean) are explicit. The [linear combination rule](CQC/FifthCombine.lean) preserves both signed inequalities and strict positivity of the trial height, since all six scalar weights are nonnegative and at least one is positive. The [normalization proof](CQC/FifthNormalize.lean) divides out the common scale and interpolates between the two edges. This proves the full moment condition throughout the region whenever the integer tests pass.

## Verification

From the Lean directory, run the following with the pinned dependencies.

```sh
lake build CQC.FifthRest
lake env lean -DwarningAsError=true FifthAcceptance.lean > fifth.actual
cmp fifth.actual fifth-axioms.txt
python3 -IB certificates/fifth_moments.py ../checks/cover/tiles
```

The [independent replay](certificates/fifth_moments.py) uses ordinary convolution of five linear factors and fraction-free elimination of the five by five matrices. It checks $481\cdot2\cdot6\cdot2=11{,}544$ positive definite matrices. The [Lean audit](FifthAcceptance.lean) covers the general implication from integer tests. The [conclusion](CQC/FifthRest.lean) still requires the main matrix inequalities, disk estimates, unrestricted ceiling and tail weight bound.
