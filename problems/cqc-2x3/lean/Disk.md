# Supporting the scalar cost on the disk

[Paper, Section 6](../paper/cover.pdf) · [Polynomial enclosures](CQC/VerticalEnclosures.lean) · [Acceptance](DiskAcceptance.lean) · [Axiom report](disk-axioms.txt)

The rectangle proof needs a global support inequality for the entropy cost at one proposed contact $(X,Z)$, with $Z>0$ and $X^2+Z^2<1$. Lean proves the normalization, the supporting-line tests below, the polynomial series and their geometric error estimates. The remaining application must select valid tests and bound their inputs over each interval of the certificate.

## Exact support, including vanishing variables

Write $c=79/100$ and $R_r(t)=(1-rt)^{-1}$. In [VerticalKernel](CQC/VerticalKernel.lean) and [VerticalMean](CQC/VerticalMean.lean), $r$ is the square of a uniform variable on $[0,1]$. Define

$$
\begin{aligned}
D(a,b)&=\mathbb E_r\,r\left[R_r(a) R_r(a+b)-cR_r(b)\right],\\
K(s,b)&=\int_0^1D(ps,b)\,dp,\\
W(s,b)&=\int_0^1\mathbb E_r\,r\left[R_r(ps+b)^2-cR_r(b)^2\right]\,dp .
\end{aligned}
$$

[VerticalIntegral](CQC/VerticalIntegral.lean) proves $7/100\le K\le W$ for $s,b\ge0$, $s+b<1$. For any $v\ge0$ with $s+v<1$ it proves

$$
 b K(s,b)+(v-b)W(s,b)\le vK(s,v).
$$

The pointwise kernel remainder before averaging is
$$
(v-b)^2 r^2\left[R_r(a+b)^2R_r(a+v)-cR_r(b)^2R_r(v)\right]\ge0.
$$
All denominators are positive on the integration domain. In particular the proof applies at coincident points. [VerticalCost](CQC/VerticalCost.lean) identifies the corrected cost with $u^2v^2K(u^2,v^2)$ by evaluating the integrals. The equality is obtained without dividing by $u$ or $v$.

After writing $v=Zy$, the difference between the weighted cost and the proposed support is exactly $Z^2 E(u,y)$ with

$$
E(u,y)=h u^2 y^2 K(u^2,Z^2y^2)-2T(u)y+B(u).
$$

The functions $T,B$ and the two contact slopes are explicit in [Shape](CQC/VerticalCost.lean). The theorem `Shape.sufficient` converts nonnegativity throughout the rescaled open disk into the support required by the signed matrix trial.

## Testing the contact

* [VerticalNear](CQC/VerticalNear.lean) applies the true tangent to the variable $Z^2y^2$. At a pivot $r_0$ the test takes identities $E(u,r_0)=a^2L$ and $hu^2r_0W(u^2,Z^2r_0^2)-T(u)=aC$. The conditions $L\ge0$ and $C^2\le Lhu^2W(u^2,Z^2r_0^2)$ imply nonnegativity on the allowed vertical line. No cancellation of $a$ is needed.
* [VerticalShift](CQC/VerticalShift.lean) proves the corresponding rule with $r_0=1+d(u-X)$, a reflection inequality and a test to move the argument to the right. The divided differences are specified by identities, which remain meaningful at $u=X$. Bounds for the input divided differences must still be supplied.
* [VerticalFar](CQC/VerticalFar.lean) uses an affine lower bound on $vK(s,v)$, reducing the test to a quadratic on the vertical interval. It verifies a nonnegative multiplier, a length bound, an endpoint bound and a constant bound as separate sufficient tests.

## Finite tangents beyond the convergence region

For $n\ge0$ set $C_n(a,b)=\sum_{i=0}^n a^i b^{n-i}$. With $r=s+t$ the summands are

$$
\begin{aligned}
k_n(s,t)&=\frac{[C_n(t,r)+C_n(s,r)]/(n+2)-ct^n}{2n+3},\\
w_n(s,t)&=\frac{C_n(t,r)-c(n+1)t^n}{2n+3}.
\end{aligned}
$$

Here the subscript denotes a single term, with $n=j-1$ in the paper. The [integrated powers](CQC/VerticalPowers.lean) and [polynomial identities](CQC/VerticalPolynomial.lean) show that these are polynomial values on both axes. The zeroth terms are $7/100$, the exact values at the origin.

[VerticalSeries](CQC/VerticalSeries.lean), [VerticalCoefficients](CQC/VerticalCoefficients.lean) and [VerticalOutside](CQC/VerticalOutside.lean) integrate the nonnegative geometric expansions. Each summand is bounded above by $(s+t)^n$. Thus if $0\le s+t\le R<1$ with $s,t\ge0$, each of the two sums lies between its first $N$ terms and that partial sum plus $R^N/(1-R)$. [VerticalTail](CQC/VerticalTail.lean) obtains the upper bound by subtracting the series from its majorant.

For the finite tangent inequality the pivot $t$ can be **any** nonnegative real number. [VerticalChord](CQC/VerticalChord.lean) compares powers by finite geometric sums. [VerticalTruncate](CQC/VerticalTruncate.lean) integrates the comparison and sums the first $N$ terms. With $K_N,W_N$ the partial sums, the result is

$$
t K_N(s,t)+(v-t)W_N(s,t)\le v K_N(s,v)\le vK(s,v)
$$

for $s,v\ge0$ and $s+v<1$. Only the final inequality uses convergence. This distinction is essential if $s+t\ge1$. The acceptance file exercises that case at $s=1/2$, $t=2$, and also verifies the two first-degree polynomials.

## Replay and scope

~~~sh
lake build CQC.VerticalEnclosures
lake env lean -DwarningAsError=true DiskAcceptance.lean > disk-check.txt
cmp disk-check.txt disk-axioms.txt
~~~

The tests are sufficient implications. The choice of which test succeeds, bounds on derivatives or divided differences, specialized expansions near the circle, and the interval computations on the cover remain separate obligations. See [the comparison proof map](Comparisons.md) for the role of the disk estimate.

Nazeeh Abdul-Hadi directed the investigation. Codex developed and tested this part of the Lean formalization, using the shared [signed trial](Trials.md) and [discarded-coordinate](Hidden.md) proofs. The normalization and tests follow the [manuscript](../paper/cover.tex).
