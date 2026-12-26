# Contact tests without division by the displacement

[Scalar support](Disk.md) · [Moving pivot](CQC/VerticalMoved.lean) · [Acceptance](ContactAcceptance.lean) · [Axiom report](contact-axioms.txt)

These lemmas supply the polynomial estimates of Section 6 of the [paper](../paper/cover.tex). They apply on the open disk. The scalar support at a particular set of coefficients still requires successful inequalities on the indicated domains.

## First differences

Let $F$ be $K$, $W$ or $D$ in [the integral representation](Disk.md), let $F_N$ be the first $N$ terms, and put $r_N=F-F_N$. For $0\le a\le s$, $0\le b\le t$ and $s+t\le R<1$ the formal estimate is

$$
0\le r_N(s,t)-r_N(a,b)\le
(s+t-a-b)\left(\frac{NR^{N-1}}{1-R}+\frac{R^N}{(1-R)^2}\right).
$$

At $N=0$ the first term is zero. [VerticalSlope](CQC/VerticalSlope.lean) proves the increment bound before integration. Its key step bounds the difference of two monomials by the corresponding difference of powers of the sum of the arguments. [VerticalRemainder](CQC/VerticalRemainder.lean) subtracts the series of increments from its geometric majorant. [VerticalDifferences](CQC/VerticalDifferences.lean) carries this argument through the integral in the first variable.

The [recurrences](CQC/VerticalRecurrence.lean) and [first differences](CQC/VerticalFirst.lean) use $n=j-1$ in the paper's notation. [VerticalDivided](CQC/VerticalDivided.lean) supplies, in either order of the endpoints, a scalar $m$ such that

$$
 W(w,t)-W(s,t)=(w-s)m
$$

with $m$ in the computed interval. The same result holds for the second argument. At coincident points an element of the interval suffices because its multiplier is zero. No assertion that every such element is the derivative is needed.

## Lower curvature

[VerticalSecond](CQC/VerticalSecond.lean) constructs the second differences of the powers and the numerator of $K$ by recurrences with no denominators in $w-s$. [VerticalContact](CQC/VerticalContact.lean) proves

$$
(w-s)^2 F_N^* \le wK(w,t)-sK(s,t)-(w-s)D(s,t).
$$

Here $F_N^*$ is the finite sum named `partialSum (horizontal s t w) N`. The corresponding vertical estimate uses the finite sum of `verticalSecond` and the slope $W$. Both follow by summing terms of a nonnegative series. The vertical proof uses the [finite tangent inequality](CQC/VerticalTruncate.lean) to control the subtraction involving $79/100$.

[VerticalCertified](CQC/VerticalCertified.lean) combines these facts at $y=1$. [VerticalMoved](CQC/VerticalMoved.lean) allows a separate truncation length after shifting to $y=1+d(u-X)$. Both proofs preserve the exact contact when $u=X$ or $u=-X$. The moving test also covers a pivot whose square is unchanged by the shift.

[VerticalCurvature](CQC/VerticalCurvature.lean) encloses the reciprocal moments $d(z)$ and $-e(z)$ in the matrix trials by nonnegative series with a geometric tail, including $d(0)=1/3$ and $e(0)=0$.

## Reproduction

~~~sh
lake build CQC.VerticalMoved CQC.VerticalCurvature
lake env lean -DwarningAsError=true ContactAcceptance.lean > contact-check.txt
cmp contact-check.txt contact-axioms.txt
~~~

The tests evaluate both first and second differences at coincident arguments, cover displacements in both directions and check the zero parameters. The proof concerns the bounds used by the local tests. The certificate still has to establish their hypotheses.

Nazeeh Abdul-Hadi directed the research. Codex developed and checked these Lean proofs from the manuscript and its [scalar implementation](../checks/cover/disk.hpp).
