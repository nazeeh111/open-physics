# Transferring a rectangle estimate to singular states

[Proof for one record](CQC/ClosedEntry.lean) · [Lean statements](EntryAcceptance.lean) · [Dependencies](entry-axioms.txt) · [Exact regression tests](certificates/fixed_means.py)

An ordinary mixture with the identity shrinks both qubit means. At a lower edge this can leave the rectangle where the estimate is known. The [fixed-means theorem](CQC/FixedMeans.lean) proves that an interior estimate at one pair of means extends to all ranks at that *same pair*. It needs no estimate in a neighborhood of that point.

## Statement for one recorded rectangle

Let $x,z$ be the smaller and larger of the absolute qubit means. Write $G$ for the quantum mutual information minus the sum of the two measured mutual informations in bits, and $V$ for the [variance reserve](CQC/CoverBasis.lean). For each measured qubit score with values $+1,-1$, take the variance of its conditional expectation given the corresponding qutrit readout. Multiply each variance by the squared mean from the opposite setting and add.

An entry satisfies $x^2+z^2<1$ throughout its closed rectangle. Given the fixed [comparison tests](RectCatalog.md) and the [pointwise trial tests](CQC/TileExact.lean) for this entry alone, Lean proves

$$
  V/400000000\le (\ln 2)G,\qquad
  \frac{s}{1+s} I(A:B)\le G,\qquad
  s=\frac{x^2(1-z^2)}{400000000}.
$$

It also proves the original inequality and its equality classification, including $x=0$. The fair case uses the [separate information and equality proofs](Sector.md). Both conclusions include every boundary point of the rectangle and every rank of the joint state. The theorem `Entry.verified_two` supplies the trial premise from the discrete checks, the [matrix tests](MatrixReduction.md) and the [disk support conditions](DiskChecks.md). These are explicit premises. The proof of the transfer does not depend on certificates for other rectangles.

## Keeping both means fixed

Denote the qubit observables by $X,Z$ and their signed means by $a,b$. Mutual unbiasedness gives $X^2=Z^2=I$ and $XZ=-ZX$. Set $T=aX+bZ$. Then $T^2=(a^2+b^2)I$, and

$$
 I+T=\tfrac12(I+T)^2+\tfrac12(1-a^2-b^2)I.
$$

Thus $\sigma=(I+T)\otimes I_3/6$ is positive definite. Tracelessness and $\operatorname{tr}(XZ)=0$ give the same means $a,b$ in $\sigma$. [FixedInterior](CQC/FixedInterior.lean) checks the state and both marginals. For $0<t\le1$, [StateBlend](CQC/StateBlend.lean) proves that $(1-t)\rho+t\sigma$ is an interior state and has the two specified means exactly.

The [spectral continuity proof](CQC/StateLimit.lean) uses a compact set of unitary matrices and eigenvalue lists in $[0,1]^d$. Fix a limiting state and $\epsilon>0$. Pairs whose list entropy differs from its entropy by at least $\epsilon$ form a closed subset of that compact set. Under $(U,p)\mapsto U\operatorname{diag}(p)U^*$ their image is compact. It omits the limiting state because all its spectral resolutions have the same entropy. Hence every sufficiently close density matrix has entropy within $\epsilon$. Repeated eigenvalues at zero are included. The [table limit](CQC/CoverBoundary.lean) bounds each possibly empty column's variance contribution by its total mass. Taking $t=1/(n+1)$ gives the desired inequality by passage to the limit.

## When the smaller mean vanishes

[ClosedAxis](CQC/ClosedAxis.lean) extends the variance bound itself
to $x=0$. If the qubit score with mean zero still varies after
conditioning on the qutrit outcome, its contribution to $V$ can be
strictly positive.

At a point with means $0,z$ in absolute value let $H$ be the right
endpoint of the smaller-mean interval and put $w=\min(H,z)>0$.
Choose a product state whose nonzero signed mean is unchanged
and whose other mean is $w$. It is positive definite because the
upper right corner of the rectangle lies inside the unit disk.
Mixing in a fraction $t$ of this state gives ordered absolute means
$(tw,z)$ for $0<t\le1$, including the possible tie at $t=1$.
The whole path stays in this one rectangle. Continuity of the gap
and of the variance at empty columns gives the estimate at the limit.

The theorem `Entry.quantitative_closed` takes exactly the assumptions
on the comparisons and this rectangle's tests described above.
[The fixed comparisons](FixedComparisons.md) are supplied by
`verified_atoms`. The rectangle still needs its own verification.

## Regression at all four corners

The tests use two blocks of mass $1/2$ on orthogonal qutrit flags and a third block of mass zero. The two qubit states are
$$
  (I+(a\pm1/8)X+bZ)/2 .
$$
Here $X,Z$ are the usual real Pauli matrices. The qutrit settings are the computational and Fourier bases. The states are classical on the qutrit side, a case covered by [mxym, pull request 48](https://github.com/mxym/math/pull/48). They test a singular endpoint, an empty column, and a fixed-mean path.

The coordinates use both signs of both endpoints on each axis of the first B01 rectangle. Each of the 16 choices is checked at $t=0,2^{-24},1/2,1$. The script checks the basis Gram matrices, overlaps, positive block determinants, zero blocks, trace, rank, and both means. It omits the zero block from entropy sums. If $p_j$ and $c_j$ are the flag masses and conditional first means, then
$$
 (\ln 2)G=\sum_{j:p_j>0}p_j\bigl[L(c_j^2+b^2)-L(c_j^2)\bigr]
      -L(a^2+b^2)+L(a^2),
 \qquad L(s)=\sum_{k\ge1}\frac{s^k}{2k(2k-1)}.
$$
Indeed the flag entropy cancels from the quantum mutual information, the first readout recovers the flag, and the second qutrit readout is independent of the qubit. The series follows by integrating the power series of the inverse hyperbolic tangent. After $n$ terms the positive remainder is bounded by $s^{n+1}/((2n+2)(2n+1)(1-s))$. All rank-four endpoints have $G>1/10000$ bit. At $t=1$ the state is a product. These checks use exact rational intervals and are separate from the Lean proof.

## Replay

```sh
lake build CQC.ClosedAxis
lake env lean -DwarningAsError=true CQC/ClosedAxis.lean > closed.actual
cmp closed.actual closed-axis-axioms.txt
lake env lean -DwarningAsError=true EntryAcceptance.lean > entry.actual
cmp entry.actual entry-axioms.txt
python3 -IB certificates/fixed_means.py ../checks/cover/tiles
```
