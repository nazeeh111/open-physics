# From interval tests to disk support

[Proof map](Cover.md) · [Scalar inequality](Disk.md) · [Contact estimates](Contact.md) · [Recorded coefficients](Records.md) · [Lean checks](DiskChecks.lean)

## What the checker proves

For a record $r$, let $P_r(u,v)$ mean that each prescribed trial supports the corrected entropy on its entire open disk. The two coordinates $u,v$ specify a point in the *record rectangle*. The trial is tested on a second pair of coordinates, denoted below by $\xi,y$. These are independent universal quantifiers.

[DiskCover](CQC/DiskCover.lean) proves the following implication in the namespace `CQC.Cover.Boxes.Recorded.Sweep`.

~~~lean
supports
    (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (h : verify r p = true) : r.Throughout Entry.Supports
~~~

The row hypothesis is the existing degree-five matrix test for the unrestricted family. Here it supplies the locations of active spectral pivots. The corollary `across` uses the recorded numerical hypotheses and one passing list of certificates per visit to prove `Across it Entry.Supports`. The list length is checked before pairing entries and certificates. A shorter list cannot discard a trailing record.

This implication separates the analysis of the disk from the other hypotheses of [two_tests](CQC/MatrixEntry.lean). Applying it to the entire itinerary requires passing certificates for all required records. The independent exact calculation in the [paper](../paper/cover.pdf) uses the [C++ implementation](../checks/cover/disk.hpp).

## Geometry and scales

[DiskSweep](CQC/DiskSweep.lean) takes a binary subdivision of $[0,1]^2$ and a second subdivision of $[-1,1]$ for each leaf. The latter covers $\xi$, since the disk condition implies $\xi^2\le 1$. Both children contain the cut. At a leaf all input polynomials are evaluated at the same normalized point of a three-dimensional cube. This also works when an interval has width zero. The test for each $\xi$ covers every admissible $y$ analytically. Each trial order can use different subdivisions. The tail family requires only the reverse order.

Write $X,Z$ for the contact point, $Z>0$, and $s=X^2$, $t=Z^2$, $w=\xi^2$, $a=\xi-X$. In the notation of [VerticalCost](CQC/VerticalCost.lean) the desired inequality is

$$
 E=h w y^2 K(w,t y^2)-2Ty+B\ \geq\ 0,\qquad w+t y^2<1,
$$

where

$$
\begin{aligned}
 \delta&=X(hW(s,t)+q)-p_1,\\
 T&=\xi(hXW(s,t)+qa)-\delta a,\\
 B&=2T-hsK(s,t)-2hXD(s,t)a-a^2\Pi(a).
\end{aligned}
$$

[DiskScale](CQC/DiskScale.lean) proves that multiplying the four coefficients $h,q,p_1,\Pi$ by the same positive factor multiplies $E$ by that factor. [DiskBounded](CQC/DiskBounded.lean) uses the factor $Z^2$ for a bounded trial. The reverse trial of a limiting system instead cancels a common factor algebraically at positive smaller mean $x$. Its mismatch $\delta$ vanishes identically. No interval containing zero is inverted.

For the first unrestricted trial [DiskFreeEntry](CQC/DiskFreeEntry.lean) computes $(1-z^2)D_{1,2}$ of the mixed atom, where $z$ is the larger mean. After separating the two possible sides of a spectral pivot, the two denominators $1+z$ and $1-z$ cancel against $1-z^2$. The remaining terms are products of linear factors and bilinear patches of integer vertex sums. [DiskUnbounded](CQC/DiskUnbounded.lean) proves the matching coefficient formulas, including the exact zero mismatch. The argument uses $0<x\le z$ and $x^2+z^2<1$. The global rank and boundary argument remains the one in [Cover](Cover.md).

## Bounds checked at a leaf

[DiskTable](CQC/DiskTable.lean), [DiskEnclose](CQC/DiskEnclose.lean) and [DiskDiff](CQC/DiskDiff.lean) use finite recurrences for the three costs and the first and second divided differences. The enclosures include rounding and truncation errors. For a radius bound $R<1$, a cost truncated after $n$ terms has remainder in $[0,R^n/(1-R)]$. The first difference uses a separate slope remainder. The second differences used as lower bounds have nonnegative omitted terms. All the recurrences are polynomial even at coincident arguments.

### Away from contact

For a fixed vertical pivot $b\ge 0$, [DiskChord](CQC/DiskChord.lean) bounds $W_n(w,b)$ below by its tangent in $w$ and bounds $b(W_n-K_n)(w,b)$ above by a chord. [DiskStrip](CQC/DiskStrip.lean) checks both affine comparisons at the two endpoints with outward arithmetic. This yields numbers $L(w),P(w)$ such that

$$
 L(w)v-P(w)\le vK(w,v),\qquad v\ge0,\quad w+v<1.
$$

Only the finite polynomials are evaluated at the proposed pivot. This is why a pivot outside the convergence disk is allowed. With $Y=Zy$, multiplying $E$ by $Z^2$ now reduces the problem to a quadratic in $Y$ on $Y^2\le1-w$. [DiskSafe](CQC/DiskSafe.lean) verifies the multiplier, length and endpoint tests. [DiskFar](CQC/DiskFar.lean) also handles a common factor of $w$ when $\delta=0$.

### Near contact

[DiskNear](CQC/DiskNear.lean) uses the inequalities for $E(\xi,1)$ and the vertical slope in [VerticalCertified](CQC/VerticalCertified.lean). [DiskBonus](CQC/DiskBonus.lean) proves

$$
 y^2 K(w,t y^2)\ge K(w,t)+(y^2-1)W(w,t)
             +(y^2-1)^2(W(w,t)-K(w,t)).
$$

For $0\le r\le1$, a separate slope test at $r$ permits restriction to $y\ge r$. There $(y^2-1)^2\ge(1+r)^2(y-1)^2$. [DiskRatio](CQC/DiskRatio.lean) and [DiskGain](CQC/DiskGain.lean) use this improvement inside the determinant. The [moving tangent](CQC/DiskShift.lean) instead uses $1+d(\xi-X)$ and a second enclosure of the mixed slope. These tests retain the displacement factor at $\xi=X$.

## An independent scalar check

[DiskBand](certificates/CQC/DiskBand.lean) proves a vertical-section inequality for the forward trial of the first B01 record. It holds for every $u,v\in[0,1]$, every $-1/2\le \xi\le-31/64$ and every admissible $y$. The [numerical input](certificates/CQC/DiskSample.lean) is obtained from the actual record, with both parameter intervals left intact.

The [rational check](certificates/disk_sample.py) uses a separate expansion of the binomial powers, four positive terms and an ordinary interval hull of the four vertex values. It uses $T=hsW(s,t)+qa^2+p_1a$ and the direct minorant $K(w,v)\ge 7/100+w/5$. On $12^3$ boxes it verifies

$$
 B\ge 86716490\cdot 10^{-12},\qquad
 h w(69/1000+199w/1000) B-T^2\ge45424\cdot 10^{-12}.
$$

Here $h,T,B$ are in the cleared scale of the bounded trial. Both margins refer to the local quadratic.

## Replay

Run in the pinned Lean 4.19.0 project with its dependencies installed. Use a fresh output directory.

~~~sh
lake build CQC.DiskCover CQC.DiskStripChecks
lake env lean -DwarningAsError=true DiskChecks.lean > disk-checks.log
diff -u disk-checks-axioms.txt disk-checks.log
tmp=$(mktemp -d)
lake env python3 -IB certificates/disk_replay.py "$tmp/sample"
~~~

The [replay](certificates/disk_replay.py) regenerates the records and compares them with the original coefficient arrays. The proof uses the Lean kernel. The Python calculation is an additional readback and does not enter any proof term.

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed the disk checker, the recorded-input transfer and the independent calculations. The checker uses the integral, geometric and recorded-trial proofs from the coordinated Lean development. See the [paper](../paper/cover.tex) and [prior work](../PRIOR.md) for mathematical attribution.
