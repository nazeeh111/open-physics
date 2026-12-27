# From interval tests to disk support

[Proof map](Cover.md) · [Scalar inequality](Disk.md) · [Contact estimates](Contact.md) · [Recorded coefficients](Records.md) · [Lean checks](DiskChecks.lean) · [Subdivisions for all 1,753 rectangles](DiskArchive.md)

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

### Near the coordinate axes and the rim

With $\delta=0$, write $H=hXW(s,t)+qa$, so that $T=\xi H$. For a minorant $K(w,v)\ge L(w)$, the three tests

$
 L(w)\ge 0,\qquad B\ge 0,\qquad hL(w)B\ge H^2
$

give $hL(w)(\xi y)^2-2H(\xi y)+B\ge0$ when $h>0$. [DiskRelative](CQC/DiskRelative.lean) applies this test to a strip with both intercept coefficients zero. It remains valid at $\xi=0$ and avoids a small factor $Z^2$ in the determinant.

[DiskAmplify](CQC/DiskAmplify.lean) permits a positive integral rescaling before a test. Its elementary test checks $ZB\ge 2|T|$, which suffices by $|Zy|\le1$ and nonnegativity of the quadratic term. [DiskRim](CQC/DiskRim.lean) relates both derivatives of the normalized cost to the slopes of its reciprocal. [DiskRimBound](CQC/DiskRimBound.lean) and [DiskRimArithmetic](CQC/DiskRimArithmetic.lean) then give an alternative for $s,w\ge49/50$, $h=1$, $\delta=0$. These rules are available to the checker. The first U01 record needs only the relative and basic contact tests.

## Two orders on a complete rectangle

[DiskUProved](certificates/CQC/DiskUProved.lean) proves

~~~lean
theorem first_unrestricted_disk : rU01_0001.Throughout Entry.Supports
~~~

The record has smaller mean $x\in[0,1/100]$ and larger mean $z\in[59/160,3/8]$. The predicate $P_r$ is required at $0<x\le z$ and $x^2+z^2<1$. Both orders cover every admissible $(\xi,y)$ and every such mean pair in the closed rectangle. This includes arbitrarily small positive $x$. At $x=0$ the predicate imposes no condition. The [first trial](certificates/CQC/DiskUFront.lean) has ten horizontal intervals, the [second](certificates/CQC/DiskUBack.lean) fourteen. The [two-row test](certificates/CQC/DiskURows.lean) is also proved. This proves the support part of the record. State-level use requires the remaining numerical and matrix tests and the fixed comparisons.

[DiskCells](CQC/DiskCells.lean) allows any sequence of cuts of the two rectangle coordinates and $\xi$. It proves that a passing tree supplies a passing leaf at each requested point. [DiskMemo](CQC/DiskMemo.lean) shows that sharing the contact table along the $\xi$ direction at a fixed order leaves the result unchanged. [DiskRead](CQC/DiskRead.lean) checks a compact text representation, including the absence of trailing nodes. The proofs of the two orders use the explicit trees generated by [disk_cells.py](certificates/disk_cells.py). They recompute both Boolean values by kernel reduction.

### Independent check of U01

The [scalar readback](certificates/disk_unrestricted.py) starts from the record, rational spectral pivots and integer entries of the fixed comparison catalogue. It uses rational interval hulls on its own subdivision. Writing $K$ as a series in the two squared arguments, it obtains the coefficient of $s^i t^{j-i}$ from

$
 b_{ji}=\frac{1}{2j+3}
 \left(\frac{\binom{j+2}{i+1}}{j+2}-\frac{79}{100}\mathbf{1}_{i=0}\right)
 \quad(0\le i\le j).
$

The corresponding coefficients of $D$ and $W$ are $(i+1)b_{ji}$ and $(j-i+1)b_{ji}$. The calculation encloses six degrees with the geometric tail above. In the first test it uses $K(w,v)\ge 7/100+\sum_{i=1}^{17}w^i/(2i+3)$.

For the contact test let $d$ be the divided difference of $W(\cdot,t)$ at $(s,w)$, and $f$ the second divided difference of $\lambda K(\lambda,t)$ at $(s,s,w)$. The polynomial expansions define the repeated-argument values as well. The two factors applied to $b_{ji}t^{j-i}$ are

$
 (j-i+1)\sum_{l=0}^{i-1}s^{i-1-l}w^l,\qquad
 \sum_{l=0}^{i-1}(i-l)s^{i-1-l}w^l.
$

The first omitted sum in $d$ and all that follow are bounded together by
$R^{n-1}(n+1/(1-R))/(1-R)$, with $R=\max(s,w)+t<1$ bounded over the entire box and $n=6$. The remaining terms of $f$ are nonnegative. The [contact test](CQC/DiskNear.lean) uses

$
 \begin{aligned}
 L_0&=h(D(s,t)+(\xi+X)^2 f)-\Pi(a),\\
 G&=h(W(w,t)+X(\xi+X)d)-q,\\
 L_0&\ge0,\qquad L_0 h W(w,t)\ge G^2 .
 \end{aligned}
$

The independent check covers the full parameter domain using 426 boxes in the first direction and 10,882 in the second. The two subdivisions share no input with the Lean trees beyond the underlying record and analytic inequalities.

## Two checks on B01

[DiskBand](certificates/CQC/DiskBand.lean) proves a vertical-section inequality for the forward trial of the first B01 record. It holds for every $u,v\in[0,1]$, every $-1/2\le \xi\le-31/64$ and every admissible $y$. The [numerical input](certificates/CQC/DiskSample.lean) is obtained from the actual record, with both parameter intervals left intact.

The [rational check](certificates/disk_sample.py) uses a separate expansion of the binomial powers, four positive terms and an ordinary interval hull of the four vertex values. It uses $T=hsW(s,t)+qa^2+p_1a$ and the direct minorant $K(w,v)\ge 7/100+w/5$. On $12^3$ boxes it verifies

$$
 B\ge 86716490\cdot 10^{-12},\qquad
 h w(69/1000+199w/1000) B-T^2\ge45424\cdot 10^{-12}.
$$

Here $h,T,B$ are in the cleared scale of the bounded trial. Both margins refer to the local quadratic.

[DiskAround](certificates/CQC/DiskAround.lean) covers $115/512\le \xi\le119/512$, a band containing the full range of the first coordinate at contact. At order seven on this band the basic determinant test returns false. The strengthened determinant and the moving tangent both pass. Failure of a sufficient test alone says nothing about the sign of the energy.

## Replay

Run in the pinned Lean 4.19.0 project with its dependencies installed. Use a fresh output directory.

~~~sh
lake build CQC.DiskRead CQC.DiskStripChecks
lake env lean -DwarningAsError=true DiskChecks.lean > disk-checks.log
diff -u disk-checks-axioms.txt disk-checks.log
tmp=$(mktemp -d)
lake env python3 -IB certificates/disk_replay.py "$tmp/sample"
~~~

Use `--through band` or `--through contact` for a shorter replay. The default includes both U01 orientations and checks the dependency report.

The [replay](certificates/disk_replay.py) regenerates the records and compares them with the original coefficient arrays. The proof uses the Lean kernel. The Python calculation is an additional readback and does not enter any proof term.

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed the disk checker, the recorded-input transfer and the independent calculations. The checker uses the integral, geometric and recorded-trial proofs from the coordinated Lean development. See the [paper](../paper/cover.tex) and [prior work](../PRIOR.md) for mathematical attribution.
