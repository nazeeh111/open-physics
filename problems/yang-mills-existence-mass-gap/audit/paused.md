# Yang–Mills investigation paused on 20 December 2026 UTC

The [Clay register](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) lists the problem as unsolved. [Jaffe and Witten, pp. 5–7](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) ask for a nontrivial four-dimensional theory for every compact simple group and a gap in its physical Hamiltonian. The scale may depend on the group. The result below is a partial reduction. It proves no positive physical mass for an interacting four-dimensional Yang–Mills theory.

## Consolidated result

In [One stress three-point function and the full vacuum threshold](../paper/one-triple.pdf) fix two nonnegative smooth spatial filters in disjoint angular caps, with lower momentum radii $K_g,K_h>0$. Fix $t,d>0$ in physical units, with $\hbar=c=1$. The three insertions of $J=T_{01}$ are at times $-2t-nd-\theta$, $0$ and $2t+nd$. Take the root mean square over a bounded box of offsets with interior, after the phase average. Theorem 1.1 concerns the rate of this dimensionless signal $W_n$,

$$
\Lambda=-d^{-1}\log \limsup_{n\to\infty} W_n^{1/n}.
$$

It gives $\Lambda\ge\sqrt{K_g^2+m_*^2}+\sqrt{K_h^2+m_*^2}$, with equality at $m_*=0$. Here $m_*$ is the infimum of thresholds over the tested compact phase family. For a single phase use that phase's own correlation and threshold. In a mixture the proof first tests the whole signed three-point function. It transfers a missing pair to a **positive** two-point measure before using full support and continuity. A phase of probability zero is included. Proposition 5.6 gives a prescribed dense schedule of offsets. Corollary 5.4 gives a lower bound in terms of a strict excess in perpendicular windows. The analytic continuation radius in that bound is not numerically evaluated.

With no spatial filters, (6.5) gives $\Lambda_0=2M_J$ for the lower energy edge of the single-component vacuum measure. The charge estimate gives $\mu\Lambda_0/1280\le m_*\le\Lambda_0/2$ for a universal geometric constant $\mu>0$. This uses a charge law for all compact words in the **same** physical representation. No claim that one field generates the full Hilbert space is needed.

## Exact obstacle

For the full phase family the missing input is **one strict dynamical estimate**. For the measurement in the paper, prove that there exist $\epsilon>0$ and a finite constant $C$ such that

$$
W_n\le C\exp[-(K_g+K_h+\epsilon)nd]
$$

for all sufficiently large integers $n$. Equivalently, establish a positive rate in the unfiltered prescription of Section 6.4. The mesh is removed first at fixed physical period and fixed measurement. The chosen volume refinement follows. For the filtered version, pass to the spatial integrals and offset quadrature before taking the large-time rate. No cutoff-dependent diagonal or exchange of those limits is justified. The earlier [fixed spacelike patch](../paper/null-pairs.pdf) gives a separate sufficient thermal test with a different order of measurements.

Under the hypotheses the spectral exclusion is on the entire vacuum complement. A simple vacuum and nontrivial complement leave a nonzero finite-energy vector since the spectral intervals $[1/j,j]$ exhaust the positive axis. [Ordered fields, Theorem 1.2](../paper/ordered-fields.pdf) gives a common occupied interval under its additional assumptions. A fixed-spacing estimate, finite-volume observation or sampler rate makes no assertion about the missing strict excess. The unselected test asks for a common gap. Existence of one fully admissible gapped phase would already be enough for the gap part of the Clay problem for that group.

## Source and formal boundaries

The [dated audit](december-20.md) identifies the October construction used here. The [November 10 assessment](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/README.md#L3-L7) addresses a scaling limit and Wightman reconstruction. The paper relies on its specified trajectory and the further analytic identifications in the [ordered attachment](../paper/ordered-fields.pdf) and [clover comparison](../paper/clover-section.pdf). The October and [November witnesses](group-recheck.md) are not interchanged. The external source-integrity replay covered 9,508 submission files, 43 review modules and four OS comparisons. It was not a new kernel or Comparator rebuild.

A later scope check complements the [earlier version 4 record](physics-scope.md). The [December 18 repository labeled version 5 by its authors](https://github.com/anaxia-research/4Y-M/blob/de8c6be324fcd842d44c1d363b9b93f66739be2b/README.md#L30-L47) still conditions the $SU(2)$ continuum implication on the pressure bound (P) along the tuning. In [OneBox.lean](https://github.com/anaxia-research/4Y-M/blob/de8c6be324fcd842d44c1d363b9b93f66739be2b/YangMills/OneBox.lean#L27-L66) the matched endpoint and the pressure inequality are hypotheses. In [LimitRatio.lean](https://github.com/anaxia-research/4Y-M/blob/de8c6be324fcd842d44c1d363b9b93f66739be2b/YangMills/LimitRatio.lean#L17-L32) the support bound at the appropriate cutoff scale is also an input. Already $\log(1+\exp(-TE_1))\le X\le x$ implies $TE_1\ge-\log(\exp x-1)$. For $x\le1/28681$ this exceeds $10.26$. The difficulty of proving the small pressure is substantial. Here $T$ and $E_1$ are the period and excitation energy in reciprocal units.

I checked all 105 repository blobs against the pinned Git tree, including 97 Lean files, and inspected the statements and [successful hosted Lean build and axiom audit](https://github.com/anaxia-research/4Y-M/actions/runs/50300367056/job/155152608116). The [reported formal scope](https://github.com/anaxia-research/4Y-M/blob/de8c6be324fcd842d44c1d363b9b93f66739be2b/README.md#L286-L296) excludes continuum reconstruction and other analytic steps. I did not rebuild that external project or establish its box hypothesis for the matched family. An [independent earlier audit](https://mathematics.distributed.systems/problems/bhattacharjee-ym-audit.html) discusses the same pressure implication on an earlier revision. The two versions have distinct module counts.

[Review and reproduction](reviews/one-triple-disposition.md) · [Local Lean scope](../lean/README.md) · [Credits](credits.md) · [Research index](../research-index.md)
