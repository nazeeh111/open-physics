# Final referee report on *One stress three-point function and the full vacuum threshold*

**Decision.** The conditional criterion and the stated refinements survive review. I found no necessary mathematical repair to this version. The interacting Yang–Mills gap remains open.

I checked Stack+ packet `f1e7f2da4e7a2489a729ee2e497291603d5c8450a9decb0cca84d13b42f54a02` against the current files. Integrity passed with no stale entries. Line numbers refer to `triple-final-review.tex`, SHA-256 `0c12b1557cca0747973638d3728a10a73165ab7903c7b8dd3be941f9e350551d`. I compared the assembled argument with the earlier referee findings and the pinned companion. I treated the cited external construction, matching and continuation results as inputs.

## Findings

**Medium severity, resolved.** The earlier Wilson orientation issue is closed by the placement in lines 1470–1478 and the ordering argument in lines 1515–1547. The earlier point at \(\mathbf x\) supplies the bra and the later point at \(\mathbf y\) supplies the ket. The common Wick factor \(i\) multiplies the entire complex sum. This gives the required \(\overline G H_0\) convolution. The earlier finite control in `one_triple_audit.py` (272–279) illustrates the reversed placement and the role of reality there. The revised placement works directly.

**High impact, explicitly open.** Lines 1398–1428 and 1553–1618 require a single matched family and a strict asymptotic estimate. The fixed-list comparison and positive rescaled denominator justify the ratio at each fixed integer. They give no improvement over the cone rate as the integer increases. To infer a common physical gap one would need the stated matching and field hypotheses on that family together with a proof of \(\Lambda>K\), or of \(\Lambda_0>0\) for the unfiltered test, in the specified order of limits. Finite controls cannot supply this observation.

## Checks of the implication

* **Support and phases (288–319, 474–694, 780–862).** The frame argument varies the same tensor contraction in all three slots. The first charge test needs only the projected adjoint on the vacuum cut. Positivity, continuity and full support transfer the resulting vacuum exclusion to every phase. The second charge test on all compact words supplies the full-space bound \(m_*\ge\mu M/640\).
* **Heat and signed moments (896–1075, 1184–1217).** Taking \(b<a\) makes the Cauchy multiplier agree with the rescaled heat on an open neighborhood of the support. Passing to \(b\uparrow a\) gives the sharp norm bound. For each scheduled offset the indices are \(r+2rk\), \(r=2^j\). The inverse substitution for \(x^{2r}\) stays away from zero. Continuity then restores the whole offset box, whose relative lag lets the two times vary independently.
* **Diagonal and unfiltered rates (1231–1387, 1576–1599).** The boost and angular cap give factors \(\epsilon^4\) and \(\epsilon^2\) in the vacuum measure. This controls the squared \(L^3\) charge multiplier. Absence of a zero atom gives weak convergence, including in the averaged pairing by uniform bounds. The diagonal therefore recovers the vacuum support. The squared Wilson reading gives \(\Lambda_0=2M_J\) with the factor \(1/(2d)\) in its logarithmic rate.
* **Perpendicular windows (1107–1145).** At radius \(k_0\) the required cosine lies in \([-1/8,0]\), leaving room to move inside both windows while preserving strict energy excess. Substitution of \(B=\sqrt2\,k_0\) and \(v_0=V\) gives \(M=\sqrt\mu V/(64k_0)\), hence \(m_*\ge\mu^{3/2}V/(40960k_0)\). The continuation radius leaves \(\mu\) non-effective as stated.
