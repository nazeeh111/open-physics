# Coalescing raw measurements

I read packet 3a338264ed575706df4d6c6f9008932092e2b4b0c0d60cf66ebd1568b67df4a5 via Stack+ review. I used work/reviews/requirements.md, work/window/coalesce.tex and the Chebyshev, trace, dense-family and application sections of work/window/finite-window.tex. Line references below refer to the pinned extension unless otherwise specified.

## Intended claim and decision

The high-order divided difference kills zero splitting while allowing every lag to tend to the same positive time when $nh_n\to0$. With the two buffer correlations controlled, the entire complement of the positive intermediate band costs $O(M_n)$. Fixed-lag convergence plus a strictly subcritical rate then excludes the stated open interval, even if the limiting measure has an atom at zero. **No blocking mathematical divergence found** in the theorem. The required bound on the Wilson trajectory remains open.

## Checks

* **Positive trace, lines 10–23.** Each commutator divides by $h$ and contributes $e^{-hE_i}(1-e^{-h(E_j-E_i)})$. Its $k$ iterations extend each slab by $kh$. The remaining Chebyshev recurrence extends it by a further $nh$. The extra initial-energy factors cancel the shortening of the complementary arc in finite-window.tex lines 222–237.
* **Negative tail, lines 54–75.** Put $A=L-2w$. For $x>0$, interchanging indices gives $d\nu_B(-x)=e^{-Ax}d\nu_{B^*}(x)$. Relative to the reflected buffer this leaves $e^{-(Q+\eta)x}$. I also checked a bound over the entire negative half-line. The logarithmic derivative is at most $nh/\sqrt{1-e^{-hb}}\le C_b S$. Set $D=Q+\eta-2kh-2C_bS\sim Q$. The remaining factor is at most

  $$p_n(0)^2\sup_{x\ge0}x^{2k}e^{-Dx}
    =p_n(0)^2(2k/(eD))^{2k}
    =Q^{4c\sqrt b-2k+o(1)}=o(1).$$

  This uses $2k\gamma>4c\sqrt b$ and $\gamma<1$. The small positive band costs $Q^{4c\sqrt b-2k\gamma+o(1)}$ times the forward buffer. For $E\ge b$, $E^{2k}e^{-\eta E}$ is bounded.
* **Independent exact test.** I used the one-step transfer $\operatorname{diag}(1,1/2,1/3)$, insertion with rows $(1,2,4),(0,3,1),(1,5,2)$, $h=w=1$, $L=19$, $t_0=2$, $e^b=3/2,2,4$, $1\le k\le3$, $1\le n\le6$ and $n+k\le7$. Direct sums of raw lags, spectral sums and commutator traces agreed in all 45 rational cases. Replacing $B^*$ by $B$ in the reversed measure failed for all three negative transitions.
* **Passage to the limit, lines 77–106.** The zeroth and first moments give bounded mass and tightness after mapping to $e^{-\sigma E}$. Each next moment controls the preceding tail. Bounded limiting moments force support in $[0,1]$, where polynomials determine the measure. On every compact subinterval of the asserted open gap the first divided difference is bounded below uniformly. The strict growth margin forces vanishing mass on a subsequence. No conclusion about the atom at zero is needed. The indicated power estimate gives $\alpha\le\max(0,4\sqrt b-\delta_0/c)$.

## Clarifications and integration

* **Low severity, lines 29 and 63–68.** Specify the adjoint slab $B_n^*$ explicitly to prevent interpreting the star as scalar complex conjugation of the raw correlation. The nonsymmetric example above distinguishes these readings.
* **Low severity, lines 100–104.** A common subcritical bound on the weighted sum suffices with bounded denominators for each fixed probe. A common bound for each fixed probe also suffices by applying the theorem separately. The latter does not by itself bound a growing sum. For example, assign a unit forward atom at $E=1/\sqrt{\log Q}$ only to the moving index $j=\lfloor\sqrt{\log Q}\rfloor$, with all other measures zero. Each fixed probe is eventually zero. Its moving contribution has bounded denominator and $2^{-j}=e^{-o(S)}$, so the aggregate has critical rate $4\sqrt b$. Stating which bound is assumed resolves this possible ambiguity.
* **Integration check.** The pinned finite-window.tex has no inclusion of coalesce.tex. I assessed the section as a proposed extension. A combined source or typeset document with the section and resolved references would establish integration.
