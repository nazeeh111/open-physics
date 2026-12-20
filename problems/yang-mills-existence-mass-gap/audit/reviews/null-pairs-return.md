# Referee report on null-pair support

Stack+ packet `3bb28ce0a20ebbfa7252cf6bc52d62c7411d119498073d9e52309947da9fc278`. Verification at the project root passed with no stale entries before and after the technical review. The artifact is `paper/null-pairs.tex`, SHA-256 `4c44ed7dd88b57497ba17faf86156beb0c64743eb4cdcef878a0be4db52fa1a3`. Line references below are to that snapshot except where a file is named. The specialized tool query returned no matching analytic proof checker. I reviewed the mathematics and ran separate exact scalar tests.

**Decision.** I found no blocking defect in the conditional null-pair theorem, its stated numerical dependence, or the conditional implication from the strict thermal rate. The proof covers the full vacuum complement under the stated totality and simple-vacuum assumptions. The rate itself is open. The proposed Bros–Messiah–Stora argument in `null-adversary.md` is credible. Their Theorem IV already proves the needed special case in a single hyperbola. Below I also give an independent route to an explicit constant, using a projected tube in the first charge test. This last route is a new proposal for review, outside the pinned manuscript.

## Scope and findings

The intended test is absence of a **product of open neighborhoods** at a prescribed ordered nonparallel null pair. It asks for no matrix density at the point. In a gapless theory the conclusion forces every such pair into closed support, even for purely timelike spectral weight tending to zero. On a fixed positive spacelike transfer the antipodal null pair minimizes the input energy. A single strict thermal rate improvement over the infimum of this edge on the filter positivity set gives a common gap across matched characters.

* **High consequence, open premise.** Lines 908–923 and 997–1021 leave the strict rate unproved, correctly. An observation that would change this status is a bound on the specified normalized inner limit along an unbounded subsequence, with fixed filter and exponent strictly greater than \(d_f\). Decay to zero, a finite-period calculation, an estimate at \(d_f\), or a favorable phase seen separately does not establish it.
* **Low, input clarity.** Lines 99–102 and 219–243 rely on the usual reading of a simple vacuum as \(\ker H=\mathbb C\Omega\), and include the stress among the local compactly smearable fields. Both are used in lines 734, 789–810 and 829–834. Writing both assumptions explicitly in Section 2, with compatible tensorial point forms on bounded energy cuts, would remove ambiguity. The companion `bounded-transfers.tex` lines 198–224 has the same local assumptions. If simplicity meant only a distinguished vector in a larger translation-fixed subspace, the spectral conclusion on its whole orthogonal complement would fail.
* **Low, reproducibility.** The `companion` macro at line 53 links three proofs to a moving branch. The packet fixes the texts for this review. A publication revision or bundled versions matching the reviewed statements would settle future source drift. The fixed links for the two Lean theorem references identify the funded run and its possible refinement. I checked the statements of [constructionRun](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Independent/ConstructionRun.lean#L13-L30) and [continuum_with_position_tests](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Nonperturbative/Continuum.lean#L26-L48). This review assumes the required physical, periodic and phase attachments. It does not revalidate the underlying construction.
* **Low, optional extension only.** In `null-adversary.md` line 172 the asserted smoothed bound \(h+3\epsilon\) follows by choosing an even radial probability mollifier, since \(h(\mathbf k)=m-\sqrt{m^2+|\mathbf k|^2}\) is concave. Without a zero first moment the direct Lipschitz estimate gives \(h+4\epsilon\). Either specify centering or use the latter constant throughout. The small-\(\epsilon\) conclusion is unchanged.

## Reconstruction and attempts to falsify the proof

### Blocks, locality and the prescribed endpoints

1. The cone, positivity and boost covariance force every joint spectral point away from zero to have invariant mass at least \(m\). Any nonzero null spectral point can be boosted to arbitrarily small positive energies. The bound in lines 156–178 follows from the triangle inequality. The equality solution changes branch at \(2m\tau=B^2\), where the input is at rest. Extending the first branch past that point would incorrectly require a longitudinal momentum of the wrong sign. For \(m=0\), the displayed antipodal pair has precisely the desired difference and dot product \(B^2/2\). The formulas in the text take \(\tau>0\). The abstract's general spacelike version follows also at zero time and negative time by the null pair itself and endpoint reversal.

2. Vanishing in a rectangle is stable under sufficiently small changes of frame on any strictly smaller compact rectangle. The contraction of the ten tensor entries with the transformed \(01\) component is analytic in the frame. All mixed components vanish by rotations. Differentiation in boosts gives \(T_{ij}=-\delta_{ij}T_{00}\) on the block. Conservation then gives the four spectral intertwinings for \(T_{00}\) on disjoint compact cuts. Functional calculus kills that block. This argument uses only unequal endpoints. At lines 797–803 one must restrict the input to \(\mathbb C\Omega\) in the frame argument. The text expressly does this. A zero vacuum vector alone would not imply a zero block on a neighborhood of the origin in a gapless theory.

3. In lines 322–354, both \(A\Omega\) and \(A^*\psi\) have rapid energy tails by the assumed energy domain. Resolution into unit bands permits differentiating the matrix elements at polynomial cost. Locality in the distribution sense yields the claimed enlarged causal support for their smooth difference. The signs are consistent with \(e^{-ik\cdot x}\). Exterior minus intermediate is \(-K\), the other term has forward vacuum transfers. On bounded cuts spectral steps approximate the unitary translations uniformly for each fixed \(x\), and the inverse Fourier multiplier is integrable. Truncating the tails first avoids any need for a finite-variation measure on a product of two continuous spectra.

4. For the negative time half, the upper imaginary tube gives the exponential majorant \(e^{|\mathbf y|C_A}e^{-(y^0-|\mathbf y|)|x^0|}\) on the support. The opposite half has the corresponding lower-tube bound. The jumps are distributions with the required boundary values. [Bros and Moschella, Appendix A, Theorem A.3, p. 49](https://arxiv.org/pdf/gr-qc/9511019#page=49) gives the common extension domain for fixed tuboids before choosing functions. The opposite open timelike profiles have full convex hull. [Bros and Epstein, Property A, pp. 9–12](https://arxiv.org/pdf/hep-th/0204118#page=9) covers a neighborhood of an open straight timelike segment and gives real coincidence throughout its open diamond. Both full tubes are present. The thickened configuration-space support causes growth far inside the tubes but does not remove any interior point.

5. The arc argument in lines 271–306 supplies exactly the missing straight-segment hypothesis. Speed stays uniformly below one under the chord homotopy. At a first approach to the complement, the chord error is \(O(h^2)\), whereas the enclosed ball has radius proportional to \(h\). The ends stay a fixed distance away. This rules out loss of the homotopy before the straight chord. Reversing and negating the arc preserves chronological order. The same exterior neighborhood and open diamond work for every compact word. A compact plateau multiplier supported strictly inside the spacelike part therefore kills a bounded row on a total set. It restricts the input energy even for a continuous spectrum. Recovering the original point block on smaller neighborhoods is valid. Zeros only on the surface or a word-dependent diamond would be insufficient.

6. The Gram argument in lines 408–423 is compact after taking the rest frame of the timelike sum. The scale choice in lines 425–460 works including \(u=0\). For \(u>0\), \(q\) cannot have zero spatial momentum in the rest frame of \(p\) because the difference is spacelike. The null displacement can be perturbed to strict chronology since the stated derivative is nonzero. The earlier endpoint has time excess over spatial distance tending to \(k^0+|\mathbf k|>0\). Along the hyperboloid arc, \(q\cdot K\) increases, so no unexamined larger mass occurs between the endpoints. For \(\kappa\le1/8\), \(\kappa+2\kappa/(1-\kappa)\le(23/7)\kappa\), sufficient for the strict bound in line 428.

### Analytic continuation and the two tests

7. The quantifier order in lines 532–558 is essential and supported by Theorem A.3 above. One may use the two balls separately and their smaller common radius. For positive real \(w\), \((\Im \xi)^2=(|z^2+w|-\Re(z^2+w))/2\) yields the stated strict tube identity. At \(z=\pm i\sqrt w\) the spatial root is zero inside an open tube. Symmetrization removes odd powers before substitution, so crossing either branch point is valid. Compactness gives boundedness on the outer closed disk because \(9/2+13/2=11<12\). The bound may depend on the entire individual function and on \(\mu\).

8. For the inner disk the first \(j\) terms of the Taylor series in \(w\) have cosine frequencies below \(j\). The remaining bound is geometric with ratio \(1/8\). The three-circle exponent is \(\log(26/23)/\log((13/2)/r)\), independent of \(\mu\). The middle disk covers \(|z|\le1\), since \(9/2+1<23/4\). For \(q=\sqrt{\mu/\delta}\) the ellipse parameter through zero is \((1+q)/(1-q)\). The strict inequality in lines 627–634 puts zero in the interior. The half-weight on \(A_0\), normal convergence and uniqueness of cosine coefficients give a single joint holomorphic function over the entire required segment.

9. At the zero spatial frequency the half-line integrals are \(+Q/\sqrt w\) and \(-Q/\sqrt w\) for the stated signs. Thus the jump multiplied by \(\sqrt w\) equals \(2Q\) on the original interval. For instance set \(w=t^2\) and apply uniqueness to \(t[G(it,t^2)-G(-it,t^2)]\) on the connected interval. Its continued value at \(t=0\) is zero. This proves the charge obstruction without any assumption of gluing at smaller real shells. The physical rescaling has factors \(s^3\) for the spatial integral and \(s^4\) for the full transform.

10. The compact shadow at fixed time allows integration of conservation. On the charge average the spatial cutoff equals one on the shadow for sufficiently large radius. The constants are the three spatial translation matrix elements. On the first exterior cut, scaled by \(s\), \(p^2/s^2\le\kappa\mu<1/32\). The forward part of either scaled ball has \(q^2/s^2\le4.55^2-4.45^2=0.9\). The angular cap bounds give \(2p\cdot q/s^2\ge7/3\), so the difference has squared spacelike length greater than \(s^2\). It is shorter than \(B\), and the intermediate arc energies are at most \(14s\). Hermiticity and the missing blocks therefore remove \(A^*\psi\) in these balls for \(A=J(f)\). This argument is needed even if there is a massless vacuum component. The symmetry and orientation are correct for both terms.

11. The finite cover, nonzero spatial momentum on the shell, norm convergence of compact approximate identities on bounded cuts and the vacuum-restricted frame argument give a genuine invariant vacuum stress gap \(M\). The second test uses arbitrary compact words, with \(4.55s'<M\). Since \(\mathbf1_{H<a}P_j\) is bounded, totality kills it on the whole Hilbert space. A small boost of any positive rest spectral point below \(a\) would contradict this vanishing. Simplicity removes any additional zero-energy vector. The result concerns continuous spectrum as well as atoms. Substitution gives \(a=s\kappa\mu/10=B\mu\min(1,\sqrt{v_0}/B)^3/2560\). The additional Ward observation agrees with `paper/ward-gap.tex` lines 95–158 when the Euclidean energy-density vector is the heat-regularized component of this same tensor.

### Wilson and phase extraction

12. The needed implication is in the proof of `spacelike-transfer.tex` lines 1231–1387 and is restated in `fixed-frequency.tex` lines 645–673. It requires the mixed word convergence, uniform spatial differences, reflected-column bounds, matched bounded slabs, full-support average, continuity of the tested low-energy expectations and totality of the exterior word family. The null-pair argument uses this intermediate exclusion. No additional polarization, vacuum lower bound or scaling condition from the earlier endpoint theorems enters that step.

13. The spatial reduction and sign convention must be used consistently with the later copy. Heat moved to the input side contributes \(e^{2b_1 k^0}\). Its compact-filter cost is independent of the regulators. A plateau within the positivity set has bounded quotient by the original filter. The Schatten exponent \(u/(P/2-w)\) on the **squared** norm times a period rate \(\lambda\) gives \(2\lambda u\) in the limit. Hence a component below \(\lambda\) is ruled out. For a character with zero singleton probability, continuity of a positive continuous detector of weight below a smaller threshold gives strictly positive weight on a neighborhood. Full support then contradicts the averaged heat bound as \(u\) increases. The argument works for every finite \(\lambda<\alpha(f)\), including when the limsup is infinite. No inference from a finite-volume eigenvalue is involved.

14. At the chosen \(k\) and \(u,v<v_0\le B^2/2\), \(a=(B^2+v-u)/2\ge B^2/4\). The longitudinal mass equation is \(R^2(E^2-u)-(\tau E-a)^2=0\). Its positive root rationalizes to line 954. The proposed margin bounds the root using the two separate denominator bounds in the text. Equal Gram matrices give the required orbit by proper rotations in the sum rest frame. Strictness gives the same \(B,v_0\) across the tested phases. A minimizer of \(d_f\) in the positivity set is unnecessary. One chooses a strictly positive filter value close enough to the infimum.

15. The fixed-period prescription is consistent with the [weighted clover comparison, Proposition 6.2](https://github.com/nazeeh111/open-physics/blob/4ece75d86a05976956ed26971592c24fb8ba4a57/problems/yang-mills-existence-mass-gap/paper/clover-section.tex#L1025-L1095) and the [two-sided polynomial estimate](https://github.com/nazeeh111/open-physics/blob/4ece75d86a05976956ed26971592c24fb8ba4a57/problems/yang-mills-existence-mass-gap/paper/binary-stress.tex#L360-L435). Use spatial Fourier sign opposite the transform in line 887, Haar probability on the entire grid torus, and the same orientation on both events. The weight \(e^{4\rho_0|E|}\) pays for the squared multiplier as a whole. The inner normalization is positive for sufficiently late periods. The [extra-transition example](https://github.com/nazeeh111/open-physics/blob/bd58f59dda6d9ebdf9aaf2c04eb9d515cee0ad20/problems/yang-mills-existence-mass-gap/paper/thermal-edges.tex#L989-L1032) illustrates the one-way nature of the inference from a rate. A common occupied interval requires the additional inputs of `ordered-fields.tex` lines 127–141.

## Independent assessment of the proposed analytic completion

[Bros, Messiah and Stora, J. Math. Phys. 2, 639–651 (1961)](https://doi.org/10.1063/1.1703750) use both full tubes and a complex neighborhood of a real domain bounded by spacelike surfaces. I checked the definitions on pp. 642–643, [Theorem IV on pp. 646–647](https://electronicsandbooks.com/edt/manual/Magazine/J/Journal%20of%20Mathematical%20Physics/PDF/V02/JMP1961V02N05.pdf#page=8), and the completion on p. 648 in the indexed journal scan. [Borchers, Theorem 1.4.6](https://www.esi.ac.at/preprints/esi773.pdf#page=11) states the equivalent complement in terms of avoiding hyperboloids with complex closure. The analytic theorem is the appropriate one for the enlarged causal support.

**A direct special case.** Suppose the glued region between the graphs contains \((t,\pm Rn)\) and \((T,0)\), with \(-R<t<0\) and \(T=t-R^2/t\). In the lifted space with \(Z=k^2\), intersect the paraboloid with the two-plane \(Z=T k^0,\ \mathbf k=x n\). This gives

\[
        (k^0-T/2)^2-x^2=(T/2)^2.
\]

The two points at \(\pm R\) are on its lower branch and the point at \(T\) on its upper branch. Openness supplies a second upper point, which may be chosen asymmetrically. Thus both branches meet the region. Theorem IV gives the finite lower-branch segment joining the two lower points and a complex neighborhood thereof. That segment contains zero. This avoids relying on any assertion about the closure of the convex hull at its boundary. Three isolated patches without a common region bounded by spacelike surfaces would not justify this invocation.

* For the factor two, the first term on the exterior cut \(q^0+|\mathbf q|<a\) has \(k^0\le a-r\). The second is above \(\sqrt{M^2+r^2}\). Take \(m<a<a'<a''<M/2\), the smoothed lower graph of `null-adversary.md` line 140 and \(t=a''-R\). Then \(T=2a''+(a'')^2/(R-a'')\) is below \(M\) for large \(R\) and above the lower graph at zero. Completion annihilates the charge, contradicting a nonvacuum projection in the cut. For a current one can read the pole directly on the imaginary time axis. For a curl, differentiate once in a spatial momentum variable before reading the pole, equivalently use its first spatial moment with the appropriate sign. Wave operator polynomials equal to one at zero preserve these constant spatial moments by integration by parts.
* For the massive rest endpoint, center the compact word so that its vacuum intermediate state is absent. The lower graph \(h+\epsilon\) follows from the Lipschitz bound on the massive energy, and the exterior cut converges uniformly to \(Q\). If the stated closed segment at radius \(R\) were unsupported, its thickening and the original gap would give the whole vertical interval. The diamond enlargement is valid because \(h(r)+|r-R|\le\max(R,m-R)<g(R)\). Smooth with a centered mollifier as noted above. Taking \(t\) just below \(t_*=-B^2/M\) yields \(0<T<M\) by monotonicity. The three points survive smoothing for small \(\epsilon\). The charge contradiction gives a supported point with precisely the rest endpoint in closed support. The light-cone arc with \(b\ge B\) has \(a=R-k^0\le R+B^2/M\). Its bound \((m+a)(m-B^2/a)\) is increasing, with the claimed upper value \(m^2+B^2(2m/M-1)\).
* Removing finitely many vacuum mass shells below each \(M<2m\) by the indicated polynomial preserves charge moments and cannot enlarge the original support. Compactness for the remaining endpoint follows from the fixed rest endpoint and the mass bound. Taking \(M\uparrow2m\) is valid under that additional discreteness condition. For the even scalar the surviving spectator at rest gives \(m^2+B^2\) when one total mass is \(m\). A continuum starting at \(m\) prevents that shell-removal argument.

## Additional route to an explicit constant

This independent variation uses the preceding one-hyperbola case twice. It replaces the unknown edge radius by a fixed geometric construction. The argument below is offered for separate checking. The pinned proof stands independently.

Write \(V=v_0\). Suppose the manuscript's exclusion at length \(B\) holds for both squared masses below \(V\). First recall the useful exact propagation from `null-adversary.md` lines 68–81. If a pair \((q,p)\) of length \(b>0\) is supported, there is a supported pair of length \(B\) with \(q\) unchanged and other squared mass at most

\[
\begin{cases}
 (B/b)^2 p^2,& B\ge b,\\
 4p^0 q^0,& B<b .
\end{cases}
\]

Indeed, in light coordinates along \(p-q=(a,-d,0_\perp)\) with \(ad=b^2\), the curve \((x,-B^2/x,0_\perp)\) is timelike. Use a lower endpoint below \(\min(a,B^2/d)\) and an upper endpoint decreasing to \(\max(a,B^2/d)\). The endpoint lemma by contraposition gives support on each arc and compactness gives a limiting point. The other squared mass increases along the arc. For \(B\ge b\) use the sum rest frame, where the common transverse part is zero and \(p_-\le p^2/a\). For \(B<b\) use the original frame and the upper mass bound \(p_+q_-\le4p^0q^0\). The choice of frame in the first case matters.

Take

\[
 s=\sqrt V/3,\qquad \delta=\min(1/16,V/(5B^2)).
\]

In units of \(s\) fix a possible exterior momentum \(p\) with \(p^0=1,\ p^2=u\le\delta\), and a direction \(n\perp\mathbf p\). Use \(A=J(f)\) as in the first test. For \(k=(z,xn)\), \(r=|x|\), consider the **closed** planar region

\[
 l(r)\le z\le 1,\qquad
 l(r)=\min(2/5,-4/5+|r-6/5|).
\]

For the first term a possible intermediate momentum is \(q=p-k\). Its square is \(u-2z+z^2-r^2\). Since \(z\ge 2/5-r\) and \(z\le1\), nonnegativity requires \(r\ge(16/25-u)/(6/5)\ge77/160\). Hence \(z\le1-\sqrt{1-u+r^2}<0\). The difference satisfies

\[
 b^2=r^2-z^2 \ \ge\ (4/5)r-4/25 \ \ge\ 9/40 .
\]

For \(r\le6/5\) the upper bound on \(q^2\) from \(z=2/5-r\) increases to \(u+4/5\). For \(6/5\le r\le12/5\) use \(z\ge r-2\) to get \(q^2\le u+8-6r\). Beyond that \(z\ge2/5\) is impossible for the first term. Thus \(q^2\le69/80,\ q^0\le9/5\).

For the second term a possible vacuum momentum is \(q=k\), so \(1\ge z\ge\max(r,2/5-r)\). Now \(q^2\le1\) and

\[
 b'^2=-(p-q)^2=2z-u-z^2+r^2\ \ge\ 2/5-u\ \ge\ 27/80.
\]

For \(r\le1/5\) substitute \(z=2/5-r\) in the increasing function \(2z-z^2\), and otherwise use \(z=r\). This second block is precisely the one needed to remove \(A^*\psi\) against the vacuum spectral vector. The perpendicular direction is essential.

Restoring units, in either case \(q^2\le s^2<V\). If \(B\) is at least the actual length, the propagated other mass is bounded by \(B^2\delta/(9/40)\le8V/9\). For smaller \(B\) it is at most \(4(9/5)s^2=4V/5\). Both contradict the exclusion. All these inequalities have strict slack relative to \(V\). Compactness on \(|x|\le3\) and the cone for larger \(|x|\) give a neighborhood of the closed region and a common small exterior neighborhood of \(p\) on which the two terms vanish. This is an exclusion by open spectral blocks, so one never restricts a singular distribution to a plane.

Concretely, after gluing in the original tubes consider the holomorphic functions \(\widetilde F_\pm(z_0,z_1,z_2,z_3)=F_\pm(s z_0,s z_1 n)\). The projection of a timelike imaginary vector is timelike, so these functions have both full four-dimensional tubes. Their real gluing contains the displayed strip times the two unused real coordinates. This device permits the four-dimensional theorem without a lower-dimensional version. Smooth the 1-Lipschitz function \(l(|x|)\) by convolution with a probability mollifier of radius \(\eta\), multiply by \(1-\eta\) and subtract \(2\eta\). The resulting lower graph is strictly spacelike, strictly below \(l\) and within \(4\eta\) of it. Take upper graph \(1+\eta\). For small \(\eta\) this common domain remains within the gluing region.

Now \(R=6/5,\ t=-4/5,\ T=1\) obey \(T=t-R^2/t\). The one-hyperbola case gives gluing at zero for the projected functions. On the imaginary time axis these are exactly the original functions at zero spatial momentum. Hence \(Q_j=0\) for every exterior vector supported sufficiently near \(p\), every real compact \(f\) and every \(j\). Recover the vacuum stress hole as in lines 783–810. Every nonzero future momentum of invariant mass below \(s\sqrt\delta\), including a null momentum, can be boosted to energy \(s\). The real-time factor-two result therefore gives

\[
 m\ge\frac{\sqrt V}{6}\min\left(\frac14,\frac{\sqrt V}{\sqrt5 B}\right)
 \ \ge\ \frac1{24}\min(\sqrt V,V/B).
\]

For \(B^2\ge2V\) one may take \(s\uparrow\sqrt V\) instead. Indeed the first term requires \(r\le(8+u)/6<\sqrt2\), and the second satisfies \(b'^2\le2\) in scaled units. Only the \(B\ge b\) branch is needed. For \(V\le5B^2/16\) this gives \(m\ge V/(2\sqrt5 B)\). For larger \(V\) the first displayed bound gives at least \(\sqrt V/24\). By contraposition and compactness in the sum rest frame this would put a supported pair at every length \(B\) with

\[
 \max(p^2,q^2)\le\max(2\sqrt5\,mB,576m^2).
\]

These statements concern the existence of support. They give no lower bound on a nonzero amplitude and no Wilson decay estimate.

## Independent finite checks

Run `python3 null_pairs_audit.py` from the problem directory. The standalone standard-library run passed 108 endpoint cases, 240 exact cosine reconstructions, 44 tube and charge cases, 288 orbit margins, 12 finite heat and phase controls, 252 hyperbola cases, 12,423 projected-strip cases and 68 propagated mass ceilings. The checks include wrong constant-mode normalization, an ellipse too small to reach zero, reversed heat, an omitted phase, crossing the upper mass threshold in the wrong direction and loss of angular separation. They verify exact scalar calculations on finite inputs. Operator support, the analytic theorems, the field attachments and the asymptotic Wilson rate remain outside their coverage.
