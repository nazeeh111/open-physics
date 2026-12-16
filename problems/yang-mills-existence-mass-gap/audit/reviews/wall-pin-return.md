# Review of wall-prediction, Sections 2–5

Stack+ packet 25ac95fb0cd28f29cbeaf829319fe0955498f88cd364c33c5cd72bdeb95e958a verified with no stale inputs. Reviewed work/coarse-gap/wall-prediction.tex at SHA-256 75d702bbdb766a468bd27fd211335ff6b1a0cd0d0e06663133d083755008fab8. I checked the source types at the project's October pin and the analytic arguments. I did not recompile the upstream formalization.

**Verdict.** Pass in the stated setting. The new identification is stronger than a generic-axis projection or one phase of positive weight. It neither estimates every vector of the block Hilbert space nor gives the requested strict infrared rate. Sections 6 onward were outside my assigned proof review.

## Literal differences and the order of the limits

1. Nonperturbative/Continuum.lean 52–60 uses the actual Independent/ConstructionRun.lean fundedRun and its one family. FullVolume/Literal.lean 62 proves FixedBounds on Run.family under that same simplicity condition. FullVolume/Discrete.lean 15–17, 50–52 quantifies one fixed ordered list of slots and axes over the entire late mesh tail and every p. It includes the empty list, applies to the lifted function of Extraction/Integrate.lean 20, and by Extraction/LatticeFamily.lean 68–73 that lift is the Wilson moment of the calibrated cylinders. FullVolume/Skein.lean 19–24 uses the inverse mesh spacing exactly.
2. The potential trap is the separation convention. FullVolume/Cohort.lean 37 is pairwise r≤a_N separation(x_u,x_v), with the maximum norm of the native periodic lift in Lattice/Site.lean 78–81. Extraction/Gaps.lean 151–161 uses someFine for gridSeparation. The separate gridAxis lemma requires allFine, which is unnecessary here. In particular identical spatial coordinates with positive temporal clearance are admissible. Passing the difference estimate to the limiting derivative at every fixed large period uses a smaller clearance, avoiding a boundary problem at distance exactly δ.
3. FullVolume/Profiles.lean 25–34 supplies Cluster for every fixed finite list of Reach on the full mesh sequence, at every p. FullVolume/Strings.lean includes an arbitrary cofinal cutoff subsequence and moving positions. These are precisely the fixed-period sequential limits required to deduce uniform convergence on compact separated subdomains by contradiction. The fixed forward, backward and centered choices are allowed. Spec/Closed.lean 23 has the generic limit of Extraction/Limits.lean 58–68. Uniqueness of mesh limits identifies the functions on the common patch. Arzelà–Ascoli on nested compact neighborhoods, keeping one more derivative for each desired finite jet, then identifies every subsequential limit from its generic set. The argument gives no rate on a growing spatial set.

## From the unselected law to all phases

The conditional comparison and localization bounds of continuous-sector §§2–4 apply at a common fixed registration for the finite list. The unweighted two-copy factorization also applies to spatially tied copies before the regulator limit. In the heat decomposition of lines 403–420, moving each buffered increment consumes b_l+b_k, so the geometric cost is controlled by c_r−a_r λ, strictly positive. At zero remaining time the transfer kernel can contribute but is covered by the same estimate. At negative remaining time use ordinary L2 and the inverse heat factor on the bounded spectral interval only.

Equality up to O(exp(−λt)) of the diagonal heat transforms on all sufficiently large grid multiples determines both finite measures on [0,λ). Their difference pushed to [0,1] has Cauchy transform analytic at infinity continuing past 1 to the cut radius exp(−a_r λ). Finitely many initial moments affect only a pole at zero. The Poisson jump recovers the open interval including 1; an atom precisely at exp(−a_r λ) remains undecided, hence use a larger cap λ>L as in the proof. Equality of the full norm and the continuous projection norm is conclusive because this is an orthogonal projection. A bounded intertwiner sends this continuous vector to one in each fixed tilt. The uniform Lipschitz estimate with coefficient L uses the physical forward cone at that fixed tilt. Taking the limit separately at each displacement using its Gram data eliminates any need for a uniform inverse bound on the selecting mean. Mixed Gram equality now follows and clipping a continuously filtered vector recovers sharp endpoint atoms without asserting convergence of discontinuous filters under weak selection.

## Prediction root and a sharper converse

The normalization of the projection in lines 551–568 is correct for an inner product linear in the second slot. In particular the target is the conjugate of the reflected A; testing produces the expectation with the reflected f_l itself. The future projection commutes with spatial translations. The buffered transfer and angular multiplier commute after removing the transfer kernel; at remaining time zero this kernel contributes only to the explicitly discarded tail. Truncating at l=n in W_n gives tail O(exp(−cn)), better than the cap cost by 2aΛ<c. Truncating at 2n−h−1 in the dual prediction gives its sharper ordinary tail and the same cap error. The spatial multiplier costs at most exp(2nρ).

The lower test G_l has a bounded ordinary norm. Its residual is O(exp(−cl)), not O(exp(−(c−aΛ)l)), since b_j−b_l=a(j−l). The pairing against exp(−b_l H)v is positive as χ₀≥0. This gives the stated lower exponential root even without mass at the endpoint by sending the auxiliary window parameters to zero after the n limit. If the restricted spectral measure vanishes, the positive floor in the root is essential.

For a stronger check, set q=aΛ/(c−aΛ)>0. The same pairing and χ₀²≤χ₀ give
\[
 \|A\|_2 D_n+C'\exp(-2\kappa n)
 \ \ge\ \exp(-b_l\Lambda)L_{\lceil n/2\rceil}^2
         -C\exp(-cl)L_n .
\]
The first term uses 4 ceil(n/2)≥2n and nonnegative aE−|θ|. For L_n>0 choose the smallest l≥0 for which
\[
  C \exp(a\Lambda(h+1))\exp(-(c-a\Lambda)l)
       \le L_{\lceil n/2\rceil}^2/(2L_n).
\]
With adjusted constants this yields a lower bound c' L_n^(2+q) on the left. Indeed L_{ceil(n/2)}≥L_n, and if l=0 use L_n≤∥v∥. Consequently simultaneous summability of all polynomial moments of D_n² also implies simultaneous summability of all polynomial moments of W_n², by taking a sufficiently high moment before the fractional power. The proof still does not make polynomial decay into exponential decay.

## Stress insertion and low masses

Euclid/Differential.lean 21–22 and 118–120 and Phase/Mixture.lean 136–146 support using one degree-eight label and the same derivative identities in each selected phase. The transverse tensor has eigenvalues plus and minus |p|² |e₁×p|²/2 in the perpendicular plane, zero on p. Thus its squared norm is |p|⁴ |e₁×p|⁴/2. The boost block is identity on that plane. The spin-zero transverse trace, null pp and vacuum pieces vanish. As a check, for p=(0,0,k) it is diagonal (−k⁴/2,k⁴/2,0); for p parallel e₁ it is zero. The latter set is only a line and cannot remove an entire open mass shell. The spin-two contribution to 00 is the squared norm of the traceless part of pp^t/s, namely 2|p|⁴/(3s²). Local finiteness on 1≤|p|≤2 gives precisely the inverse-square integrability used.

The fixed momentum annulus p₀>0 and the strict cap p₁<Λ are used independently for the upper and lower comparisons. The exceptional line does not meet a suitably smaller ball; there the χ₀ factor and the shell density have positive lower bounds. Summing n^q exp(−cns) and applying Tonelli gives the claimed test at every fixed q≥0. The dyadic argument applies to L_n, which is nonincreasing; it need not be applied to D_n or W_n. None of the upper estimates proves a strictly smaller root for the reconstructed theory.
