# Referee report on Euclidean time samples for a signed thermal rate

Reviewed the packet `fbdf3ae99ff454bee16c25cded57d439fc415a368d318a71fcb177f6b1203020` in `space-rate/lag`. The current review verification returned verified integrity with an empty stale map twice. The SHA-256 of `thermal-samples.tex` is `6f612bfa37639d427d54f73b40b58766894056ff953967fe644735c5318e0169`. All line references without a filename are to that source. I used the pinned requirements, article, controls and four companion sources. The handoff supplied context.

**Verdict.** I found no blocking or major error in the conditional sampling theorem or either stated lower bound. The independent argument below also covers deterministic adaptive lag queries in the abstract trace model. For sublinear query counts and a sufficiently narrow fixed box the two indistinguishable traces can attain the *exact* kinematic rate and infinity. These are extensions of the pinned claim. They do not estimate an interacting Wilson probability.

## What is recovered

For fixed target, resolution, cap and time fraction, choose the common spacing first. At each late physical period take the fine mesh limit of a finite list of normalized, spatially weighted expectations. Then take the upper logarithmic rate along the given periods. Shrinking the resolution gives the local rate capped by the prescribed \(H\). One may repeat for increasing caps. Only the distinct Euclidean times have linear count. The probability law, calibration, period refinement and physical identification are held fixed. A local rate of this law bounds an input energy in every tested supported phase by the interpolation argument. It need not equal any particular phase threshold.

### Consequential distinctions

| Severity if overlooked | Evidence and effect | Observation that resolves it |
| --- | --- | --- |
| High for any physical conclusion | Lines 519–554 and `evidence/spacelike-transfer.tex` 1291–1387 use interpolation in one comparison and matching to the same character. The resulting inequality runs \(I\le p^0\). | A positive upper limit of the recovered rate divided by \(B^\xi\) along the stated spacelike targets, in the ordered limits, would exclude a tested gapless character. There is no such observation in this packet. |
| High for an attempted numerical certificate | Lines 368–391 and 505–515 allow an enormous coefficient norm. The stated absolute input error is for the already normalized spatial sums. | Verify that the errors after normalization and spatial summation obey the exponential budget at each period. A fixed absolute error in raw disagreements or an uncontrolled choice of mesh versus period would leave the rate undetermined. |
| High for a broader complexity claim | Lines 571–601 use a pair of model sequences depending on the queries. Lines 831–865 instead assume a pointwise bound for a linear filter. | A Wilson lower bound would require realizability in the constrained Wilson class. A randomized query bound would need a guarantee against random choices with the instances fixed. Neither follows from the comparison below. |
| Low, optional clarification | The cutoff \(d\), the degree multiplier and the coefficient bound depend on the resolution. The general grid theorem permits an arbitrarily sparse sequence of spacings. | The stronger small-resolution cost at lines 382–391 uses the extra grid growth condition or a comparable spacing. The main theorem needs only the weaker fixed-resolution assertion. |

These distinctions are respected by the source. I would retain its qualifications.

## Upper construction and rate

* Lines 215–253 give \(4\sum n_j\le 8cPR_*\) by the finite geometric series. The weighted coefficient expansion multiplies the norm by at most \(\exp((L+m_Pd)T)\). For each finite list the Chebyshev recurrence bounds the logarithm by \(O(P)\). A first admissible reciprocal spacing on the specified regular grid costs \(O(PR_*\log(2R_*))\). This has the claimed exponential order in \(H/\delta\) with \(T,H,\lambda\) fixed. No uniform constant as \(\delta\downarrow0\) is implied.
* On the central annulus the chosen dyadic group has \(D>|y|/8\). The two groups give penalties at least \(P|y|\) and \(4HP\) in the logarithm of the square. They are separate copies even when their radii \(D\) coincide. The prefactor costs \(P|y|/2\) and the fixed \(2J\log 2\) is absorbed for sufficiently large \(P\).
* The unspecified inner radius at lines 281–290 admits a useful explicit choice
  \[
  \eta=\frac{\delta}{32\sqrt{1+H/\delta}}.
  \]
  For \(|Y|\le D_j/2\), differentiate \(\operatorname{arcosh}A_j\) with respect to \(Y^2\). The loss is the integral from 0 to \(Y^2\) of \(1/\sqrt{(D_j^2-u)(R_j^2-u)}\), at most \(4Y^2/(3D_jR_j)\). The prescribed groups have \(c\sum 1/D_j\le33(1+H/\delta)/\delta\). Since \(|Y|\le2|y|\), the normalized logarithmic loss is at most \(|y|/2+(32c/3)y^2\sum 1/D_j\), below \(\delta\) on this radius. It tends to zero uniformly in large \(P\) as \(y\to0\) at fixed resolution.
* On the two tails, the constant multiplying \(cP|y|\) in lines 294–323 is bounded by \(2(2e\log6+4e\log2+4(1/e+1/16))<46.5<50\). For negative \(y\), division by the endpoint weight leaves \(L(y+2T)\), bounded by \(-7L|y|/8\) on the stated tail. The two signs leave at least \(P|y|/8\) of decay, sufficient by \(R_0/2\ge16H\).
* Positivity permits restriction to the small box and a single endpoint integral for the negative tail. From the upper sandwich one obtains the lower bound on \(J_\delta\) along a subsequence realizing \(I_\delta\), also if this limsup is infinite. The preceding explicit modulus improves the upper side to \(J_\delta\le I(T,\mathbf k_*)\) at every fixed resolution. Indeed restrict to \(U_r\) for any \(r<\eta\), bound the loss by the displayed modulus at \(r\), take the period limsup and then send \(r\) to zero. This argument never sends the filter spacing to zero with the period. In particular a one-sided positive-rate test can use one fixed filter resolution per \(B\). The identification of the full capped local rate still uses the outer resolution limit.
* An additive error \(\epsilon_P=e^{-3HP}\) changes the corrected real estimate to a number in \([Z,Z+2\epsilon_P]\). With \(-\log 0=+\infty\) this preserves the capped rate even for zeros. The alias term \(O(b_P^2e^{\delta P})\) also lies below the cap error scale needed for recovery. Its derivation uses the nonnegative integrated weight after summation and the second spatial moment, so there is no factor of the coefficient norm on that term.

## Wilson endpoints and the physical inference

The signed plaquettes give \(Y\) odd under time reflection (`evidence/clover-section.tex` 95–125). Conditioning on the two private links gives the product of the reflected and translated \(Y/2\) values when the neighborhoods are disjoint (891–909). For \(0\le s\le2L\) the center separation and its complement are at least \(2t_0\). For a fixed centered half-width \(r<t_0\), both empty lengths are at least \(2(t_0-r)>0\), using `evidence/thermal-edges.tex` 423–435. Thus no transfer null mode survives and the two endpoints are legitimate shifted correlators. Exchanging the real \(Y\) values and translating gives the stronger relation
\[
 B_h(s,\mathbf z)=B_h(2L-s,-\mathbf z).
\]
This uses no parity assertion about the private link. The pair at zero displacement has equal anchors. The weighted joint comparison at `evidence/clover-section.tex` 1091–1163 identifies the normalized weak limit on the original short collar. The endpoint argument then handles long lags separately. In particular the mass of \(\{x<-R\}\) weighted by \(e^{-s x}\) is at most \(e^{-(2L-s)R}\) for every interior \(s\). This is the missing control if one tries to extrapolate only a collar error.

At zero displacement the limiting energy marginal \(\nu_P\) even satisfies
\[
 d\nu_P(-x)=e^{-2Lx}d\nu_P(x).
\]
Indeed the symmetry passes at all common interior grid times, hence at every interior time by continuity. The finite tilted measure \(e^{-Lx}\nu_P\) has a bilateral Laplace transform on \((-L,L)\) equal to its reflection. Uniqueness follows by analytic continuation there to the imaginary axis and uniqueness of the Fourier transform. This proves the identity, including equality at the endpoint. Lower semicontinuity alone gives only the inequality required in the article. The audit includes a sequence of probabilities with both anchor integrals equal to one but a strict limiting inequality once the reflection symmetry is omitted.

At fixed \(P\), spatial momenta are isolated in a common discrete grid. The plus Fourier convention selects the minus-sign character in the transform. A coarser physical subgrid adds the congruent modes, each extra mode of norm at least \(\pi/b_P\) for large \(P\). The second-moment input and the full torus comparison are in `evidence/spacelike-transfer.tex` 1142–1202. Local spatial convergence alone would not identify that distribution.

For the physical use, take any sufficiently small smooth bump inside the box, positive at the transfer. Its squared integral is at most the box mass, and the block exclusion in `evidence/spacelike-transfer.tex` 1339–1387 bounds the bump rate by the input energy. The continuity and full support step there is what includes zero-probability characters. With the hypotheses of `evidence/bounded-transfers.tex` 882–944, the boost at \(\beta=3/4,\theta=1\) gives \(O(\max\{B^{\gamma-1/4}, B^{2\gamma-3/4}\})\) at any \(\gamma<1/2\) sufficiently close to \(1/2\). Both exponents can exceed a given \(\xi<1/4\). This proves the advertised little-oh implication for every already matched gapless character. The constants need not be uniform in the character or in the shrinking \(B\).

### A shorter one-sided check

On the same periodic inputs, `evidence/thermal-edges.tex` 94–154 gives the bump rate \(\alpha(g)\le m_\chi\). At zero spatial displacement put \(M_P=C_P(L,\mathbf0)\) and, at a fixed common \(a>0\), \(D_P=C_P(L-a,\mathbf0)-M_P\). Reflection gives
\[
 D_P=2\int_{x>0}e^{-Lx}(\cosh(ax)-1)d\nu_P(x)\ge0.
\]
For \(R_P(g)=\int_{0<x<g}x^2\,d\nu_P\) one has
\[
 a^2e^{-Lg}R_P(g)\le D_P
 \le a^2\cosh(ag)R_P(g)+2e^{-(L-a)g}.
\]
Thus a positive upper logarithmic rate for \(D_P\) is equivalent to such a rate for \(R_P(g)\) for some fixed \(g>0\). Also \(f_g(x)^2\le C_gx^2\) and \(M_P\ge e^{-Lg}W_p(g)\). Each of the two lag statistics \(D_P,M_P\) therefore has upper logarithmic rate at most \(m_\chi+g/2\) for every fixed \(g\), hence at most \(m_\chi\). A verified positive rate of either gives a one-sided gap criterion without a spatial projection. The neighboring-lag difference removes a possible zero atom. Neither statistic recovers the prescribed positive-energy local rate. A pair at \(x=\log(2)/P\) and its thermal reverse has only polynomially small \(D_P\) although the flat bump at \(g=\log(2)/2\) has positive exponential rate.

## Lower comparisons in the packet

The real recurrence at lines 633–643 uses at most \(N\) roots in \((0,1]\). A polynomial numerator of degree below \(N\) and the reciprocal-product coefficient bound give the stated factor. For the complex continuation, the interval to the right of the positive hole is inside \(S\) because \(R/2\ge2\delta\). The interpolated powers have \(\operatorname{Re}\zeta\ge N\), \(|\zeta|\le3N\). Integration of the derivatives over simplices bounds divided differences by \((4N)^j/j!\) independently of the node spacing. The Newton factors cost \(2^j\) each in degree \(j\). Summation gives \(e^{8N}\), including coalescent limits after merging identical exponents.

At either vertical edge of the rectangle,
\(H_2=\sqrt{(\delta/T)(1+\cosh v)}\), so it reaches one exactly at the stated threshold for the reflected hole. The real part of the analytic arctangent is \(\pi/4\) on the open right semicircle, so the open horizontal edges are covered. The corner poles can be taken as \(\log(D/|z-z_c|)\) with \(D\) larger than the diameter. At the center the factor on \(\log M\) is at least \(3/4\). The bound \(Re^{-V}\le4\delta\) gives the constant 64 with slack. The coefficient proposition has no second hole. In its final estimate the assumed contrary cost divided by \(HP\) contributes less than \(2/\pi\) after the exponential factor. The remaining positive terms are bounded by \(1/(2\pi)+(8/\pi)(2e^{-8}+1/32)+o(1)\), leaving ample room even at \(H=32\delta\).

The dual separation and finite trace construction preserve the lag-zero mass, the opposite momenta, the simple ground state and the cone. The rounding error is at most \(\pi/P\), covered by \(h_P\). The common extra pair bounds the normalizer below. The \(O(P)\) additional levels contribute \(O(P^{-1})\) at heat time \(P/4\). The term at \((T,K_P)\) is eventually in every fixed neighborhood. Conversely the triangle inequality costs input energy at least \((K-T-2r)/2\) there. The proof counts only nonzero entries because the observable is a direct sum of two-level blocks. This explains both the lower endpoint and the absence of an exponential multiplicity correction.

## Extension 1. Deterministic adaptive lags

The same two inequalities on the rate of the hard instance hold for a deterministic algorithm selecting at most \(n_P=O(P)\) times from past exact readings, even if the Hamiltonian, the anchor and the whole spatial function at each queried lag are given. Only the observable differs between the instances. Here is a way to fix the baseline *before* the algorithm chooses the lags.

Use the budget \(N=2(n_P+1)\) for \(V,R,S,A_P\) in lines 621–738. Split \(S\) at \(K_P\). On each resulting interval \([a,b]\), the restriction \(G=wF\) is a sum of at most \(N\) exponentials with real exponents in \([-P,P]\). Continue the formula of that piece alone. Let \(\ell=b-a>0\), \(M=\max_{[a,b]}|G|\), \(A=8N+3P\ell/2\).

1. On the disk \(|u-\ell/2|\le\ell\), \(|G(a+u)|\le e^A M\). For \(\operatorname{Re}u\ge\ell/2\) apply the paper's power interpolation to \(e^{-Pu}G(a+u)\) on the first \(N\) points \(j\ell/(2N)\). The nodes are in \((0,1]\), and \(\zeta=2Nu/\ell\) satisfies the same two bounds as before. Undo the tilt at cost \(e^{3P\ell/2}\). On the other half use \(G(b-u)\) with the reflected coordinate.
2. Put \(g(z)=G((a+b)/2+(\ell/2)\cos z)\). For \(|\operatorname{Im}z|\le1\), the argument stays in that disk since \(\cosh 1<2\). The maximum principle on each half of the periodic strip gives \(|g(z)|\le M e^{A|\operatorname{Im}z|}\). Apply it to \(\log|g|-\log M-A|\operatorname{Im}z|\) separately above and below the real axis, with the zero function handled directly. Cauchy's estimate on radius \(1/A\) now gives \(|g'|\le eAM\) on the real line.
3. Use angles \(j\pi/q\), \(0\le j\le q=\lceil\pi e A\rceil\). A maximizing real angle lies within \(\pi/(2q)\) of a node. Thus \(M\le2\max_{\mathrm{grid}}|G|\). Include singleton intervals directly. Combining the pieces gives a single grid \(\mathcal G_P\subset S\) of \(O(P)\) points, independent of the lag choices. Here \(R\) stays bounded at fixed resolution and bounded \(n_P/P\).

Build the common Hamiltonian of lines 761–785 with every grid point and \(T\). Give the baseline observable squared weights \(1/2\) at every grid point and zero at \(T\), keeping the common anchor. Run the algorithm on that instance. For its actual lag list augmented by zero, the norm lemma and the grid bound imply
\[
 v(T)=\sum_{x\in\mathcal G_P}a_xv(x),
 \qquad \sum|a_x|\le2e^{A_P}.
\]
This follows by exactly the convex separation at lines 744–754. Now give the other observable squared weight \(\epsilon=e^{-A_P}/4\) at \(T\), and \(1/2-\epsilon a_x\) at every grid point. All are in \([0,1]\). Both instances have the same full answers and the same anchor. By induction all subsequent choices coincide, including the stopping decision. The number of levels, heat trace and rates retain the original bounds, since the extra factor four has vanishing logarithmic cost per period. The argument requires a fixed deterministic rule with a known budget. It gives no distributional guarantee for randomized algorithms.

## Extension 2. Exact kinematic rate for sublinear sampling

When \(2\delta<K-T\), one can give an even simpler deterministic adaptive pair with
\[
 (K-T)/2\le I^+\le(K-T)/2+(\log6)\limsup n_P/P.
\]
In particular **\(n_P=o(P)\) misses the exact kinematic rate at a fixed admissible resolution**. The new bound can be used alongside the logarithmic bound in the paper.

For \(0\le x\le K_P\) the response vector is precisely \(2e^{-PK_P/2}\cosh((L-s)x)\) in each row. Put \(r=n_P+1\) and use \(r\) fixed nodes \(y_j=x_j^2\) at the Chebyshev extrema of degree \(r-1\) on \([(T+\delta)^2,(T+2\delta)^2]\). For \(r=1\) use the left endpoint. These \(x_j\) are outside the hole and below \(K_P\) eventually. Give them baseline squared weights \(1/2\), give \(T\) weight zero and run the algorithm. Include lag zero, merge equal absolute rates \(|L-s|\), and pad with extra distinct rates to \(r\) rows if necessary.

For ordered distinct squared rates \(\theta_i\ge0\), the determinant of \(\cosh(\sqrt{\theta_i y_j})\), divided by the Vandermonde in the \(y_j\), is positive and coordinatewise nondecreasing on nonnegative ordered nodes. To see this, truncate the positive series, expand the determinant by minors and then pass to the limit. A term has factors
\[
 \det(\theta_i^{m_j})\,
 \frac{\det(y_i^{m_j})}{\prod_{i<j}(y_j-y_i)}
 \prod_j(2m_j)!^{-1},\qquad 0\le m_1<\cdots<m_r.
\]
The normalized alternant has nonnegative coefficients. For a direct induction put \(t=y_r\) and, in descending order, subtract \(t^{m_j-m_{j-1}}\) times column \(j-1\) from column \(j\). Expand the last row and factor \(y_i-t\) from the other rows. After cancellation against the Vandermonde, what remains is \(t^{m_1}\) times the sum of the lower-order normalized alternants with \(m_i\le k_i<m_{i+1}\), multiplied by \(t^{\sum_i(m_{i+1}-1-k_i)}\). The leading tuple \(m_j=j-1\) gives strict positivity in the series.

Cramer's rule now bounds each coefficient representing the target column \(y_0=T^2\) by the absolute value of the ordinary polynomial Lagrange cardinal function there. Replacing any column by \(y_0\) and sorting decreases each ordered coordinate, so only the Vandermonde ratio is needed. The cardinal signs alternate at this exterior point. Their absolute sum is the Chebyshev magnitude at the affine image of \(y_0\), whose absolute value is at most 3. Consequently the sum is at most \((3+\sqrt8)^{r-1}\le6^{n_P}\). Use target weight \(1/(2\cdot6^{n_P})\) and correct the baseline weights as above. The same trace calculation gives the displayed rate.

For any \(\delta<K-T\) the same exact sublinear conclusion follows by replacing \(T+2\delta\) by any fixed \(b\) strictly between \(T+\delta\) and \(K\). The base of the exponential changes to a finite constant depending on the interval. Crossing \(K_P\) loses the common cosh prefactor, so this last argument must respect the width restriction.

## Reproduction

Run `python3 -I -B thermal_samples_audit.py` from the project root. Its SHA-256 at review was `3ef70a6efed4424d6179706eb82acd3aa2c7653ece8407435f4a00dfcc161228`. All seven groups passed. The pinned `thermal_samples_check.py` also reproduced `checks.log` byte for byte.

The independent controls include exact complex interpolation on seven distinct rational nodes all rounding to 1.0, exact cosh determinant ratios, a sampled bound on both branches of the angular grid, and direct summation of a common 30-level Hamiltonian. The latter constructs the baseline first and uses a symmetric Laurent polynomial vanishing on the five adaptively selected lags 26, 28, 25, 27, 29 and the anchor. All Fourier coefficients agree there and on their reversals. Lag 1 differs. To keep this example rational the extra pair energy is \(\log 2\), and the common level shift is rounded upward by less than \(4\log(2)/P\). A first feedback rule accidentally took the same branch on a zero-signal control. The revised test explicitly checks that this alternative changes the trajectory. The finite controls test the identities and limits of the argument. No claim of a Wilson spectral rate or an independent verification of the external continuum construction is made.
