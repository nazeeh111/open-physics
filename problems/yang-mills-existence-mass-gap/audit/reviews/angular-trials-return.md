# Independent proof review of the angular extremum

## Claim reconstructed

For the single refined Wilson family specified in §2, one rational complex sum of labels at \(z_1\) must excite every character in the same bounded positive energy window. For each \(g\) strictly above the largest phase threshold, a second rational sum on the \(z_i\) must satisfy \(gq_{1,f}-q_{2,f}\ge\delta>0\) everywhere. The sum and margin may depend on \(g\). This would give
\[
\max_{\xi\in X}m_\xi
=\inf_{f:\,\min_Xq_{1,f}>0}\max_{\xi\in X}q_{2,f}(\xi)/q_{1,f}(\xi).
\]
Both sides concern exact limiting data. The claim permits \(m_\xi=0\) and does not require a minimizing sum.

**Verdict — accept §7 conditional on the stated construction.** I found no blocking proof gap in the graph core, phase selection, common excitation or exchange of extrema. Two details worth making explicit are recorded below. The review does not establish a positive Yang–Mills gap.

## Evidence and reasoning

Line numbers refer to **adjacent-energy.tex** unless a source is named.

**Graph core and common derivatives, 366–405, 566–606 and 898–925.** At a strictly ordered configuration the fixed small slabs and intervening translated heat operators give the factorization in **binary-windows.tex** 581–619. The cone bounds differentiated multipliers locally by a polynomial times a decreasing exponential. For the mixed cone, spatially translate the entire second word in the average identity and apply the product tests of **marker-cost.tex** 50–67. This gives real analyticity on each strict order. The positional rule replaces a label by a raw representative at the next depth on an open set, so iteration gives every partial derivative at one prescribed configuration per order. All label depths are allowed. Orthogonality kills the Taylor series there, and Gram continuity covers time ties at distinct points. Applying a fixed forward heat shift to the dense span at shifted-back slots gives graph density by bounded spectral truncation.

The replacements are independent of the character. **EveryPhase/Pack** 117–128 and **Bid/Corners** 23–30 attach **OS/Slabs** 151–162 to the same derivative plan. **Phase/Mixture** 136–147 covers the unselected space as well. Thus a common polynomial in \(H\) or the spatial generators gives one finite list of label replacements. In §6 the integrated energy measure has an exponential moment, justifying density of polynomials with weight \(1+E^2\) by Laplace uniqueness, even for singular character probabilities.

**Selection, 622–631 and 666–865.** Midpoint reflection cancels the two cross terms of a complex autocorrelation on the unweighted lattice. Polarization then supplies the mixed complex forms. The resolvent penalty has exact excess \(\|v-v_L\|^2+LQ_1(v-v_L)\). Its near-minimizers therefore approximate \(P_0u\) in norm without a uniform rate in the spectrum. A width-two slab maps the approximants into the two measured slot sets and its initial margin bounds \(H^rB_f\). Compression of the whole reflected pair gives the integrals with weight \(|\zeta|^2\) by **OS/Slabs** 101–149 and **Phase/Mixture** 46–91. Projected words are total in the ground space. The common derivatives and analyticity separate characters of the generating slabs. Full support then permits localization at zero-probability characters by weak limits.

**Every character is excited, 1038–1107.** Write \(T\) for a raw representative of the designated centered trace. If its vector were a ground vector in phase \(\xi\), uniqueness makes it \(c_\xi\Omega_\xi\). Injectivity of heat evolution and spatial translations propagate this equality to all positive times and positions. Inserting \(T-c_\xi 1\) last therefore kills the expectation for arbitrary earlier spectators. Around any distinct configuration choose a fixed time direction avoiding the finitely many orthogonality hyperplanes of point differences. Euclidean covariance moves a neighborhood into a strict order after translation. This proves scalar real analyticity there. Connectedness extends the zero to every distinct placement. The decisive input is equality of null spaces in **Phase/Mixture** 143, which transfers the relation back to the designated phase by **Euclid/Null** 31–57. The unit exists at depth four by **Euclid/Register** 25–28 and **Euclid/Table** 75–78. A constant two-point function has zero limit after multiplication by \(s^8\log^2(1/s)\), contradicting the designated positive coefficient.

Compactness now gives a positive minimum first moment. A finite Gram matrix gives uniform rational approximation. With \(q_1\ge\delta\), the first moment outside \([a,b]\) is at most \(aM_0+M_2/b\), leaving mass at least \(\delta/(2b)\) inside for appropriate \(a,b\). This bounds every threshold above by \(b\). The ratio test makes \(\{m_\xi<g\}\) open, so the largest threshold is attained.

**Exchange of extrema, 1115–1232.** The spectral theorem gives the lower bound. For the reverse, continuous compactly supported spectral tests of fixed words are continuous in the character by heat polynomial approximation. A finite cover supplies low-energy trials. The time-axis slots and common finite-dimensional quotient action give finitely many circle weights, bounded uniformly over the trials and characters. **Spec/Closed** 34–47, **Euclid/Stress** 31–48 and **Phase/Mixture** 142 give continuous actions commuting with the reflected adjoint on these quotients.

For \(A=\{E>0,p_1=0\}\), conjugating translations by a boost transports the joint spectral measure by the dual linear action, by uniqueness of Fourier transforms. On \(A\) the new first momentum is \(\pm E\sinh t\), disjoint from zero for \(t\ne0\). Strong continuity forces the range of the projection on \(A\) to vanish. **Fields/System** 92–106, 124–135, **Next/BOUNDARY/Core** 156–162, 198–215 and **EveryPhase/Extension** 51–56 give the representation, projection identity and surjectivity needed on the entire reflection space. Consequently \(P_1+iP_2\) is injective on positive energy in its domain. No uniform lower bound on its modulus is needed.

Choosing \(r_i=(i-1)(2L+1)\) makes the shifted angular bands disjoint. Since \(H\) commutes with these rotations and strongly commutes with the momenta, the filtered sum has no cancellations. Its first moment and excess are continuous and strictly positive on compact \(X\). If \(\|e^{-\alpha E}(P-\varphi)\|_\infty\le\epsilon\), the squared graph error per trial is at most
\[
\epsilon^2\int (1+E^2)e^{2\alpha E}\,d\mu_{u_i,\xi}.
\]
A backward shift by \(\sigma>\alpha\) bounds this uniformly because \((1+E^2)e^{-2(\sigma-\alpha)E}\) is bounded. The dual Laplace argument at 1203–1209 supplies a single polynomial. Finite summation and then rational approximation preserve the two strict margins. This produces the required sum for each \(g>m^*\).

## Clarifications and discriminating checks

- **A1 · Low · 1128–1130, 1225–1231.** The denominator test requires \(\inf_\zeta Q_1(B_f\zeta)>0\) over normalized preparations. Individual positivity could miss a zero at a character of probability zero. For Lebesgue measure on \([0,1]\) and \(q_1(x)=x^2\), normalized densities \(k\,1_{[0,1/k]}\) give \(1/(3k^2)>0\) tending to zero. Likewise a maximum over characters may be only a supremum over preparations. The point-mass argument resolves both distinctions. Displaying the infimum and supremum would remove ambiguity.
- **A2 · Low · 402–415, 1067–1093.** **Nonperturbative/HeadlineSpec** 84–95 states the trace specification. The matching proof for this very refinement is in **Nonperturbative/Headlines** 19–36, using **Nonperturbative/Continuum** 28–48, **Independent/Core** 18–23 and **Integration/ManuscriptTraceTests** 62–71. **TraceExtension/WilsonTrace** 47–53 and **TraceExtension/LogScaling** 73–75 identify the same selected centered depth-four pair and normalizing factor. This resolves the provenance check. A direct link to the proof would make it easier to verify.

## Independent controls and limits

Both §7 comparisons survived exact rational controls. For the example at 1234–1244, even allowing all common energy polynomials on constant trials only gives sections \((I-P)c+Pd\). If \(c\ne0\), choose the projection onto \(c\). There the trial vanishes or has ratio four. For \(c=0\), every nonzero value has ratio four. Hence energy polynomial closure alone cannot justify the exchange.

After adding the angular circle, the low projection of \(e_1+\tfrac12 e^{i\theta}e_2\) has squared norm at least \(1/4\) for every projection. The common polynomial \((4-E)/3\) isolates it. At \(g=2\), adding \(\epsilon(E-1)/3\) changes the worst excess to \(1/4-8\epsilon^2\). The control also shows how overlapping weights or a zero multiplier can kill a trial.

- The angular control in **adjacent_energy_check.py** ran as part of the full script with Python 3.14.7. All assertions passed, including 36 angular form checks, 12 overlap discrepancies and 80 constant-section tests.
- **python3 -B work/ym20/angular_trials_audit.py** passed. Among 5,476 polynomial trial pairs, 136 vanished and 5,340 had ratio four at the chosen ray. The 74 angular samples gave minima \(1/8\) and \(-1/4\) at leakage \(1/8\) and \(1/4\). Five endpoint scales and 129 moving-tail measures passed. The circle model tests the angular algebra only.

## Review record

One bounded, fresh reading of Stack+ packet `1916ecde25a96070b8fe73543200e6a6c02d8d5ec418e578c4e2caf58a562593`. The article SHA-256 was `f1bae804b76f659f522407b3164db7664e62c1ed1421cc400a363af16cc60bd5`. I read the manifest and pinned article with **stack+ review show**, including **--file**, and checked current integrity. I read the script, companion passages and October Lean sources identified above. Additional definition checks at project revision `319ecd5274241200b27bb5b143a59133fd670ea6` covered **OS/Dynamics**, **OS/Schwinger**, **Labels/Reference**, **Euclid/Words**, **Euclid/Lift**, **TraceExtension/Centered**, **Fields/Spectrum**, **Heat/Lift**, **EveryPhase/Projection**, **Spectral/Frequencies**, **Mink/Poincare** and **Mink/Boost**. Lean paths are relative to the October submission’s **YM** directory. I checked source statements and their connections. Rebuilding the October development, validating its entire construction and auditing the cutoff convergence in §3 were outside this pass.
