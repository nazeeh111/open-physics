# Independent referee report on bounded spacelike transfers

**Decision.** The two threshold statements and the three thermal implications survive my checks under their stated hypotheses. I found no blocking mathematical error. The conclusion is conditional. There is no estimate of the calibrated Wilson probabilities that would exclude a gapless phase, and the packet does not establish that the external construction satisfies the inputs.

I reviewed Stack+ packet **5a3efb0dabe6ff7675c253f5ecb62337e1baadf97e1b80670016ecd181fbb2aa**, source SHA-256 **4e8c432d6863c21ccddec17b7e77a34edc275bf35abcfed78716e01dbc833e51**. Verification with the current files reported verified integrity and no stale entries. The copies of ordered-fields, thermal-edges, spacelike-transfer and curl-weight in the evidence folder matched the specified working copies byte for byte. I also consulted the power comparison and its hypotheses in sector-cap. I left the packet unchanged. Line numbers below refer to the pinned TeX.

## What the claims require

* At fixed positive transfer ceiling \(R\), every direction has lowest possible input energy tending to \(m\) as the invariant length \(B\downarrow0\). The set in the infimum consists of support points of bounded spectral rectangles. The input and output need not be eigenstates.
* In a gapless representation the two additional estimates (lines 636–657) and the indicated dyadic upper bound give a pair of endpoint energies below \(B^\gamma\) for each strict \(\gamma<1-\theta/2\). At \(\theta=0\) a single multiple of \(B\) suffices. The estimate for \(\theta=1\) uses finite inverse second moment and retains the two comparison assumptions.
* With the specified ordered periodic limits, a smooth filter positive at a supported transfer gives a rate no larger than the input energy. This direction of inequality is essential. Presence of a low-energy block obstructs fast exponential decay. It supplies no positive rate.
* The first two conclusions concern one representation at a time. The normalized periodic reading is common. Full support and continuity of the entire buffered norm permit individual exclusions in every tested character. A uniform gap additionally needs the open stability and compactness theorem for the full character family.

## Attempts to falsify the proof

### Field and charge domains

Lines 196–247 and 293–352 use finite-energy point forms only between cuts. In the two terms with intermediate energies, the vectors supplying rapid decay are respectively \(A\Omega\) and \(A^*\psi\). Both are in the smooth energy domain. On each band of unit width, differentiating any translate costs only a fixed power of the band index. Hence termwise differentiation of each fixed order is legitimate and the resulting functions are bounded. The causal support belongs to the difference. For the spatial charge integral, locality confines a compact interval of times to a common ball, so conservation gives constancy before the large compact cutoff is inserted. At large \(L\), \(L/4+C_A<L\), and the charge test reads exactly that constant. The two half-time transforms at imaginary rest have opposite signs as required.

These hypotheses match ordered-fields lines 380–435, 495–577 and 579–669. The extension by smooth energy norms is what allows the chosen cut vector to replace a polynomial word. Neither the existence of a bare field vector at the origin nor invariance of the original word domain under sharp projections is needed. The boost argument for block supports uses fixed smaller rectangles and analyticity of finite tensor coefficients, followed by conservation and separation of the disjoint joint spectra. It would fail without the tensor and point-form covariance assumptions.

### Angular continuation

Lines 355–425 pass the elementary tube test,
\[
  |\Im z|-|\Im\xi|=\frac{2b^2(\Im z)^2}
    {(|z|^2+b^2+|z^2+b^2|)(|\Im z|+|\Im\xi|)}.
\]
On every fixed disk this gives \(c_L b^2|\Im z|\). At either branch point the averaged function is locally even in the independent spatial radius by the antipodal map. A power series in its square removes the branch. Opposite tube profiles have full convex hull. The distributional boundary values agree on each real neighborhood by the missing-block condition, which is exactly the local hypothesis of [Bros and Moschella, Appendix A, Theorem A.3](https://arxiv.org/pdf/gr-qc/9511019#page=49). Compactness of each sphere permits integration after gluing. No lower bound on the thickness of those neighborhoods as \(B\) changes enters the argument.

Spatial differentiation introduces no boundary term at the time split. Four changes of variables and one inverse curl give \(s^{-5}\). The volume bound in rescaled time integrates against the tube exponential at a cost \(O_L(b^{-8}|y|^{-4})\). The inverse square-root factors from the branch points have locally integrable logarithms with uniformly bounded positive singular parts on disks of radius \(1/2\), even as the points coalesce. Disk submean for the logarithm suffices, with the identically zero case immediate.

### Real pairing and polarization

Lines 438–530 handle a genuine risk. A first-term matrix element has no regulator-independent bound on the total variation of its putative two-spectral-variable measure. In the independent script orthogonal Hadamard blocks with operator norm one already have summed absolute coefficients \(2,4,8\). At positive damping the multiplier is in \(H^3(\mathbb R^4)\). Its inverse transform is in \(L^1\) by Cauchy–Schwarz since \((1+|x|^2)^{-3}\) is integrable in dimension four. The difference after the energy cutoff is a smooth compact test disjoint from both separated frequency supports. Only the cut multiplier needs uniform \(H^3\) control as damping disappears. Its mixed derivatives are uniformly bounded on the annulus for bounded \(v\), and \(O((1+|v|)^{-1})\) on the tails. At fixed positive damping, spatial inversion on the annulus followed by the negative-time integral agrees with that pairing. Indeed integration by parts in the three spatial Fourier variables costs a polynomial in absolute time absorbed by the damping. These steps justify splitting the two bounded functions after the averaging operation.

The second term on the bounded cut is a genuine cross spectral measure. At \(r=|\mathbf p|\) the transverse entries of the boosted spin-two projector have common weight \(r^2/(2\sigma)\), with no scalar or punctured-null component. The radial measure is \(r\,dE/(4\pi^2)\), and the curl trace adds \(r^4/\sigma\). This reproduces the stated \(5/2\) power in the shell density. The spectral calculation agrees with ordered-fields lines 1300–1341 and 1442–1491. For the filtered norm squared the four powers are \(s^{-6}\) from the squared spatial test, \(s^2\) from shell volume, \(s^2/\sigma\) from polarization and \(s^2/(\sigma+B^2)^2\) from the resolvent. They leave exactly \(\mathcal Y^2\). A nonlongitudinal null term would invalidate this count. The null example in the packet is a useful negative control.

### Uniformity and powers

The bump in lines 551–559 has \(C^k\) cost \(O(b^{-\epsilon/2})\) and the selected order of vanishing moments absorbs \(b^{-8}\). The conformal potential for the slit \(I\) gives the stated harmonic majorant. Its denominator tends to infinity with \(L\). Fix \(L\) after \(\epsilon,k\), before taking any shrinking scale. Cauchy's derivative estimate gives the additional factor \(b\). Division by the full nonnegative real bound makes the propagation constants independent of \(M,A_0,s,B\) under the specified \(C_0\).

For the qualitative theorem the centered word removes the vacuum intermediate state, so the first frequency is at most \((m+s)-m=s\). One fixed cut, word and \(s\) give a uniform \(\mathcal Y\le C_s/B\). The master estimate tends to zero. The spatially invariant part of the cut is the vacuum line by the disjoint boosted rest rays and strong continuity. Equal input and output energies can be split by an arbitrarily small boost within the strict margins.

For the quantitative theorem the propositions of curl-weight at lines 309–315, 548–552 and 655–663 give the two additional estimates for sufficiently large fixed integers \(N\) on their local-net, absolute-value projection and angular-action hypotheses. Sector-cap lines 76–149 supply an alternative comparison on their explicit measurement hypothesis. These results are not consequences of a vacuum shell density alone. The ordered-field bridge is given in ordered-fields lines 550–577, 634–658 and 709–726.

Lines 705–718 use the shift \(E\mapsto E+s\) at fixed mass. Its density increases and the new squared momentum is at least \(s^2\). The norm lower bound follows before normalization. The test Fourier transform is bounded below because both energy and spatial norm are less than \(2s\). The rescaled band argument removes the large phase \(\ell\) first, then integrates by parts with uniformly bounded remaining time generators. This works also after a subprojection within a band. Thus \(M=O_N(W^2)\), \(A_0=O_N(W)\), and \(B b^{1-\epsilon}/s=b^{2-\epsilon}\). The extra margin \(K>L+3\) covers closed projector endpoints.

At the near maximum, polynomial growth first gives \(x^{N-p}\lesssim a^{-5}\), where \(N>p+5\) suffices to force \(s=ax\to0\). The dyadic estimate then gives \(x^{N-5+\theta}\lesssim_N a^{-\theta}\). All choices of \(N\) are made before \(B\) varies. The strict inequality \((1-\eta)(2-\epsilon)>\theta\) absorbs the logarithm. At \(\theta=0\) the ratio \(s/a\) is bounded independently of \(D\), so \(D^{-1}\sqrt{1+\log(C_N D)}\) tends to zero. This handles the linear claim without extrapolating a strict power estimate to an endpoint.

### Periodic family and rate implications

The local rate implication is already present in spacelike-transfer lines 1229–1387. In the finite trace formula (thermal-edges lines 421–509), moving the empty heat to the column multiplies the signed-transfer law by \(e^{2b k^0}\). It therefore selects the lower input for \(k^0>0\). With \(v_0=P/2-w\), interpolation gives exponent \(u/v_0\) on the squared norm and \(P/v_0\to2\). Use the character average of the whole nonnegative norm for each fixed \(u\) after the regulator limits. Continuous energy cutoffs below \(\lambda'<\lambda\) detect positive average if any supported character has such weight, contradicting the bound for large \(u\). This works even for a character of probability zero. The fixed-period spatial modes require the full torus grid and the signed energy anchors, as stipulated by spacelike-transfer lines 1142–1227. The forty-four-link reading additionally uses its weighted joint-measure comparison before any increasing-degree polynomial.

For the arcs, a slightly larger exponent gives little-oh on the stated interval. For the single point the rapidity ratio costs at most the larger of \(B^{\beta-1}\) and \(B^{\gamma-\beta}\), up to a fixed constant. Multiplying by \(B^\gamma\) and then choosing \(\gamma\) near \(1-\theta/2\) gives both strict restrictions on \(\delta\). Positivity on a curve is used only to pick open rectangles and smooth multipliers. The thermal law may assign the curve zero mass. No estimate uniform in the filter as \(B\to0\) has been used. The normalization and the two regulator limits precede any change in \(B\).

## Editorial findings

* **Low severity, lines 444–445.** The real lemma refers to the vanishing hypothesis of the disk lemma while using \(G\) and the same \(s,b,L\). Restating \(L>12\) and \(0<B<s/2\) in that sentence would make standalone use immediate. Those conditions are already given by the preceding introduction. The observation resolving this point is a statement or cross-reference including those parameter restrictions.
* **Low severity, lines 811–814 and 937–944.** Readers can miss the fact that \(\theta=1\) being automatic does not supply the quantitative comparison or the angular lower bound. Specify “every tested phase satisfying the two quantitative estimates” in the final single-point inference. The preceding corollary already includes the dependency. To extend it to every supported character one must invoke the ordered-system hypotheses in all of them.

I found no major or critical defect in the pinned argument. This assessment takes the explicit physical and periodic hypotheses as given. It does not independently validate the external formal development, assess the availability of a new Wilson rate, or verify the optional Lean module.

## Independent controls

Run the adjacent script with **python3 -IB bounded_transfers_audit.py**. I ran it successfully. Its checks cover 108 boosted covariance entries, a growing-variation family for the first term, inverse-square-integrable atoms with a slow tail, the shifted shell lower bound, the finite thermal tilt and interpolation exponents, a continuous phase law with a zero-weight minimizer, 392 lightcone-coordinate cases, angular moments and signed differences. The last two checks also support the separate extension note. They do not establish any continuum limit or replace the analytic arguments.
