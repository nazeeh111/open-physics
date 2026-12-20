# Independent referee report on fixed positive frequency

Packet **03f5111b2fcf0bca5e5f2a9575bea742ddafe401d5952dd4143a08090d4cb2c1**. The reviewed source has SHA-256 **320133d779493b4e4c12722ab66577d979d657504fadb45ee4b8144047660a3a**. I used Stack+ review show for the snapshot and verified it against the project before and after the mathematical review. Both checks reported verified integrity and no stale inputs.

I read the target paper/fixed-frequency.tex, the relevant proofs in paper/bounded-transfers.tex, paper/spacelike-transfer.tex, paper/ordered-fields.tex, paper/sector-cap.tex and paper/curl-weight.tex, and the fixed-frequency byte comparison log. Paper paths are relative to the problem directory. Line references below refer to this packet. I left these files unchanged.

## Intended result and verdict

The object is the support of bounded-energy blocks of a single momentum density. An exactly prescribed spacelike difference can belong to that support even when the spectral measure of the singleton is zero. In a gapless representation satisfying Section 2, for each fixed exponent below one and each compact interval of strictly positive frequencies there must be late lengths on **one subsequence** serving all frequencies in the interval and every direction. The input energy divided by that power must tend to zero uniformly there. The Wilson application is an implication from a large-period decay rate after removal of the mesh.

**Accept the two conditional implications.** I found no major error in the power proof, orbit minimization, or transfer of the criterion to the stated periodic hypotheses. There is a minor qualification to an illustrative asymptotic. The regularity assumption for an all-length limit matters to this proof strategy. A stronger recurrence statement follows from the same estimates, given below. Neither the argument nor these checks establishes the Wilson rate or a Yang–Mills mass gap.

## Findings and discriminating observations

**FF-1 · Minor · fixed-frequency 551–557.** For equal invariant masses \(s^2\), the second summand in the minimum is exactly
\[
 \frac{R s}{B}\,\frac{1}{\sqrt{1+(B/2s)^2}+B/(2s)} .
\]
Consequently \(B/s\to0\) gives the leading coefficient \(R\). Replacing it by \(\tau\) uses \(B\to0\) at fixed positive \(\tau\), as in the intended low-energy regime. With \(B=\tau=1,\ s\to\infty\), the ratio to \(\tau s/B\) tends to \(\sqrt2\). Stating both limits explicitly, or retaining \(R\), resolves this point. The theorem already takes \(B\to0\).

**FF-2 · Scope · fixed-frequency 169–315, 576–591, 704–726, 750–759.** The packet supports a proof relative to the displayed inequalities and imported physical and periodic hypotheses. Its companion papers themselves take further inputs, including the local measurement estimate in sector-cap 84–102, the strong commutation result used at ordered-fields 550–568, the holomorphic gluing theorem at bounded-transfers 389–395, and the normalized periodic slab, event and approximation results invoked at spacelike-transfer 1062–1106 and 1193–1300. The event and polynomial constructions, upstream reconstruction code, local Lean proofs, source archive and rendered PDF are outside this packet. The match log records the correct source digest. Independent verification of those further claims would require those inputs, the corresponding build or proof checks and a fresh comparison of outputs. For the mathematical implications here, keeping the assumptions and attribution explicit suffices. The decisive remaining observation for the gap criterion is a proved large-period upper bound on the filtered Wilson weight with a rate meeting one of the two alternatives, on the specified family.

## Reconstruction of the proof

### Support, charges and angular input

1. On a spacelike pair, shrinking a zero rectangle before varying the Lorentz frame keeps the pulled-back cuts fixed. The analytic coefficient identity then holds in all frames. Rotations and boosts leave exactly the metric direction in the ten-dimensional symmetric tensor space. Conservation intertwines the bounded generators and a continuous function separates the two disjoint compact cuts. Hence the residual block is zero. This verifies the use of the same component after every boost, including collinear target directions. See spacelike-transfer 267–298 and 938–952.

2. In the first term of the charge commutator the exterior point is on the left. Hermiticity and the two signs in the hole allow it to be used as the **input** in the later orbit argument. Given a compact transfer test, only bounded intermediate energies can contribute. Cover the resulting product by zero rectangles near the tested difference, refine into a finite partition and approximate translations in the bounded blocks. If no neighborhood worked, compactness would give a forbidden supported pair. The second term has vacuum support in the cone. This proves local distributional vanishing. No uniform tube width across \(B\) is needed.

3. In bounded-transfers 291–590 the angular projection averages to \(2I/3\), giving the jump \(4Q_j/(3B)\). The two square-root branches agree by reversal of the sphere and holomorphy at zero radius follows from evenness. A support radius \(C_0/s\) becomes bounded after rescaling. The rough disk bound costs \(s^{-5}b^{-8}M\) with \(b=B/s\). On \(4<u<5\) the first time spectrum is at most 2 in scaled units and the high second part is at least 10. Cutting the resolvent away from the intervening interval gives three square-integrable derivatives, so its inverse transform is integrable in four variables. For the low vacuum term the transverse projection kills the scalar and null weights. The energy denominator is at least \((\sigma+B^2)/(16s)\). The squared factors for the remaining term carry powers \(s^{-6}s^2s^2s^2=1\), including the shell volume. This leaves the stated \(\mathcal Y^2\). Interpolation on the slit disk takes a fixed, possibly large \(L(\epsilon)\). The jump estimate thus uses \(B b^{1-\epsilon}\) and the full norm of \(A^*\psi\).

4. The power comparison is exactly sector-cap 134–149 applied separately to the current and to the maximum over curls. The floor comes from curl-weight 309–440 and 655–662. Its proof uses rotation action on a total family to exclude all low states if the curl vanishes. The charge, common domain and local polar projections for that application are addressed in ordered-fields 380–435 and 518–669. A comparison for the curl alone would leave the current estimate unjustified.

### Two scales, including singular measures

The two densities agree with ordered-fields 1310–1340 and 1473–1491. In units of \(12\pi^2w_J/E^5\), per unit of \(F^2\), the coefficients are \(1\) on the null shell, \((1-x)^{3/2}/3\) for spin zero and \((1-x)^{3/2}(1/3+x/2)\) for spin two, with \(x=\sigma/E^2\). The curl coefficient in units of \(4\pi^2w_D/E^7\) is \(x(1-x)^{5/2}/2\) for spin two. These give the direct upper bounds. On \(s\le E\le2s,\ \sigma\le d^2\le s^2/4\), every current coefficient is at least \(3/16\). The lower bound includes an atom at \(d^2\). The Fourier ball contains the cut since the Euclidean momentum length is at most \(2\sqrt2s\). With the stated smear and the largest spatial component one gets the explicit bound
\[
 |\langle\psi,P_j A\Omega\rangle|\ \ge\ \frac{s^4 F(d)}{32\pi}.
\]
Only the squared multiplier lower bound \(1/4\) is used, so angular dependence of the smear causes no loss.

In fixed-frequency 343–375, choosing \(N\) after \(\delta\) makes the tail at \(a=r^{1+\delta/5}\) smaller than the floor, since \((N-p)\delta/5>5+\delta\). Thus \(F\) is positive and the logarithmic liminf is in \([0,1]\). Because \(\log r<0\), that liminf gives a global **upper** power \(h-\epsilon\) and selected **lower** powers \(h+\epsilon\). The dyadic estimate for \(\mathcal Y^2\) uses \(\sigma/(\sigma+B^2)^2\) against the inverse-square measure. The geometric series still converges at \(h=1\) after the stated loss. For \(\mathrm d\rho_2=\sigma^2\mathrm d\sigma/2\) near zero the integral grows logarithmically in \(s/B\), so dropping that loss without compensation would fail.

The selection at 378–397 rounds \(r\) to the larger value \(B_j^{1+\eta}\). Monotonicity is therefore in the correct direction even across jumps. The log-ratio hypothesis makes the exponent loss arbitrarily small. The same argument gives the earlier indices in the stated dyadic blocks.

At 444–466, on each band the unsmeared operator is compressed below \((l+3)s\). After removing the scalar output phase both time generators in rescaled coordinates are bounded by two. The number of integrations by parts can be fixed after \(N\). This gives arbitrary polynomial decay in \(l\) uniformly in \(\psi\), including the cut of the second term above \(10s\). There is no inverse factor of \(\|\Pi P_j A\Omega\|\) in the operator estimates. The first cost divided by the second is bounded by a constant times \((B/s)^{1-h+\epsilon}\). With \(d=B^\zeta\), the power of \(B\) after division by the charge lower bound would be
\[
 1-2\eta+(1+\eta-\zeta)h-(2+\zeta)\epsilon .
\]
Taking \(\zeta=1+\eta\) gives exactly \(1-2\eta-(3+\eta)\epsilon>0\). At \(\eta=1/2\) the argument has no positive margin even at zero loss.

### Target orbit and uniformity

The constraint \(p\cdot k=a\) yields the quadratic in fixed-frequency 513–515. Its positive root is attained when transverse momentum vanishes. The timelike sum has square \(2u+2v+B^2\), so in its rest frame an ordinary rotation suffices even with massless endpoints. Since \(u\le B^2s^2\), \(a\ge B^2(1-s^2)/2\) regardless of the original energy order. The other endpoint gives \(a\le C_Ls^2\). The rationalized root is then bounded uniformly by \(C(s^2+u/B^2)\) on the specified frequency interval. The supported pair is selected before any target frequency or direction is chosen. This justifies the supremum inside the liminf.

The two terms in the bound can each cost order \(s^2\) within the allowed geometry. For \(u=0,\ v=s^2\) take \(p^0=s\) and the transfer spatially perpendicular to \(\mathbf p\), with \(k^0=(s^2+B^2)/(2s)\). For \(u=B^2s^2,\ v=0\) take \(p^0=s,\ k^0=0\) and choose the angle to give \(p\cdot k=(B^2-u)/2\), possible for small \(B/s\). These examples concern geometry only.

### Thermal quantifiers

At spacelike-transfer 1142–1191, the two time anchors control both tails, the second spatial differences control the principal-zone second moments, and identification at fixed period uses shifts on the whole spatial torus. The limiting pair is a vacuum average supported in the forward cone. Thus the compact multiplier can touch the cone wherever its value is zero. At any supported difference with \(f>0\), a smaller bump \(0\le g\le f\) has positive value there and compact support strictly inside a band. Hence \(\alpha(g)\ge\alpha(f)\) also with zero weights allowed.

The local block exclusion is exactly the step at spacelike-transfer 1231–1387. With \(v_0=P/2-w\) and \(\theta=u/v_0\), the interpolated reciprocal Schatten exponent is \((1-\theta)w/P+\theta/2=(w+u)/P\). The heat is on the lower, column side. For every \(\lambda<\alpha(g)\) with \(\lambda>0\), choose a favorable subsequence of periods after the inner limits and then sufficiently fine meshes for the estimates and fixed lists. The squared norm has limiting bound \(C e^{-2\lambda u}\) with \(u\) fixed first. Continuity of bounded cutoff expectations and full support turn any positive low-energy component in a tested character into a positive average. Only then is \(u\) made large. Total exterior words, dense heat range and bounded inverse heat on compact cuts yield the desired exclusion. No common subsequence over varying filters is required.

Consequently in a gapless tested character every individual test positive at the prescribed difference has \(\alpha(f_j)\le e(B_j,\tau_j,\mathbf n_j)\). For a single filter the rate must vanish. A uniform lower bound of the second kind contradicts the same subsequence. A common strictly positive gap over the whole character space additionally uses ordered-fields 127–142 and 671–788. The finite spatial mode prescription in fixed-frequency 704–726 has mesh removal first. For a compact filter no additional spatial limit is needed. In particular the weight \(e^{-2/B_j^2}\) at a fixed point contributes zero exponential rate as \(P\to\infty\), but along \(P=2/B_j^2\) it contributes a spurious unit rate.

## Optional strengthening using local exponents

The given proof also yields **positive lower asymptotic density** of good dyadic indices for each prescribed \(\gamma\). This avoids depending on how often the global liminf is approached. The following argument establishes a stronger real-interval statement.

Fix \(\eta,\epsilon\) as in the proof, put \(\delta=\epsilon/4\), \(D=4(1+\eta)/\eta\), and choose an integer \(n>(1+\delta)/\delta\). Write \(x=-\log_2 B\) and
\[
 h(t)=-\log_2(F(2^{-t})/M)/t,\qquad M=\max(1,F(1)).
\]
For all sufficiently large \(T\) this lies in \([0,1+\delta]\) for \(t\ge T\), by the floor with a smaller loss. On each \(I_i=[D^iT,D^{i+1}T]\), \(0\le i\le n\), let \(h_i\) be its minimum. Closed upper mass cuts make the numerator lower semicontinuous, including at atoms. Some \(1\le i\le n\) satisfies \(h_i\le h_{i-1}+\delta\), or the minima would rise by more than the entire range. Choose \(t_*\) attaining \(h_i\) and put \(H_*=\min(1,h_i,h_{i-1})\). Then \(h(t)\ge H_*\) throughout those two intervals and \(h(t_*)\le H_*+\delta\).

For every \(x\) in
\[
 [(1-\delta)t_* /(1+\eta),\,t_* /(1+\eta)]
\]
the range \([\eta x/2,(1+\eta)x]\) lies in \(I_{i-1}\cup I_i\). Thus \(F(r)\le M r^{H_*}\) for \(d\le r\le s^{1/2}\) and \(F(d)\ge M d^{H_*+\epsilon}\), using monotonicity and \((1-\delta)(H_*+\epsilon)\ge H_*+\delta\). This local upper bound suffices. For \(sy>s^{1/2}\) the cap tail is at most \(C s^{(N-p)/2}\) by polynomial growth, so take \(N\ge p+10\). The \(\mathcal Y\) estimate uses only \(B\le r\le20s\le s^{1/2}\) for large \(T\). Weakening \(H_*\) to \(H_*-\epsilon\) gives a uniform geometric ratio at most \(2^{-2\epsilon}\). All remaining constants in the charge and orbit calculation can therefore be held fixed for \(0\le H_*\le1\).

It follows that every sufficiently late interval \([T,CT]\), with \(C=D^{n+1}\), contains a whole interval of the displayed form of length at least \(\delta T\) on which \(\sup_{\tau,\mathbf n}e(B,\tau,\mathbf n)\le C' B^{2\eta}\). Taking \(T=J/C\) yields at least \(\delta J/C-1\) good integers up to \(J\). In particular a rate estimate of the second kind on a set of dyadic indices of density one would suffice. These constants are large and supply no useful bound on experimental periods.

## Obstruction to an all-length argument from scalar bounds alone

Let \(B_i=2^{-u_i}\) for increasing positive integers with \(u_{i+1}/u_i\to\infty\). Take \(\rho_0=\beta=0\) and, near zero,
\[
 2\sigma^{-2}\mathrm d\rho_2=\mathrm d\sigma+
       \sum_{i\ge1} B_{i-1}^2\,\delta_{B_i^2}.
\]
The continuous part already gives \(V_D(r)\gtrsim r^5\). Here \(F(r)^2=r^2+\sum_{B_i\le r} B_{i-1}^2\). At \(B=B_i\), for \(2B<s\le C B^{\gamma/2}\), \(d=Bs\), the atom at \(B^2\) gives
\[
 F(s)\ge B_{i-1},\quad F(d)^2\le3B_i^2,\quad
 \mathcal Y(B,s)^2\ge B_{i-1}^2/(8B_i^2).
\]
Even the zero-loss scalar cost \((B/s)^2 F(s)\mathcal Y(B,s)/F(d)\) is at least \(B_{i-1}^2/(\sqrt{24}\,s^2)\), which diverges uniformly in this range. The cap envelope can only increase the corresponding cost. This positive measure shows where an all-length proof based solely on these upper estimates can fail. It makes no claim about realizability by a local theory. Additional matrix-element control could change the conclusion.

## Reproduction

Run **python3 -I -B fixed_frequency_audit.py** from the project root. The standalone script passed all nine checks, including 1,025 kernel ratios, 2,178 power triples, 288 exact rational Lorentz orbits, atomic endpoint partitions, the moving-filter failure, local scale selection and the lacunary example. An initial test fixture placed \(s\) exactly at the preceding atom despite asserting strict separation. I separated the fixture scales and reran the complete suite. The calculations check finite identities and limiting examples. The analytic continuation, field attachments and physical rate remain outside their scope.
