# Common momentum, bounded-time spectral tests and removing exponential tails

I verified Stack+ 4b5ae7d02361a585855580018dff44a122017cd8b6e2478867c579eaae202052 at the project root. The reviewed work/channel14/periodic-rank.md had SHA-256 077779b70d3427e263f96fbdd1ddc76d31095603c98b3d58f9368b11c10e22b1. The fixed-j argument passes. A spectral truncation on the exterior arc weakens the required cooling to convergence of the Gibbs energy to zero in probability, with no moment assumption. This also allows arbitrarily long fixed marks from one forward-shift ratio.

## Truncation using the full trace

Use the notation of the plan. Write \(N=L/h\), \(Z=\operatorname{Tr}P^N\), \(\rho=P^N/Z\), and let \(I\) be an inner interval of \(\ell\) steps containing both marks and their separating time. Hold \(\ell h\) bounded and take \(N\ge2\ell\). Assume only that for some \(\delta_L\downarrow0\) the spectral projection \(\Pi_>\) on \(E>\delta_L\) has \(p=\operatorname{Tr}(\rho\Pi_>)=o(1)\). Include the kernel there if desired. This is equivalent to \(Z(L+T)/Z(L)\to1\) for one fixed \(T>0\), since \(1-\mathbb E_\rho e^{-TE}\) bounds \((1-e^{-Tu})\Pr_\rho(E>u)\) for every fixed \(u>0\), and the converse follows by bounded convergence in probability. Use a diagonal choice of \(\delta_L\) for the implication to a shrinking threshold.

For ANY bounded mark of modulus at most one on the entire interval \(I\), write B for its insertion with \(|B|\le P^\ell\) pointwise. Hilbert--Schmidt Cauchy gives
\[
 \left|\operatorname{Tr}(P^{N-\ell}\Pi_>B)\right|
 \le \sqrt{\operatorname{Tr}(P^N\Pi_>)}
       \sqrt{\operatorname{Tr}(P^{N-2\ell}BB^*)}
 \le Z\sqrt p .
\]
For the first inequality factor the trace with \(P^{N/2}\Pi_>\) and \(P^{N/2-\ell}B\). The last inequality uses pointwise kernel domination after multiplying out the second trace with the nonnegative integral kernel of the integer power \(P^{N-2\ell}\). At exponent zero use the Hilbert--Schmidt norm directly. No comparison of forms between \(BB^*\) and \(P^{2\ell}\) is needed. Taking the supremum over marks bounds the total variation norm of the signed high-energy part of the path measure, also for joint marks that use all spatial translates at once.

Put \(R=I-\Pi_>\) and \(d_s(x)=\sqrt{(P^sR)(x,x)/Z}\). The low exterior kernel \(P^{N-\ell}R/Z\) is positive as a form, although its entries may have either sign. Its spectral expansion gives the pointwise upper bound \(d_{N-\ell}(x)d_{N-\ell}(y)\). The ordinary inner path weights are nonnegative. Thus replacing the signed low exterior measure by this product costs exactly the difference of their masses, at most
\[
       \|d_{N-\ell}\|^2-(1-p)
            \le (1-p)(e^{\delta_L\ell h}-1).
\]
In fact \(d_N\le d_{N-\ell}\le e^{\delta_L\ell h/2}d_N\) pointwise. Replacing the product by \(d_N\otimes d_N\) costs at most the same bound, and normalizing both endpoints by \(\sqrt{1-p}\) costs at most \(p\). Hence the full path law and the product law from the single invariant unit vector \(\zeta=d_N/\sqrt{1-p}\) differ in total variation norm by at most
\[
      \sqrt p+p+2(1-p)(e^{\delta_L\ell h}-1)=o(1).
\]
This vector is the same for all fixed durations and marks on that regulator. The argument does not require its convergence to the ground vector. The low projection is finite rank at every regulator; its nonzero eigenvectors are continuous for the Wilson transfer. No diagonal values of general measurable kernels have to be chosen.

## Fourier normalization and common grid

Both measures are invariant under simultaneous spatial translation. With normalized character averages \(F_p=N^{-3}\sum_x e^{-ipx}F\circ\tau_x\), the normalized Fourier coefficient of a paired mark equals the integral of \(\overline{F_p^{\rm left}}F_p^{\rm right}\) by making the two translations independent summation indices and using invariance. Parseval on each individual path and Cauchy give \(\sum_p |F_p^{\rm left}F_p^{\rm right}|\le1\). Hence the sum of the absolute coefficient errors is bounded by the path total variation norm. This applies to each fixed mark and each fixed time lag. For the surrogate the coefficients are the genuine positive transfer moments determined by \(B\zeta\) at momentum \(p\), since \(\zeta\) is invariant.

At mesh spacing \(2\pi/L\), a fixed interior subbox has \((|Q|/(2\pi)^3+o(1))L^3\) grid points. For each of finitely many sign tests its periodic coefficient is at least \(c_i/L^3\) throughout that subbox. The \(\ell^1\) control after the fixed linear combination bounds the number of nonpositive surrogate coefficients by \(o(L^3)/c_i\). The union over the finitely many witnesses still misses a positive fraction of the subbox. An \(o(1)\) bound per normalized Fourier coefficient alone would not give this fact. At a common good momentum each positive sign test supplies an actual eigenvalue in the intended interval. The shift from \(nh\) to \(\tau\) is harmless by a fixed margin.

On the periodic cube the normalized coefficients need not be moments of positive measures on \([0,1]\). On the limit side, every polynomial nonnegative there gives a nonnegative distribution by the matched positive measure. Continuity off the coordinate planes then gives pointwise nonnegativity. For each fixed momentum the linear functional on polynomials is bounded by its value at one in supremum norm because the two constant shifts of a real polynomial by its norm dominate its absolute value in the order sense. The representation by a positive measure and its weak continuity now follow by uniform approximation. These steps use only the limiting measure and fixed-j profile convergence in the periodic comparison.

## Fixed-duration sign argument if preferred

Even without the truncation improvement, the proposed bounded-duration argument works provided every required mark fits with two copies and a positive interval of separations, and convergence is available on a countable dense subset of that interval with common spectral data. Fix one early time \(t_0>0\) in the allowed set and use it to weight the limiting spectral measure by \(e^{-t_0 E}\). Use later times dense in an interval strictly above \(t_0\). The functions \(e^{-(t-t_0)E}\) span a dense space in \(C_0([0,\infty))\): a finite signed annihilating measure has Laplace transform vanishing on a set with an interior accumulation point, hence everywhere in the right half plane. Uniqueness follows also by polynomial approximation in \(e^{-E}\) after taking positive integral exponents and then tending to zero to recover total mass. Include the constant via \(t_0\) to obtain all of \(C([0,\infty])\). The positive functional argument above applies to these finite sums and gives the same weakly continuous profiles.

On a common compact subbox, take a nonnegative witness supported strictly inside each energy interval, with integral bounded below there. Approximate the witness uniformly to \(\eta\) by a finite sum of later exponentials relative to \(t_0\), then subtract \(2\eta\) times the constant. The integral stays positive by the local bound on the \(t_0\) profile and sufficiently small fixed \(\eta\). Off the witness support the test is at most \(-\eta\). At the regulator factor out the ACTUAL rounded exponential \(e^{-\lfloor t_0/h\rfloor h E}\). The remaining positive time differences are bounded away from zero for this fixed finite list, and
\[
  \sup_{E\ge0}|e^{-\alpha E}-e^{-\beta E}|
    \le |\alpha-\beta|/(e\min(\alpha,\beta)).
\]
Thus rounding leaves a negative margin outside the target interval, with the zero transfer eigenvalue separately annihilated by the early time factor. This also explains why a pointwise negative sign tending to zero in the unweighted tail is insufficient without control on those exponents.

## Exact finite checks

Run python3 -B work/wilson-resume/periodic_rank_root_check.py, SHA-256 b02cc9dba0bf27f4c4070f2fbb7b0cda67082933671309bb0d99683616a15a14. The exact rational tests passed 1,296 translated mark comparisons, 1,533 sharp common-grid union counts, 964 sign probes, three global rounding margins, three unprotected-tail failures and 196 spectral truncations including a signed low kernel. The five increasing-degeneracy tests use a unique vacuum, \(2^{4l^2-l}\) lines at energy \(2l\log 2\) and period \(2l\). Gibbs energy tends to zero in probability and the forward shift tends to one, while the single unit backward shift diverges. These spectral data can be realized by a convex combination of the identity and the uniform projection. They are controls on the implications, not Wilson estimates.

The proof still needs concentration in probability or a different argument and a bound on the number of low zero-sector levels. It supplies neither a construction nor a positive physical energy threshold for Yang--Mills theory.
