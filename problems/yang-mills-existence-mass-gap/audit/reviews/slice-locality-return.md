# Independent review of slice locality

Stack+ packet 4640f768e19274b4f7614d98b159cec339e9d0757d0c551a7825c48914635d1c verified. I retrieved the artifact with SHA-256 798a336ab48473307b574beb04810638fd3512df41df8f5ca53f59ecfc55d6b9 and checked its stated claims against [Faizal and Shabir, arXiv:2606.19362v1, PDF pp. 349–353](https://arxiv.org/pdf/2606.19362v1#page=349). The accompanying formal-landscape.md matches packet digest 208e1fc12f78b02b46389692692b3f9cb75dc7c6996b599922d349f44e848449. A subsequent working copy I saw split a display after line 84. This review concerns the pinned version.

## Decision

Pass under the stated hypotheses. The deterministic locality counterexamples are valid on the exact graph and with the conventions of the cited appendix. They do not disprove an interacting spectral gap or address all possible variants of the construction.

## Exact endpoint

The adjacency expansion has the correct rate one in each direction. Identity links turn domination into equality, and arbitrary periods larger than twice a fixed displacement permit the infinite-lattice lower test with no limiting interchanges. Conversely each factor in the periodization bound is uniform at fixed positive rate. In the second exponential tilt the centered exponent is bounded by \(-z(m-vt)+C_\kappa t z^2\). Taking the clipped optimizer gives the asserted interpolation between quadratic and linear tails. For \(x=m/v\), the ratios \((m-vt)^2/t\) and \(|m-vt|\) dominate \(v^2(\sqrt x-\sqrt t)^2\) and \(v(\sqrt x-\sqrt t)^2\), respectively. The lower bound based on a window of order \(\sqrt t\) in the second Poisson variable gives the required \(t^{-1/2}\) factor. Rounding \(vj^2\) costs at most one uniformly and \(\sqrt t\ge j\), so every tilted interval mass test is necessary. Conversely the product estimate retains one Gaussian in \(\sqrt t\), which is summable over intervals of unit length in that coordinate. Atomic mass at zero causes no difficulty. The diagonal liminf can be zero or infinite, and the claimed identity covers both.

As a discriminating example take \(d=3,\kappa=\log 2\), so \(v=3/2\) and \(\lambda=3/2\). The measures with mass \(j^3\exp(-\lambda j^2)\) and \(j^4\exp(-\lambda j^2)\) at each positive \(j^2\) have the same exponential moment supremum, and both fail to have finite moment at the endpoint. Only the first has the endpoint kernel bound. This follows directly from the tilted interval masses, and the lower test is sensitive to the extra factor j.

## Scaling and analytic multipliers

The scaled moment rate is \(2d a^{-2}(\cosh(\gamma a)-1)\). It exceeds \(d\gamma^2\) at every positive spacing for positive \(\gamma\). This explains strict nonattainment on the whole fine-mesh family, even when the continuum endpoint is achieved. The necessary condition uses the availability of arbitrarily large boxes at each fixed mesh. The normalized bound has factor \(a^{-d}(1+t/a^2)^{-d/2}\), giving exactly \((a^2+t)^{-d/2}\). A positive lower bound on the physical periods controls the image sums for positive rates. At zero rate the finite-volume Fourier bound retains the constant mode with the correct inverse volume. The integrability assumption covers the remaining short-time singularity. Fourier inversion at \(an_a\to x\) gives precisely the continuum normalization printed in the manuscript. The limit statement only concerns flat infinite space.

I sent the author the following optional strengthening. At any positive rate \(\gamma\), the limiting Euclidean kernel has the endpoint bound exactly under the same square-interval test with tilt \(d\gamma^2\). Completing the square in the pointwise weighted heat kernel leaves
\[
  (4\pi t)^{-d/2}e^{d\gamma^2t}
      \exp\left(-\sum_i(|x_i|-2\gamma t)^2/(4t)\right).
\]
Set every \(x_i=2\gamma j^2\) for necessity. For sufficiency use just the first coordinate and bound its exponent above by \(-\gamma^2(\sqrt t-\sqrt{|x_1|/(2\gamma)})^2\). The negative moment handles times below one.

For a continuous multiplier the equal-coordinate complex line tests the exact strip width because cosine polynomials yield approximation at each smaller width on the full spectral interval. The endpoint square changes of variables are valid by evenness and periodicity. The paper correctly claims only equality of suprema for this general class.

## Check against the cited appendix

I checked (B.1)–(B.3) on PDF p. 349. The adjoint forward differences have no inverse mesh multiplier. The graph distance and counting-measure normalization are the ones used in the manuscript. Flat links are permitted and the block norms persist under any change of vertex gauge. Page 350 asserts (B.4) at all positive times and (B.6) for all positive finite measures supported above a fixed positive time. The neighbor expansion refutes (B.4), and a \(t^{-2}\) tail refutes (B.6). The extra asymptotic constant is \(4\pi^{-d/2}\Gamma(d/2+1)\), as follows by substituting \(1/(4u)\) in the limiting integral. The graph heat bound in the manuscript uses the Hermitian part in the right direction. For the full perturbation the linear term at zero prevents the cited quadratic norm bound.

Page 351 gives the rate of (B.8) for arbitrarily large distance of z from the nonnegative axis. At \(z=-\delta\) the first off-diagonal term really is \(+\delta^{-2}I\), which contradicts the stated rate. The replacement with \(\log(1+\delta/(4d))\) follows by a full norm estimate and the Neumann series. Page 352 states (B.10) for all smooth compact cutoffs and suggests norm convergence of positive mixtures to an exact plateau. The Fourier analytic obstruction works even for a nonzero bump supported strictly inside \((1,2)\), away from the ambiguity of extending a function through zero. The side-six test sees \(0,1,4\). Jensen with \(A=F(0)\) gives the two distinct sharp lower bounds in the paper, both attained by one atom. The caveat about the absence of an upper restriction on \(F(0)\) is appropriate for one-sided bounds alone. Page 353 explicitly reiterates the volume-uniform form, so a volume-dependent prefactor would not repair those statements.

## Numerical controls

I ran python3 -B work/gap-only/slice_locality_audit.py, SHA-256 b9d27901a438e8d675cf08f262b78a66e933a51c154253725a1bfd0842a0891f. Direct truncated Poisson sums passed 65 tilt comparisons. At j from 4 to 64, doubling each time, the contribution of the matching atom to the first weighted kernel stayed between 0.0160 and 0.0162. The second grew by a factor of about 16. For the normalized kernel at time 1 and physical displacement \((1,2,3)\), the relative error fell from 0.04162 at spacing 1/2 to 0.00004324 at spacing 1/64. The sharp plateau errors are approximately 0.27550804 and 0.21374036. These finite comparisons check sensitivity and normalization only.


## Follow-up on the continuum endpoint

I compared the revised source SHA-256 fb2d05d7608e9dc868da76033f11eb49a37b152c475af14c27b37150195540fa with the pinned source. Apart from the display break, the only mathematical change is the continuum endpoint assertion and its proof by completing the square. The argument above matches it, including the small-time integrability condition. This addition passes.
