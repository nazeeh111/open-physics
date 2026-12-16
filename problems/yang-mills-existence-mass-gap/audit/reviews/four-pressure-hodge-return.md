# Four-dimensional pressure, winding tilt and adaptive pins

I verified the work/infrared-resume Stack+ chain on the current inputs.

| Input | Packet | SHA-256 |
| --- | --- | --- |
| four-pressure.md | 73944247412b81ee2d7facef7aea8ee1af261332463bb47fed554718f70da82d | d29fb5f8dc0be62e2c00ad4de6ad424ac27992465d989c222bfcaf84cae47913 |
| four-tilt.md | 54e29a9c528fce300fd706fe46dd8ec8c6b42908c8b4c388d00b2a25da3e7dd1 | 1489d02c9678012c1a0f9f639fd8cfb820f78be6e3e3e4aa0682c5d3ed3b964f |
| four-leaves.md | c921234390ba18941918fa7fdb421a8f350e8aa2ef1d7445b103a996455554b7 | b0da499f8fbd51835f66b7eaddfdc7b8d14fb76438a3824819ca7eb5fca8d0d4 |

My assigned §§4–5 and the tilt extension pass, conditional on the orbit certificate and gauge insertion proved earlier in the packet. I checked the strengthened scale through the local Hessian trace, adaptive pinned leaves and centered cubic coupling. The adaptive pinning and centered coupling were the improvements I proposed for the first packet. The pressure specialist also found the local trace bound. I have rechecked the amended proof below, including the short-circle losses. The result concerns the compact Euclidean pressure and the tilted transfer norm.

## Convexity and adaptive pins

The mask is determined before slicing the enlarged chart. A box of scale \(u\) has three sides in \([u,2u]\), and its fourth side is the entire R-period when \(R<u\), or in \([u,2u]\) otherwise. At a refinement to \(u/2\), split an interval of length at least \(u\) even when its current length is precisely \(u\), and stop entirely at \(u=1\). The lower and upper half-integer lengths satisfy the invariant. If \(u/2\le R<u\), the unsplit compact interval already satisfies the new bounds. Thus even at the finest scale a failed box costs boundedly many marks. Fixed-width enlargements have bounded overlap at a fixed scale. Each refining box or final failure spends a fixed amount of the squared chord budget on its enlargement, giving at most \(C V\rho^2 \log(2h)\) such boxes. Counting leaves and choosing the subdivisions as subsets of the full finite tree gives the stated dimension and entropy costs.

The scalar evaluation bound on each leaf Q follows directly from the product cosine basis. At step \(1\le j\le u^2\) the absolute diagonal of the free lazy walk is bounded by
\[
 C(j^{-1/2}+u^{-1})^3(j^{-1/2}+\min(R,u)^{-1})
 \le C j^{-3/2}.
\]
On the mean-zero space the diagonal after \(u^2\) decays by the factor \(\exp[-c(j-u^2)/u^2]\), by nonnegative eigenvalues and gap \(c/u^2\). The sum is therefore bounded, also on width-one compact factors, proving the pointwise mean-zero estimate. Apply it at the pin and at the test vertex to the scalar magnitude of each directional variation. Diamagnetism gives
\[
 \sup_{v\in Q}|z_i(v)|^2
       \le C\sum_{vw\ \mathrm{internal\ to}\ Q}|z_i(v)-\operatorname{Ad}(B_{vw})z_i(w)|^2 .
\]
With the pin this has no mean term. Assign each error pair to the leaf of the variation. Terms involving a failed leaf variation vanish. The fixed halo of each accepted leaf contains all its relevant local logs and retained face stencils, so even very unequal neighboring leaf sizes give total error bounded by \(Ca\langle z,Xz\rangle\). No estimate on overlap across different finalized leaf sizes is required.

On the enlarged domain, \(|B_p-I+U_p'(0)x|-\tau\) has nonnegative part with summed bound on each halo, and the error in linearizing the face is a sum of squares of neighboring logs. This gives the same summed bound for the excess of the true chord over \(\tau\). In particular the paired second variations of the action are controlled by the last paragraph and \(C\tau\|z\|^2\). For the squared first derivatives, subtracting the reference derivative and using the chord and chart bounds gives a loss controlled by these same quantities. In the divergence, \(a(\exp x B)=x+O(|x|^3)\) along with the second derivative bound \(C|x|\) makes the paired second derivative a quadratic local error. Deleted rows vanish on the comparison variations by their stencil pins. The Hodge off-diagonal commutators cost \(C\tau\|z\|^2\) away from deleted stencils. Taking a small and the spectral cutoff factor A large proves (7). The codimension of the resulting J is \(O(V\delta)\). The slice-parameter ball in k dimensions has log volume at most \(k\log(C\sqrt{V/k})\), bounded above by \(CV\delta L\) for \(1\le k\le CV\delta\). Zero-dimensional factors have their point-mass interpretation. This also handles the near-chart Jacobian via the global squared log bound.

## Determinant and curvature

Take \(C_x=\operatorname{diag}(\operatorname{ad}_{x_i}/2)\). The left chart differential is \(I+C_x+O(|x|^2)\). Multiplying the curl row by this and its transpose gives the commutator \([D^*D,C_x]\) with the stated sign. To check the diagonal trace, the i-th diagonal of \(D^*D\) is \(\sum_{j\ne i}\Delta_j\). Each varied \(\Delta_j\) enters three times. The term \([\Delta,\operatorname{ad}_{x_i}]\) has zero trace against the function G of \(\Delta\), and
\[
 -[\Delta_i,\operatorname{ad}_{x_i}]
     =\dot\Delta_i[x_i-S_i x_i]
\]
by differentiation of the gauge action only on the i-direction. Thus the trace of E against \(R_Q\) is precisely the term with coefficient three plus half the trace for \(y_i=x_i-S_i x_i\). The Hodge correction has zero diagonal blocks. Extending dropped stencils by the reference formulas before compressing is legitimate because of the zero variations there. The estimates on F need only small absolute chart size, bounded incidence and the retained true chords, as supplied in the amendment.

For the inverse comparison, \(R_J=R_Q^{1/2}\Pi R_Q^{1/2}\) with \(\Pi\) the projection onto \(X^{1/2}\operatorname{ran}J\) inside Q. Hence the compressed quadratic trace for a symmetric bounded-stencil E is bounded by the full high quadratic trace. Expanding the latter and applying \(2|E_{ij}E_{kl}|\le |E_{ij}|^2+|E_{kl}|^2\) leaves the bounded-degree sum \(\sum_{k,l\ \mathrm{in\ stencil}}|(R_Q)_{jk}(R_Q)_{li}|\le CK\) at fixed \(i,j\) by Cauchy and the squared inverse diagonal estimate. This both controls the log determinant remainder by \(CKV\rho^2\) and the missing linear trace by \(C\sqrt{V\delta\, K V\rho^2}\). Both are \(O(V\delta)\). The chord sum in the remaining linear term is evaluated at exactly the same slice mean as \(W(\bar x)\). It is absorbed one face at a time, at cost \(CV/\beta\). Interlacing drops at most \(O(V\delta)\) high eigenvalues with bounded upper log, and the omitted low logs of M are nonpositive for large \(\beta\). These signs give the required lower bound on \(\log\det P\), and the insertion leaves the stated exponent \(-\operatorname{Tr}\log M\).

## Centered entropy comparison

Use the Gaussian transport inequality after applying \(P^{1/2}\) in the slice coordinates. For both centered variables the variance bound for each linear tilt uses \(C\sigma^2R_J\) and the Gaussian has covariance \(\sigma^2 JP^{-1}J^*\le C\sigma^2R_J\). Applying the variance bound to each component of the cubic gradient after the fixed linear map \(P^{-1/2}J^*\) gives the first trace inequality in §3 of the amendment. Cyclicity and positivity allow replacing \(JP^{-1}J^*\) by \(C R_J\), since \(F'' R_J F''\) is positive. The local trace bound then gives \(CV\sigma^4 K\) by the coordinate variances. The homogeneous identity
\[
  2(F(X)-F(Y))=\langle \nabla F(X)+\nabla F(Y),X-Y\rangle-F(X-Y)
\]
follows from the symmetric trilinear polarization. It enables separate centering of both gradients without estimating the random midpoint interpolation or assuming independence. Cauchy with the coupled Hessian distance costs \(C\sqrt{V\sigma^2 K H}\) after multiplying by \(\beta\). The remaining \(F(X-Y)\) is a sum of bounded-incidence terms. The marginal tails control each difference by a union of the two tails, with no union over V. Truncate coordinatewise at \(C_0\sigma\sqrt L\), bounding the part below by \(C\sigma\sqrt L\) times the quadratic distance. Since the Hessian dominates \(c\tau I\), the total scaled bound is \(C(\sigma\sqrt L/\tau)H+CV\beta^{-10}\). At the new h the coefficient is \(O(L^{-2})\). This proves the absorption, with the same fourth-order and hard-wall steps as in the original argument.

## Tilt, conditional sorting and scales

For the tilted measure, a strip with normal along any long axis contains entire compact products within each transverse slice. The tilt is therefore a positive gauge-invariant multiplication on that slice, identical at each step. Replacing the two half multipliers in both compared traces preserves the Gaussian comparison and normalized trace. The one-plaquette action moment consequently remains \(O(\sigma^2)\). The compact product square-root potential is Lipschitz by the \(\sum k^{-2}\) sum in the packet. Summing its squared variation over columns uses all short links once, at Cauchy cost R. The prefactor \(R^{-3}\) leaves \(V\rho^2/R^2\) as stated.

In (c), a child of duration u has \(u\le\lceil j/2\rceil\), so for \(j\ge2\) the independent complement has length at least \(j/3\). The selected event requires a specific displacement of the complement in the three lifted directions and a specified residue in the compact direction. Its probability is bounded by \(C j^{-3/2}(j^{-1/2}+R^{-1})\), by Fourier inversion with nonnegative lazy multiplier. The additional exclusion of zero compact winding can only reduce this probability. The unconstrained displacement fourth moment of the child is \(O(u^2)\). Taking the square root of the combined bound, adding over a depth and then over the depths proves (c), with no division by the probability of a selected winding event. Translation of each elementary operation across all starts has bounded multiplicity even if several operations in one word visit the same plaquette. The full square of the interchange count already pays for such repetitions.

For the function f of the packet the coefficient \(ja_j=(1-z')^j(1+jz')\), \(z'=1-z\), decreases from 1 and has vanishing derivative at zero. Its loss is at most \(j(j+1)z'^2/2\) by integration of its derivative. This gives exactly the \(V\tau^2(\log(2h)+h/R)\) loss before \(h^2\). For the unregularized coefficient the factorization of \(\lambda_3+2-2\cos t\) gives one factor \(1/(|k|R)\) per compact sign, followed by R choices of starting layer. These give the potential as normalized, including when \(R=1,2\).

Finally \(\sigma^2 h^5/r\le L^{-5}\) gives \(K\rho^2\le C\delta\), \(\rho\tau K\le C\delta\sqrt L\), and \(\beta\eta^4\le C\delta/L\) for the revised \(\eta\). Even \(L^2\) times the two tilt errors is within \(CV\delta L\), using the improved action bound at B. For \(R<h\) one has \(R^4\delta L=R^3 L/h^3\asymp (R^4 L^{20/3}/\beta)^{3/5}\). This gives the stated thermal test under the specified order of limits. It does not estimate the physical energy threshold on an asymptotically free path.

## Exact controls

The integer script work/trace-resume/four_pressure_check.py SHA-256 c2c106d48c6aad8f8f03c184bc2c836625f25bf4cf68bb50ebbe42ab0e502111 checked 16 nonflat finite adjoint examples, including self-loops and doubled periods. All 16 rejected the wrong dimension coefficient and reversed commutator sign. The integer script work/trace-resume/four_leaves_check.py SHA-256 86f790b57914d2eb5670cc4085b89058e5281385437f79b3fe796c687837961b checked 400 cubic identities with 383 rejected missing terms, 3,705 two-sign winding identities with 3,344 rejected missing signs, and 48,880 allowed compact side lengths. These are controls on the algebra and recursion independent of the analytic estimates.
