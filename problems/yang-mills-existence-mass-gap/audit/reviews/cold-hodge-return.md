# Pinned orbit, Gaussian comparison and determinants

Verified root Stack+ 7d2ab137309590544ccc8ab31a614e38faa3f75414bd5ea123afb0cff1724623 against work/channel14/cold-bridge.md SHA-256 b4c2018223f762920dec757ac32c872a82b783838a4743c8e805ad194dca880e. Sections 1–3 pass with the final choice \(\ell=\lceil\beta^{3/16}\rceil\) used throughout. The result is conditional only on the stated background action bound and the earlier uniform pressure estimate. It is a comparison of the actual normalized projected kernel. The construction of the required good endpoints is a separate question.

## Pinning and the orbit integral

A pin at one vertex of each box gives
\[
      \|\theta\|_2^2\le C R\ell^4\|d\theta\|_2^2
\]
by writing every entry as a sum of transported differences along a path of length \(O(\ell)\) to its pin, and summing the resulting crude path bound over at most \(CR\ell^3\) vertices in that box. The full short coordinate belongs to the box and \(R\le C\beta^{1/8}\le C\ell\). Thus the path proof works even at \(R=1,2\), and all pinned variables vanish at the two end slices. With the adjusted \(\ell\),
\[
 \eta\sqrt{R\ell^4}\le C\beta^{-1/16}\sqrt{\log\beta},\quad
 \frac{p\log\beta}{V/R^4}\le C\beta^{-3/16}\log\beta,\quad
 \frac{N\log\beta}{V/R^4}\le C\beta^{-1/8}\log\beta .
\]
Keeping \(\ell\) fixed at fixed R would invalidate the second estimate. The adjustment in the packet repairs this.

Consider an orbit map on the full product of the k unpinned vertex groups, left-trivializing its tangent by multiplying the current gauge by \(\exp(t\theta)\) on the left. In the chart for a free edge \(e=(v,w)\) its tangent is
\[
 d_e\theta-\tfrac12[X_e,\theta_v+D_e\theta_w]
                  +O(|X_e|^2(|\theta_v|+|\theta_w|)).
\]
The remainder is uniform by compact local Taylor expansion and each endpoint has bounded incidence. Thus for \(Z=L^{-1/2}d^* E L^{-1/2}\) one has \(\|Z\|\le C\eta\sqrt{R\ell^4}<1/2\) and \(\|Z\|_{\rm HS}^2\le C\eta^2\operatorname{Tr} L^{-1}\), since \(L^{-1/2}d^*\) has norm one. The determinant is positive by homotopy to zero perturbation. Symmetry of Z is unnecessary for
\[
   |\log\det(I+Z)-\operatorname{Tr}Z|\le C\|Z\|_{\rm HS}^2,
\]
which follows by the logarithm series and Hilbert–Schmidt Cauchy. The linear trace in X vanishes after symmetric integration. In a curved background it can be nonzero pointwise. The remainder in its expectation costs at most \(C\eta^2\sqrt{V\operatorname{Tr} L^{-1}}\).

For global injection take two representatives in the small chart related by a permitted gauge h. Every edge then gives
\(h_v=\exp Y_e\, B_e h_w B_e^{-1}\exp(-X_e)\).
The distance of h to identity along pinned paths is therefore at most \(C\ell\eta\). The normal logarithm is single-valued at all vertices and uniformly Lipschitz, including after conjugation by the background. Thus \(|d_e\theta|\le C\eta\) for \(\theta=\log h\). For \(0\le t\le1\), the edge
\(\exp(t\theta_v)\exp X_e\exp(-tD_e\theta_w)\)
stays within \(C\eta\) of identity, by the Lipschitz exponential on skew matrices. This may leave the original radius \(\eta\), but all derivative bounds apply in the larger fixed-multiple chart. Integrating the derivative and pairing with \(\theta\) gives a lower bound \((1-C\eta\sqrt{R\ell^4})\|d\theta\|^2\) for \(\langle d^*(Y-X),\theta\rangle\). Thus identical divergences imply the same gauge. This proof covers all components of the small-chart preimage, also the possibility of a stabilizer.

The change of variables is now valid from that open preimage into the Lie algebra of dimension bk. In left orthonormal tangent coordinates Haar contributes \(c_H^k\), hence the orbit integral of the proposed function is the integral of a normalized Gaussian over its image, at most one. The original projected path weight and the product Haar integral are invariant under these pinned gauges, with the two endpoint arrays fixed. Fubini therefore gives the lower comparison in the claimed direction. Replacing the pinned divergence norm by the larger full divergence squared only decreases the inserted weight.

## Determinants

The pinned block is a principal compression of \(L_{n-1}\). Factoring by the pinned Schur complement of dimension bp and norm bounded by 16 proves the lower determinant comparison. The embedded compressed inverse is bounded above by the full inverse by restricting the variational formula to the compressed coordinates. For the latter the killed lazy-walk expansion applies, including repeated short links. The free return bound up to \(n^2\) follows from Fourier sums with the time line extended to the cover and the two long periods \(H\gtrsim n\). For \(j>n^2\), the spectral lower bound from the time Dirichlet difference gives a factor \(\exp(-c(j-n^2)/n^2)\) times the return bound at \(n^2\). Summing yields the uniform site inverse diagonal. The additional factor \(1/j\) in the log determinant makes the entire tail from \(R^2\) onward at most \(CV/R^4\).

For short winding words a direct argument avoids a local central-limit citation. On the full four-dimensional cover the lazy transition probabilities satisfy \(\sup_z p_j(z)\le C j^{-2}\) by Fourier integration. Split a j-step path reaching z at its midpoint. One half must displace by at least \(|z|/2\); use the supremum estimate on the other half and the bounded-increment tail estimate on the designated half. Therefore \(p_j(z)\le C j^{-2}\exp(-c|z|^2/j)\) with a changed constant at \(j=1\). Sum over nonzero \((H l_1,H l_2,R l_3,0)\) for \(j<R^2\), giving \(C j^{-2}\exp(-c'R^2/j)\). Summing with \(1/j\) costs \(O(R^{-4})\).

For short contractible words, sort by axis stably, preserving the ordering of the time steps and subsequently cancelling adjacent reversals. Every intermediate time is among the original prefix times. Thus all required mixed faces are in the Dirichlet slab. For any given word and swap the face is a fixed translate of the admitted starting point. Cauchy over the at most \(j^2\) swaps and summation over all starts cost \(C j^4\sum_p |I-B_p|^2\). The remaining weighted sum is at most \(C R^4\sum_p |I-B_p|^2\le C V/\beta\). The argument controls the determinant from above, which is the necessary direction for the time and spatial Gaussian integrals. At the scalar level each mode determinant is
\(\sinh((a+1)\omega)/\sinh\omega=\sum_{l=0}^a\exp((a-2l)\omega)\).
It lies between \(\exp(a\omega)\) and \((a+1)\exp(a\omega)\), including \(\omega=0\). This directly yields the \(O(N\log\beta)\) error.

## Action and constants

Under the joint trial law restricted by the link balls, each direction retains its own inversion symmetry and different directions remain independent. A coordinatewise rectangular subevent can be used for the lower probability bound by Šidák, retaining the link-ball event for Jensen itself. Means vanish irrespective of the within-direction covariance. For the true face product, Taylor expansion of the squared chord at fixed D has zeroth-order term \(|D-I|^2\), odd orders of zero expectation, and quadratic term equal to the linear square at \(D=I\) up to \(O(|D-I|\eta^2)\). This mixed term is bounded by \(C(|D-I|^2+\eta^4)\), with the same bound for higher remainders by uniform smoothness. This works with coincident edges.

For each direction i the squared linear curl contributes all three other-direction difference energies after expectation. The i-th divergence part adds the i-direction derivative, with a missing pair of time boundary terms only when i is temporal. More explicitly, the expected linear square plus full interior divergence square equals the expected four-direction trial forms minus
\[
 \mathbb E\sum_x\big(|X_0(x,0)|^2+|X_0(x,n-1)|^2\big).
\]
Here 0 denotes the time direction. The positive missing terms are safely discarded in the lower ratio estimate. This identity is in expectation, since the unaveraged cross terms need not cancel in a curved background.

The scalar count \(4V-3N-3V-k=-2N+p\) has the correct sign for the remaining power of \(c_H(2\pi/\beta)^{b/2}\). Combining determinants leaves
\[
 \log\det L-\tfrac12(3\log\det L_{n-1}+\log\det L_n)
 \ \ge\ -n E_f-CV/R^4 .
\]
The costs \(\beta\eta^4,\eta^2,\beta^{-1},\beta^{-10}\) are each \(O(R^{-4})\) by \(\beta\ge C R^8\). For \(r=\beta^{-1/4}\), \(r^2+r^{3/2}/R\le C/R^4\); this makes the pressure subtraction uniform at the claimed scale.

## Discriminating controls

work/trace-resume/cold_hodge_check.py SHA-256 4027f4373fd4a306fb644206465233e1d0180408065b964696f71d5de91af265. The script uses signed adjoint rotations on two-site spatial periods, with \(R=1,2,3\), and lengths 2, 3 and 4. Exact averaging over the 16 independent direction signs in each of nine systems gives the boundary-corrected trial identity. Of 144 individual sign patterns, 142 reject the pointwise version. Exact rational elimination verifies three pinned Schur determinant comparisons. In all three systems the trace of the first gauge correction is nonzero and reverses under simultaneous X inversion. This distinguishes expectation-level cancellation from the invalid pointwise trace claim.
