# Restricted semigroups and chessboard audit

Packet 26609a910b13f4384feab8d41e11bea73e24b18c8ce113c61f7fb8dcb159a517, work/wilson-resume/neutral-volume.md SHA-256 3674af90fc1f43a2ffb6512e6478fd948fee3f05c5c3516af40b30fba83a324c. Steps 2 and 3 pass on the stated fixed-circle hypotheses, conditional on (1).

## Weighted estimate

On a bounded adjoint domain take \(u_t=T_t f,\ w_t=\alpha t\sqrt J F,\ h_t=e^{w_t}u_t\). In the weak form the real part of the cross term with one gradient on \(w_t\) cancels. One obtains
\[
 \tfrac12 \partial_t\|h_t\|^2=
 \alpha\sqrt J \langle F h_t,h_t\rangle
 -\langle(H_J-E_J)h_t,h_t\rangle
 +\tfrac12\alpha^2 t^2 J\int |\nabla F|^2 |h_t|^2.
\]
The identity follows first at positive times and then by continuity at zero. \(F\) is smooth and independent of the optional scalar variables. For fixed R each link occurs in a bounded number of terms with bounded first derivative. Therefore \(|\nabla F|^2\le C M\). On a matching the \(M/2\) disjoint bonds give \(F\ge M\delta^2/2\). With \(e+C\alpha^2 a^2<\alpha b\), the desired norm decays at rate \(a(\alpha b-e-C\alpha^2a^2) M J^{1/4}\).

For a temporal mark the telescoping trace difference is bounded by a sum of R link displacements. Each coordinate of a matrix group Brownian motion is a martingale with bounded quadratic variation density plus bounded drift. The chord tail at \(\delta/R\) is at most \(C_R e^{-c_R/\Delta}\) uniformly in initial links. For the free law the M entire columns are independent. Killing at the optional adjoint boundary only decreases the total mass. The positive normalization factor costs \(\exp(CaM J^{1/4})\), which is absorbed by the independent displacement cost for small fixed a. Reversing the endpoints gives the identical column bound. This proves the Schur estimate.

## Spatial and temporal reflections

For reflection through spatial bonds orient all crossing links from the same chosen half to the reflected one at both seams. Reversing the orientation of every time sample of one link preserves the closed history density by centrality and inversion symmetry. The product of the histories is positive definite on the product group of all crossing links and time indices, because \(\chi_\rho(g^{-1}h)\) is a coefficient of \(\bar\rho(g)\otimes\rho(h)\) with the same vector at both ends. The crossing plaquette contributes a real matrix coefficient for \(V\mapsto g_a V g_b^{-1}\). Tensor products preserve that form, including repeated labels. For \(R=1\) it becomes conjugation at the same label, and at \(R=2\) the two short links are distinct variables although the two crossing labels recur. The cross term of the adjoint gradient is another such coefficient. Integrating the tensor expansion against the history weight gives a positive operator by ordinary compact Fourier positivity, or by testing the positive convolution kernel on each finite-dimensional matrix coefficient. The two separate half weights can be absorbed into the two test functions. At fixed adjoint radius potential terms are bounded, so the Trotter integral converges by dominated convergence on killed bridges. Cylinder marks of the stipulated type only use the kept time samples. Temporal reflection through two time bonds instead uses the genuine positive operator \(T_\Delta\); its positive square root gives the required pairing.

The site and single-matching partitions have even cell counts because both lengths are multiples of four. Revoking an arrow on a paired cell leaves the mark unchanged. In the pattern proof each mirrored pair of configurations has total marked count twice that of the original, and total disagreement count smaller by twice the number of disagreeing seam pairs. This gives the maximizing contradiction for rectangular periods without dyadic-factor restrictions.

For the temporal all-mark trace K need not be a positive operator. It is a symmetric nonnegative kernel dominated by the Hilbert–Schmidt heat kernel, and
\[
 |\operatorname{Tr}(KT_\Delta)^r|
 \le \|KT_\Delta\|^{r-2}\|KT_\Delta\|_{\rm HS}^2,\qquad r\ge2.
\]
Take the large-time limit at fixed spatial periods, J, and optional radius so that the outer factors disappear from the root bound. Only then increase the Dirichlet radius. The one-time conclusion can be passed using the ground-state densities. The argument concerns short-circle center characters in this fixed-spacing Hamiltonian.

## Exact controls

work/trace-resume/neutral_volume_heat_check.py, SHA-256 ca5cec732341b6cb4dcc5f8df965ae74268e8a53ba6d29c04ed9b9c21b472e5e. The script sums a two-time history in the quaternion subgroup of \(SU(2)\) using the positive-definite surrogate \(3+2\Re(g^{-1}h)\) in quaternion scalar notation. It tests the 16-dimensional crossing representation on products of two coordinates by rational elimination. Both ordinary and self-loop conjugation pass. Omitting the inverse fails in the self-loop test. All 432 pattern reflection counts pass, including non-dyadic periods. These are local controls of the crossing algebra and counting, independent of the analytic heat estimates.
