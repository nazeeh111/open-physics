# Four-dimensional tilted Wilson pressure and orbit averaging

I verified the following three current Stack+ packets in work/infrared-resume. The section references below follow the original numbering. The requested steps pass under the other inputs of these drafts.

* four-pressure.md packet 73944247412b81ee2d7facef7aea8ee1af261332463bb47fed554718f70da82d, SHA-256 d29fb5f8dc0be62e2c00ad4de6ad424ac27992465d989c222bfcaf84cae47913.
* four-tilt.md packet 54e29a9c528fce300fd706fe46dd8ec8c6b42908c8b4c388d00b2a25da3e7dd1, SHA-256 1489d02c9678012c1a0f9f639fd8cfb820f78be6e3e3e4aa0682c5d3ed3b964f.
* four-leaves.md packet c921234390ba18941918fa7fdb421a8f350e8aa2ef1d7445b103a996455554b7, SHA-256 b0da499f8fbd51835f66b7eaddfdc7b8d14fb76438a3824819ca7eb5fca8d0d4.

## The scalar determinant

Heat domination follows on each diagonal by representing \(e^{-t\Delta_B}\) by parallel transport of the continuous-time walk. Each diagonal block has norm at most the free return probability. Parallel edges of compact period two are still distinct walk choices. The same representation at period one retains the directions around a self-loop. With exponentially damped times beyond \(h^2\), the diagonal bounds for \((\Delta+\tau)^{-1}\) and \((\Delta+\tau)^{-2}\) follow respectively from the integrable \(t^{-2}+R^{-1}t^{-3/2}\) for \(1\le t\le h^2\), and the same expression times t, yielding \(C\) and \(C K\). Above this range the compactified three long coordinates produce \(O(h^{-3})\), with the fourth factor \(O(h^{-1}+R^{-1})\). Multiplication by \(h^2\) or \(h^4\) gives the same bounds. The trace difference for f has positive sign by the Laplace representation of \(f'\).

For \(s\ge\tau\) one has \(1/s-f'(s)=\tau^2/(s(s+\tau)^2)\). The bounds for the clipped inverse and the high-frequency inverse follow by splitting below \(\tau\), between \(\tau\) and \(A\tau\), and above \(A\tau\). For a spectral error \(E\) with \(|E|\le C_A\tau M^{-2}\), each entry is bounded by the geometric mean of the corresponding diagonal entries of \(|E|\), hence by \(C_A\tau K\), even when E has both signs. A single-edge derivative of the covariant Laplacian touches only the two endpoint blocks, with operator norm \(O(|X_e|)\). Its second derivative costs \(O(|X_e|^2)\). In the second derivative of \(\operatorname{Tr} f(\Delta)\), the divided differences of \(f'\) are nonpositive. Dropping that part gives an upper bound \(C\sum_e |X_e|^2\) by the diagonal estimate for the positive matrix \(f'(\Delta)\). For the global curve in t, nonnegativity of the excess implies \(0\le \mathcal T(0)+t\mathcal T'(0)+Ct^2\|X\|^2\) for every real t. Minimizing the quadratic and adding the error E gives (4) with the stated signs. No derivative of a sharp spectral projection occurs.

## The orbital trial

At a minimizing gauge let \(Z=U_e B_e^{-1},\ a=\theta_v,\ b=\operatorname{Ad}(B_e)\theta_w,\ A=\mathrm{pr}_{\mathfrak g}(Z-I)\). Differentiating the chord square divided by two along \(e^{ta}Z e^{-tb}\) gives \(\langle a-b,A\rangle\). Summation gives \(\Phi=0\). The first variation of the Lie projection is \(a-b-[A,a+b]/2+O(|Z-I|^2)(|a|+|b|)\), since the skew part of a product of skew matrices is half their bracket. The cross term with d has sign
\[
 -\tfrac12\langle a-b,[A,a+b]\rangle
       =-\langle a,[A,b]\rangle
       =\tfrac12\langle\theta,\dot\Delta_B[A]\theta\rangle
\]
edgewise, including self-loops. Consequently the free cross term in the trace is exactly \(\operatorname{Tr}(M^{-2}\Delta)\dot\Delta_B[A]\), with the trace taken on the full product. The second-order stencil perturbation costs \(CV\rho^2\) in that cross term, by the diagonal bound for \(\Delta M^{-2}\). Both perturbations squared cost at most \(CKV\rho^2\).

The gauge trial uses a positive definite covariance \(\sigma^2 M^{-2}\), which gives a true Gaussian even on parallel constant modes. The symmetric coordinate box has probability at least \(e^{-CV\beta^{-20}}\) by Šidák and the diagonal bound, both with the original cutoff and with \(C_0\sigma\sqrt{KL}\) for a sufficiently large \(C_0\). Its restricted covariance is smaller by the convex Gaussian variance inequality. The entropy computation uses \(X=\beta\|M\theta\|^2\), \(t=\beta^{-10}\) and
\[
          -t\mathbb E_{\rm rest}X\le CV\beta^{-20}
                    -\tfrac{bV}{2}\log(1+2t).
\]
This gives the lower bound on the trial-density correction. The symmetric law kills the linear-quadratic cross term. All other errors against \(\Phi(0)=0\) cost \(C\beta V\eta^4\) by finite incidence. The trial density cancels the displayed \(\det M,\beta,c_G\) factors exactly after division by the density and use of exponential-coordinate Haar. The field distance on the support increases by at most \(O(\sqrt V\,\eta)\). This lower bound only invokes the existence of a minimizer separately for each U. Neither measurable gauge selection nor an orbit multiplicity factor is needed.

## Tilt and revised powers

The transfer kernel in rectangle-density.tex Lemma 2.1 has positive transverse multipliers on both sides. For a normal long axis every compact holonomy is in a single transverse slice, with its gauge-invariant column test. The tilt modifies these multipliers identically on every slice. The Gaussian observation step, the vertex projection and the normalized trace inequality all use that same modified kernel. This retains the one-mark estimates in the tilted law. The construction here needs the two-offset planar proof in long-seam.tex §2. For a rectangle containing the compact direction take that direction as the straight segment, and the two long axes other than the normal as the offsets. Every exchange uses only long normals. Sorting an arm produces a smaller rectangle with compact side or an entirely long rectangle. One reselects the compact side as straight whenever it appears. Up to one full winding the two arms in a sampled path stay in disjoint axial slots, and their height changes are strictly inside the axial interval. Thus no sampled transverse edge repeats. When the chord comparison uses a path wound back to its starting vertex at period one, the base one-step comparison applies. The auxiliary displaced straight word with its two coincident connectors is used only in a deterministic sorting comparison, while the current bound uses the ensemble with no repeated link. This distinction avoids applying the strip lemma to a repeated connector. All relevant constants are uniform in R.

For the potential, \(\sqrt{W_R}\) is the norm of the list \(I-\operatorname{Ad}(P)^k\) with squared coefficients \(R^3 k^{-1}\int e^{-kR\omega}\). These are \(O(k^{-4})\) uniformly, so the telescoping bound for the individual powers has summable squared effect. For each column
\[
 \big|\sqrt{W_R(P_y(U))}-\sqrt{W_R(P_y(B))}\big|^2
       \le C R \sum_{e\ {\rm on}\ y}|U_e-B_e|^2 .
\]
Multiply by \(R^{-3}\), sum over the disjoint columns and use weighted Cauchy. This yields (a) in the minimizing gauge. The label mask is deterministic once the representative is fixed. The heat comparison (b) keeps one lifted traversal for each starting layer and both signs. The scalar coefficient identity follows by Fourier expansion with a positive mass first and monotone convergence of the walk series. At \(j\le h^2\), the lost fraction for \(z=16/(16+\tau)\) is \(1-z^j(1+j(1-z))\le C(j\tau)^2\), including the first step. The dyadic sorting estimate uses a complement of size at least \(\lfloor j/2\rfloor\) for every nonroot subtree. This remains valid for an odd parent split.

For the refined scales use \(\sigma^2\le r/(h^5L^5), K\le C L h/r\). Then \(\rho^2\le(h^4 L)^{-1}\le\delta/L\), \(K\rho^2\le C\delta\), \(\rho\tau K\le C\delta\sqrt L\), and \(\beta\eta^4\le C\sigma^2 K^2 L^2\le C\delta/L\). The worst Young loss at deficit \(L^{-2}\) is \(L^2\rho^2\le C\delta L\). The curvature term has
\(L^2(L^3+hL^2/R)\sigma^2/\delta\le r^2/h^2+r^2/(hRL)\le2\).
This uses the strengthened action certificate without a logarithm, obtained by Markov from the one-plaquette second moment. The retained label event can be chosen with probability at least one half by making the individual failure margins sufficiently small. The pinning and local trace formulation are consistent with this trial. The claims concern the finite-volume tilted pressure and its fixed-regulator time limit.

## Independent control

Run python3 -B work/wilson-resume/four_pressure_orbit_check.py, SHA-256 087e5cccbb60c25b9b8ef38a589a00297c577c60f2e04beadbd0533b790fd5db. It verifies 19,683 quaternion bracket signs including 11,808 failures on reversal, 14,754 rational scalar comparisons for the resolvent and the lazy coefficients, and 690 schedules for the refined powers. The finite tests do not certify the Gaussian inequalities or a physical continuum limit.
