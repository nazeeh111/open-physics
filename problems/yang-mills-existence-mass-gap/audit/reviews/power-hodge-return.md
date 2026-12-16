# Pinching and the transverse Hessian

Verified Stack+ 7c74f52b9913263be9260842adfa53590f7a6add23244ab40edae285678e5795 against work/channel14/power-pressure.md SHA-256 520cff26a6cadb91cf022ae21d16364369544e10a608756d7ce387f058195bd5. The fast Hessian trace argument passes for the defining real metric of \(SU(q)\), including short periods one and two. This review concerns the lower bound for that trace and the local estimates it needs.

## Local geometry and the embedded resolvent

At \(x_e\) the left-trivialized differential of \(\exp(x_e)U_{*,e}\) is \(T_e=\int_0^1\operatorname{Ad}_{\exp(t x_e)}\,dt\). Thus \(\|T-I\|\le Cr\), \(T^*T=I+O(r^2)\) by skew adjointness, and \(TT^*\) has the same bound. For the mixed \(i,j\) commutator at x the two paths to \(x+e_i-e_j\) enclose the face based at \(x-e_j\). Both tested edges \(w_i(x)\) and \(w_j(x+e_i-e_j)\) are on that face. Setting W to zero on edges of bad faces suffices here. Coalescing edges on a short period preserves this statement. For the remaining faces the projected commutator has form norm \(O(r)\) by bounded incidence and the chord threshold. On W this gives the comparison of \(D_*^*D_*\) with \(X_*\), since \(d_*^*w=0\). The perturbation of the good-face Hessian anywhere in the enlarged chart is of order r in operator norm, so the large fixed A makes \(\operatorname{Hess}_W V_g\ge c X_W\ge c A r I\).

Use the embedded resolvent inequality with the inclusion \(Z:W\to E\) and positive \(X+tI\),
\[
 Z(Z^* X Z+t I_W)^{-1} Z^* \ \le\ (X+tI_E)^{-1}.
\]
For the left quadratic form the maximizing vector in the dual formula for the right side is restricted to W. Integrate against \(t^{-1/2}\,dt/\pi\), after a fixed scalar shift as needed, to bound the embedded \(X_W^{-1/2}\) by \(C(X_*+rI)^{-1/2}\), using \(X_W\ge A r I\). This proves the needed coordinate diagonal bounds for both the covariance and \(\omega'(\operatorname{Hess}_W V_g)\). The weaker compression bound by \(P_W(X_*+rI)^{-1/2}P_W\) alone would leave a spatially nonlocal projection on either side of the diagonal estimate.

## Trace comparison at the mean

Extend the mean by keeping the far coordinates at the reference values. The dropped contribution is at most \(C[V_*+ r^2(j+N r^2)]\), which gives the asserted estimate since \(V_*\le C N\sigma^2,\ \sigma\le r^2\). The spectra of \(Y=T^*(D^*D+dd^*)T\) and of the corresponding operator before T agree up to relative \(1+O(r^2)\) factors by the singular value principle, including exact zeros. The trace cost is \(C N r^2\) because \(s\omega'(s)\) is bounded.

Apply the mixed-basis scalar Taylor comparison in short-hodge-return.md at the mean with threshold r. The low eigenvalue count for X gives \(C N(r^2+r^{3/2}/R)\). On the high eigenvalues the linear trace term is zero since \(L\) is off diagonal in the edge directions, and the quadratic term costs \(C r^{-3/2}\|L\|_{\rm HS}^2\le C r^{-3/2}V(U)\). The diagonal resolvent estimate can sharpen this last coefficient to \(C(1+|\log r|+1/(R\sqrt r))\) as in the preceding audit. Either version suffices. The adjoint heat deficit \(q^2-|\operatorname{Tr}P|^2\) uses the complexification on traceless matrices and agrees with the real trace of the adjoint action. Sorting the walks and summing over starting levels therefore gives the original \(R^{-3}F\) gain with \(C R^4 V(U)\) loss. For \(R\le r^{-1/2}\) these losses together are \(C[N r^2+j+r^{-2}V_g]\); \(r^{-2}\le r^2\beta\) by the scale condition. For \(R>r^{-1/2}\), \(\gamma F\le C N/R^4\le C N r^2\) needs only the free diamagnetic trace.

## Orthogonal splitting

Averaging orthogonal block sign changes and taking the concave trace gives \(\operatorname{Tr}\omega(Y)\le\sum_i\operatorname{Tr}\omega(Y_i)\). The following checks keep the direction of the comparison.

* On W the \(d^*T\) term is bounded in norm by \(C r\). The chord differential differs from \(D T\) pointwise by \(C|I-U_p|\sum_{e\in p}|w_e|\) owing to the adjoint around the plaquette. The Hessian remainder has the same chord coefficient times the sum of squared incident vectors. No term survives from an omitted face. The tangent upper bound at the positive Hessian uses the bounded embedded diagonal above, giving \(C N r^2+C\sum_{\rm good}|I-U_p|\). The last term is bounded by \(\epsilon\beta V_g+C_\epsilon N\sigma^2\).
* The auxiliary coordinate constraints have codimension \(O(j+N r^2)\). In the low part of \(\ker d_*^*\), min–max on the compression gives \(m\le C N(r^{3/2}+r/R)\). The bound on the Y trace follows from the Hilbert–Schmidt estimate \(\|L_*\|_{\rm HS}\le C\sqrt N r^2\), the trace of the low compression and the \(O(r)\) perturbation. Cauchy–Schwarz against the square-root trace yields \(C[m\sqrt r+m^{3/4}N^{1/4}r]\). For the last term use \(r^{17/8}\le r^2\), and \(r^{7/4}R^{-3/4}\le r^{3/2}/R\) for \(R\le r^{-1}\) or \(\le r^2\) for \(R>r^{-1}\).
* The range of \(d_*\) is parametrized by \(Z_1=d_*\Delta_*^{-1/2}\) on the positive spectral subspace. At most \(C N r^2\) gradient dimensions come from \(\lambda\le K r^2\). On the rest \(d_*^*Z_1=\Delta_*^{1/2}\) and \(\|(d^*T-d_*^*)Z_1\|\le Cr\), yielding \(B\ge c\Delta_*\) there. The nonzero spectrum of B is bounded in descending order by that of \((1+Cr^2)\Delta\) since \(Z_1 Z_1^*\le I,\ TT^*\le(1+Cr^2)I\). Tangency and inverse-square-root order bound the curl addition by \(C\|D T Z_1\Delta_*^{-1/4}\|_{\rm HS}^2\). The perturbation \(D T-D_*\) costs \(C r^2\) times the high trace of \(\Delta_*^{-1/2}\), hence \(C N r^2\). The remaining \(D_*d_*\) is a forward curvature coefficient times a shifted site value. The high-mode diagonal of \(\Delta_*^{-3/2}\) is bounded by \(C(1+|\log r|+1/(Rr))\) through comparison with the shifted power. This gives the claimed cost with \(V_*\) as coefficient.

Subtract the gradient contribution and the small blocks from the full lower bound to recover twice the site trace on the fast Hessian, up to the stated losses. The local trace step does not require a uniform infrared gap or an upper bound on R.

## Discriminating controls

work/trace-resume/power_hodge_check.py SHA-256 137af9d81939c606912b7a878bbdceba87c6044f7b1fd4ab7b0b4816919a0936 verifies 432 exact rational embedded resolvent diagonals. In 86 cases replacing the embedded compressed inverse by the ambient inverse sandwiched by the projection violates the corresponding diagonal comparison. It also checks 1,440 mixed plaquette incidences for all \(1\le R\le5\).
