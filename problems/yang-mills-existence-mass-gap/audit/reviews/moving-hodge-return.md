# Action and Hodge correction for a translated Wilson slice

I verified the current Stack+ packet 95ae5f6409ddbce280dd8946d8590043a16cdd91642d0b0f7cae20b5299e3bb8 in work/trace-resume and checked moving-hodge.md SHA-256 7879950b48bf1c5760771d74ac0575f997a20dd90ca17b78a09e13c9fe10b1e6 against moving-sharp.md SHA-256 e492af518a24592abb191e10695eaa32e8594689d57dadaaa921f2b5a945aa55 and moving-plan.md SHA-256 1b80d4e6b6a5f2efee40438dc694999f8c4e980bc67f3855413614b159104b80. The temporal correction, resolvent comparisons and exponents pass when the active window satisfies the stated good conditions. I examined the deterministic comparison of action increments, conditional on the probabilistic control of those good windows.

## Signs and frame conventions

In each oriented strip, undo the spatial permutation on the translated arc first, so that the original A and the vertex rotation g are known. The old time-link product h_t uses only links preceding the current one. Recover successive time links by inverting each fixed Haar translation after the earlier links have been recovered. Now each interior spatial correction is a fixed left translation in the old h_t frame. This proves invertibility and product-Haar preservation by conditional integration. At the initial slice the new frame is g and at positive t it is h_t. In these frames the modified time link is exp(W_t), including at the first step where the extra factor g^{-1} cancels the initial rotation. The linear kinetic shift in the oriented temporal plaquette is
\[
 J_t=U_{t+1}-U_t+W_t(x)-\operatorname{Ad}_{A_\nu(x)}W_t(x+\nu)
       =U_{t+1}-U_t-dW_t .
\]
This uses the forward shift sign \(d_j=S_j-I\). Since \(W_t-W_{t-1}=d^*U_t\), the second difference is \(J_t-J_{t-1}=(P-dd^*)U_t=D^*DU_t\). Reversing either one of the two signs would leave an uncanceled longitudinal term.

Write \(C=C(P)\). The final flux is \(J_{k-1}=-C\Delta\). With \(Y_0=U_k=0\), summation by parts cancels every interior term in
\[
 \sum_t \langle Y_{t+1}-Y_t,J_t\rangle
         +\sum_{1\le t<k}\langle DY_t,DU_t\rangle
             =-\langle Y_k,C\Delta\rangle .
\]
The same computation with U gives the exact quadratic correction
\[
 E_0=\langle\Delta,C\Delta\rangle
   +\langle D\Delta,\sum_{t=1}^{k-1}DU_t\rangle
   -\sum_t\langle W_t,d^* J_t\rangle.
\]
Here the last term cannot be dropped even when \(Dd=0\).

## Resolvent and exceptional terms

For \(s=4\sinh^2(\omega/2)\), the Dirichlet kernel entry \(G(s)_{t1}\) is \(\sinh((k-t)\omega)/\sinh(k\omega)\). It is bounded by \(\exp(-t\omega)\), which gives \(\sqrt{s}\sum_{j>t}G(s)_{j1}\le C\) and \(\sqrt{s}G(s)_{t1}\le C/t\). To see the stronger \(\sqrt{s}\,C(s)\le C/k^2\), use \(\omega\sinh\omega\le C\omega^2\) on the fixed spectral interval and boundedness of \(u^2/\sinh u\). For endpoint zero modes the formulas use continuity. The Chebyshev tail proof in moving-sharp remains valid for the finite layer sums in W and the differentiated operators. A fixed power of k in the tail is absorbed by increasing the near radius constant. The aligned near-field bounds only need the indicated operator norms.

At a fixed spatial layer \(W_t\) has norm \(O(b)\), and \(DdW_t\) has norm \(O(\delta b+\sqrt m\,k^{3/2}\ell\delta)=O(\delta b)\). Since \(\sum_{s=1}^{k-1}\|DU_s\|\le C\sqrt{k}\,b\), the sum over \(t<s\) costs \(O(k^{3/2}\delta b^2)\). The endpoint part of \(\sum\langle W_t,d^*J_t\rangle\) costs \(O(b^2/k)\). Also \(E_0\le C b^2\) follows using the first-step representation of \(J_0\) and \(\|W_0\|\le Cb\). The equation
\[
 (T_0+M)DU=e_1D\Delta-Ddd^*U
\]
has a minus sign. With \(Z=G(M)\mathbf1 F'\), one has \(\|Z_t\|\le Ctk b\) and
\(\|Ddd^*U_t\|\le Cb\ell\delta(1/t+1/k)\). Their pairing over time is at most \(Ck^2\ell\delta b^2\). The budget \(k^3\ell\delta\le C\) makes this \(O(b^2/k)\).

The endpoint term with \(Y_k\) needs the added strip bound in the translation direction. For the product order, \(S^j\) transports the j-th single-plaquette error to the base, and the telescoping product is in descending j. At most \(Ckm\) shifted entries contain an exceptional face. Paying \(Ck\delta\) at each has squared cost \(Ck^3m\delta^2\le Ckb^2\). The second-order accumulated product error has norm \(O(\sqrt n\,k^2\delta^2)=O(\sqrt k\,b)\). These give the stated decomposition into \((I-S)V+\Gamma\). Expand \(\langle Z,PZ\rangle\) with \(Z=C(P)Y_k\). Commutators of mixed first differences cost \(C\delta\|Z\|^2+Cm\|Z\|_\infty^2\) since each failure of commutation involves a bounded number of nearby entries. Both terms are \(O(b^2/k^3)\) using \(\|Z\|\le Cb/\sqrt k\), \(\|Z\|_\infty\le C k^{3/2}\ell\delta\), \(m=b^2/k^5\). The cross term is now bounded by \(C(b/k^{3/2})\sqrt{k}b + C b^2/k\).

For the spatial resolvent cross terms, split \([M,S]\) as \(D[D^*,S]+[D,S]D^*\). In the first term \(\|D^*Z\|\le C k^{3/2}b\) for \(Z=G(M)\mathbf1 SF\) and \(\|[D^*,S]X\|\le C\sqrt{k}\ell\delta b\) for \(X=G(M)e_1 F\). In the second term the bounds per t are \(Ctkb\) and \(Cb\ell\delta(1/t+1/k)\). Thus both fit the \(O(b^2/k)\) budget. The replacement of \(F+D\Delta\) by \(SF\) can use the sharper regular error \(C\delta\) times the local size of F and \(\Delta\), with \(O(\delta\sqrt m)\) in the exceptional region, giving \(O(b\delta)\). This avoids an unnecessary \(\sqrt{\log\beta}\) from a pointwise second-order bound, though the coarser replacement still fits the chosen rate for \(k=\lfloor\beta^{1/6}/\log\beta\rfloor\).

The nonlinear comparison should use the original small face bound on the regular region. The remainder linearized at the base costs \(O(k^2\ell\delta b)\) in squared-sum norm, and the modification of this remainder costs \(O(k^{3/2}b^2)\) in sum norm. Pair the latter with \(O(\delta)\) per original face, and pair the former with the quadratic change of norm \(O(b)\). The \(O(km)\) discarded terms have bounded increments even on exceptional sites because the modified fields are bounded and all model terms use the truncated arrays. This proves the claimed order \(b^2/k\) before restoring \(\beta\).

## Exact finite control

Run python3 -IB work/wilson-resume/moving_hodge_check.py, SHA-256 e07d95eccf7d2f69b8871cdcf1dcb47e53f285de8c2db450234aebbe0b44a104. It verifies the exact energy identities at 56 rational inputs with 2 through 9 steps, including 48 with nonzero discrete curvature correction. Removing the terminal mixed term, reversing the endpoint sign or asserting \(d^*J=0\) fails in all 56 cases. The bounded control does not prove the Wilson estimates, spatial gauge action, or limiting statements.

## Clamped operator update

I verified Stack+ packet f16e0d076ea02eff93934e90f3879b950b01de4813c6c19874db8edea69de518 (one ancestor) for moving-clamped.md SHA-256 e2483ba7f5e6781b92eb212de082ab8db8e3ac26cdcad95726f430d1299e9c3b. The updated estimates in the clamped operator, temporal correction and linear energy sections pass. This remains conditional on the specified favorable windows.

The diagonal parts of both Hodge operators are the covariant scalar difference energy. Each off-diagonal component is a signed commutator of two shifts, possibly inverse shifts, so deleting exceptional rows of the individual commutator entries and their adjoint partners leaves an operator within \(C\delta\) of the scalar diagonal in both row and column sums. One should delete the exceptional *commutator entries*, not each full row of the Hodge matrix. The resulting correction \(E_i\) can be large in operator norm but has output norm \(C\sqrt m\|u\|_\infty\) for a given bounded input. The Dirichlet temporal scalar Green function has total value at layer t equal to \(t(k-t)/2\) for a constant forcing. Domination for the scalar covariant shifts follows by iterating the positive walk probabilities and using that the associated transports are orthogonal. The smallness condition \(k^2\delta\ll1\) allows the mixed blocks to be treated by a convergent series for the supremum norm. This proves the \(O(1)\) pointwise cost for a boundary input and \(O(k^2)\) for constant forcing without assuming positivity of the clamped spatial operator itself.

For the operator norm estimates use the spectrum shifted by \(C_0\delta I\), dominating the list of covariant first differences in quadratic form. On the negative part of the unshifted spectrum the sine representation has denominator comparable to its argument since \(k^2\delta\) is small. In that range \(k\omega=O(1)\), so the exponential factors remain comparable to constants. On the positive part the hyperbolic estimates follow from the formula for each Dirichlet entry. For the input \((I-S_i)V\), duality uses the adjoint placement of the shift and \(\|(I-S_i^*)u\|=\|(I-S_i)u\|\). Multiplying \(O(1/t)\) by \(O(\sqrt{t}b)\) gives the required square-root gain. If the applied exponential length is of order t, use the directional decomposition once for half the exponential and reserve the other half for the derivative. This yields the \(t^{-3/2}\) estimate on the gradient and time difference. For \(D\Delta\) the adjoint derivative bound applies without invoking cancellation in \(\Delta\). The \(SF\) error is \(O(\delta b)\) by the regular displacement estimate and \(O(\delta\sqrt m)\) at the exceptional faces.

For \(V_t=\sum_{s>t}U_s\), the telescoping term in \(P_c V_t\) is a difference of temporal boundary increments. It is \(O(b/(1+t)^{3/2})\). The exceptional contribution \(C\sqrt m\,k\delta\) fits even at \(t\asymp k\). In expanding the square of \(P V_t\) use
\[
  2|\langle D V_t,DdW_t\rangle|
   \le C\,b(1+t)^{-1/2}
          (\delta b(1+t)^{-1/2}+\sqrt m\,k\delta)
   \le C b^2(1+t)^{-3}
\]
since \(m=b^2/k^3\). This gives the needed gradient estimate on \(W_t\).

The exact clamped energy formula includes the new term
\[
 E_0=-\langle\Delta,J_0\rangle-\sum_t\langle W_t,d^*J_t\rangle
          -\sum_{t=1}^{k-1}\langle U_t,E_1U_t\rangle .
\]
Its last contribution is \(O(\sqrt k\,b\sqrt m\,\delta)\). In the analogous cross term with \(Y_t\) the loss is \(O(k^{3/2} b\sqrt m\delta)=O(b^2/k)\). The corrected equation for DU in the plan has all four signs as required. For example \(\sum_t\|Z_t\|\|E_2 D U_t\|\le C k^{5/2}b\sqrt m\delta=Ck\delta b^2\). The mixed terms use \(\|\nabla Z_t\|\le C\sqrt k b\), \(\|\nabla U_t\|\le Cb/(1+t)^{3/2}\), and \(\|U_t\|_\infty\le C\delta\). Their sums are bounded by \(Ck\delta b^2\), and each commutator pairing takes the same form. This verifies the stronger exponent within the stated range.

Run python3 -IB work/wilson-resume/moving_clamped_check.py, SHA-256 f64adf8c7b061f0d42b7167df9077ba1d5e70bb05a5a9335b2e86fabf2d73e30. This independent rational calculation tests 90 clamped scalar complexes with both signs of the perturbations. Omitting the new energy term fails 60 cases, dropping the spatial residual fails 90 and omitting the new cross term fails 60. The test has deliberately nonzero curvature compositions and does not test spatial regularity or probability estimates.
