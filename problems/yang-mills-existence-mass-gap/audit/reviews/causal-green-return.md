# Causal frame and local Green comparison

I verified Stack+ packet 8bf8efaa66d40505157a7fd16c69e0217e73e8c747230f8dd369538dbebcba5b, including two ancestors, in work/trace-resume. I checked Sections 4–5 of moving-causal.md SHA-256 6e7354c2dd74aeee279f8aa90d40a43838378ba0a83a4ce769f1cab7da60e75b using the asserted low-frequency decomposition and predictable gauge estimates from Sections 2–3. The local Green and action bounds pass with these inputs.

## Interior scalar estimates

In a clean spatial column outside the stated enlarged exceptional region take a ball of radius a small multiple of \(1+t\). For a small time index boundedness suffices. Otherwise keep clear of the first time layer and use odd reflection at the terminal layer k. The Dirichlet condition makes the reflected equation hold at k by cancellation of the two adjacent values. There is no loss in the coefficients, which depend solely on the initial spatial field. A radial coordinate tree rooted at the spatial center has link defect \(O((1+s)\delta)\) on radius-s shells. Recover any off-tree link by successively interchanging the oriented edge with each leg of the route to the root. The number of crossed faces is \(O(1+s)\). The profile retains the small factor near the center. On the clean support all curvature commutators in the clamped matrix are unmodified, or may be treated as bounded zeroth-order terms \(O(\delta)\). The gauge is independent of time.

Write \(\partial\) for ordinary first differences in four dimensions and \(\partial_A\) for the covariant ones. On a ball of radius \(2s\), \(1\le s\le r\), testing the equation with \(\zeta^2 U\) for a cutoff of slope \(C/s\) gives
\[
 \|\partial_A U\|_{2,B_s}^2\le
             C(s^{-2}+\delta)s^4\delta^2 \le C s^2\delta^2 .
\]
Indeed the bond identity for transported values u,v reads
\[
 \langle v-u,\zeta_y^2 v-\zeta_x^2u\rangle
       =|\zeta_y v-\zeta_xu|^2-(\zeta_y-\zeta_x)^2\langle u,v\rangle .
\]
The same bound holds for the ordinary gradient because the difference between the two gradients is bounded by \(C s\delta^2\) pointwise. Let \(R=\partial_A-\partial\). Then exactly
\[
  \partial^*\partial U-\partial_A^*\partial_A U
               =-\partial^*R U-R^*\partial_A U.
\]
Here \(R\) acts by matrix coefficients on neighboring values, bounded on the shell by \(C s\delta\). Its adjoint has the same estimate with sites interchanged. The inhomogeneous terms after passage to ordinary coordinates are thus scalar terms bounded by \(C\delta^2\), a divergence term with field bounded by \(C s\delta^2\), and a mixed term of sum norm at most \(C s^4\delta^2\) on an s-shell by Cauchy.

The lattice Green kernel difference of order j is bounded by \(C_j(1+s)^{-2-j}\) for \(j=1,2,3\). For clarity one may take Fourier annuli of frequency \(\rho\ll1\); the multiplier is a symbol of order \(j-2\) there, and $N$ integrations by parts give a bound \(C_N\rho^{j+2}(1+\rho s)^{-N}\), summable for \(N>j+2\). The rest of the multiplier is smooth. Applying a spatial-temporal cutoff at radius r to the equation, use summation by parts on the divergence term with the cutoff included in the field. Its new cutoff term has the size of a scalar term on the last annulus. For order \(a=1,2\) the three shell contributions are therefore all at most \(C s^{2-a}\delta^2\). The cutoff-product errors on the largest shell have sum norm \(O(r^2\delta)\), yielding \(O(\delta r^{-a})\). The shell sums are bounded by \(Cr\delta^2\) and \(C\delta^2\log(2r)\), respectively. Since \(r^2\delta\) is bounded, these give the required estimates. Passing back to covariant differences at the center costs \(O(\delta^2)\) for each of the finitely many first- and second-order stencils. Summing for \(s>t\) gives the stated \(W_t\) and \(dW_t\) estimates. All Laplacians here are on the locally lifted lattice, including across a periodic spatial seam.

## Linear comparison in the predictable frame

The new kinetic background is \(a_{t+1}-a_t-dv_t\). The summation previously audited for the clamped action therefore acquires the term \(-\sum_t\langle v_t,d^*J_t\rangle\). Here \(v_t\) has bounded sup norm and \(O(\ell b)\) in the squared-sum norm. With \(\sqrt m=b/k^3\) and \(\delta\asymp k^{-2}\) the boundary term from \(d^*U_{k-1}\) costs at most \(C k\ell b\,\ell b/k^3\). In the double sum move \(Dd\) onto \(v_t\). Its norm is bounded by \(C(\delta\ell b+\sqrt m)\). The remaining \(DU_s\) cost is at most
\(\sum_{s\ge1} C s\ell b/(1+s)^2\le C\ell^2 b\).
The \(E_1 U_s\) part costs at most \(C k^2\ell b\sqrt m\delta\) by bounded incidence. Replacing \(v_t\) with \(W_t\) in the quadratic energy uses its global \(O(k\delta)\) sup bound even outside the clean columns. The extra term \(-\sum\langle U_t,E_1U_t\rangle\) is smaller. The terminal spatial term costs at most \(C\ell^2 b^2/k^2\), and the clamping term paired directly with \(a_t\) costs \(C k\ell b\sqrt m\delta\).

In the \(DU\) correction and resolvent commutator, use the bound \(\|\nabla Z_t\|\le C\ell^2 b\) against
\(C(\delta\ell b/(1+t)+\sqrt m\delta)\), and the bound
\(\|Z_t\|\le Ct\ell^2 b\) against
\(C(\delta\ell b/(1+t)^2+\sqrt m\delta)\).
Each product sums to \(O(\delta\ell^4 b^2)\). Also \(\|R(Q_c)f\|\le C\ell^2 b\) by summing the first-column extension estimate. The replacement by \(SF\) in both sides of the square costs \(O(\delta\ell^2 b^2)\). This confirms the signs and the advertised order.

The nonlinear estimate uses sum norms for the background error paired against a bounded linear increment; both are essential for the power improvement. The \(O(k^3m)\) exceptional columns affect \(O(k^4m)\) faces. This is \(O(b^2/k^2)\) and all discarded true and model entries are bounded globally by the compact geometry, bounded logarithms, and the clamped global sup estimates. No rare-event improvement is being assumed for a weighted test here.

Run python3 -IB work/wilson-resume/causal_green_check.py, SHA-256 0baf9214f168313b086b6a371c96e6399b46e80101fd2b539aced771c07d39bf. The independent tests exercise 116 rational orthogonal edge identities and cutoff identities and 4,288 annular powers. Dropping the lower-order term fails at 103 sites. These controls verify the local algebra and powers, not the nonlinear Wilson construction.
