# Uniform pressure at the square-root error scale

Verified root Stack+ fe2e595ecec17e1542d450165311e9ffa1369c5ec5cb3a7fa225dce6e5f85306 against work/reviews/pressure-improvement-return.md SHA-256 5b50001bddeb7bd5bd555ac3db4b2af80496a6585361934624d01aa93f70e76e. The pinching, curvature losses and identity-bridge lower bound pass for \(H\ge\beta^{1/4}\), arbitrary \(R\ge1\), and \(\beta\) sufficiently large, with the fixed compact group and faithful metric of the original pressure estimate.

## Upper bound

For the disjoint exact bad-face projections \(E_B\), positivity of \(A(\gamma)\) permits
\[
 \big\|A(\gamma)^{1/2}\sum E_B f\big\|^2
 \le\left(\sum_B\|E_B A(\gamma)E_B\|\right)
                      \sum_B\|E_B f\|^2.
\]
The position of this estimate before any kinetic truncation matters. The two endpoint factors paid for each bad chord are \(\exp(-\beta\tau^2/4)\) each, leaving the rate \(1/(2\sigma^{2/3})\) per bad face. The later near/far split does not require positivity of the individual truncated operators.

At the reference field every retained affine chord is within \(O(r^2)=O(\sigma)\) of its true value on the enlarged near balls. Intersecting the affine chord constraints therefore gives a convex domain containing the relevant support, with actual retained chords \(O(\tau)\) everywhere. A critical point in the argument is to compare first-differential operators before squaring. If \(h\in W\) and \(J_g\) is the retained exact differential in the chart, \(\|(J_g-D_*)h\|\le Cr\|h\|\) after orthogonal right rotations of the outputs and removal of the zero omitted rows. Hence
\[
       \|J_g h\|^2\ge\tfrac12\|D_* h\|^2-C r^2\|h\|^2.
\]
The second-differential cost against the chord is \(C\tau\|h\|^2\). In \(D_*^*D_*\) the mixed commutator on W has the same size since every omitted stencil vanishes and \(\ker d_*^*\) kills the gradient term. Thus a sufficiently large fixed coefficient in the \(\tau\) cutoff gives the claimed Hessian lower bound. The embedded resolvent argument in wilson-final-hodge-return.md gives the coordinate diagonal bound since \(\tau\ge r^2\). Arbitrary convex slices, including those selected after fixing the slow variables, can be treated by the same log-concave comparison.

On X the low spectral contribution below \(\tau\) is at most \(C N(\tau^2+\tau^{3/2}/R)\le C N\sigma\). The retained linear perturbation trace vanishes by off-diagonality, and the quadratic part costs \(C \tau^{-3/2}V(U)=C\sigma^{-1}V(U)\). For \(R\le\beta^{1/8}\) the winding error is bounded by the same coefficient. The dropped part in \(V(U)\le V_g+C(N\sigma^2+j\sigma)\) therefore costs \(C(N\sigma+j)\), and the good part is absorbed using \(\beta=\sigma^{-2}\). For \(R>\beta^{1/8}\) the crude tilt contributes at most \(C N/R^4\le C N\sigma\) and no winding term is needed.

The low subspace in the reference transverse kernel has dimension \(m\le C N(\tau^{3/2}+\tau/R)\le C N\tau\). Use
\[
           Y\le 2(X_*+L_*)+C r^2 I
\]
by the unsquared comparison. With \(\|L_*\|_{\rm HS}\le C\sqrt N \sigma\), this gives \(\operatorname{Tr}Y_l\le C(m\tau+\sqrt{mN}\sigma)\). Thus
\[
   \operatorname{Tr}\omega(Y_l)
      \le C(m\sqrt\tau+m^{3/4}N^{1/4}\sqrt\sigma)
      \le C N\sigma,
\]
since \(\tau^{3/2}=\sigma\). The weaker bound by an additive \(O(r)\) on the squared operators would lose a factor \(\sigma^{-1/12}\) at \(R=1\). In the gradient block keep the separate \(K r^2\) cutoff. The low count costs \(O(N\sigma)\), the high perturbation \(C r^2\operatorname{Tr}\Delta_h^{-1/2}\le C N\sigma\), and the curvature contribution \(C N\sigma^2(1+\log(1/r)+(Rr)^{-1})\le C N\sigma\). The high fast compression uses the true Hessian diagonal estimate from the first paragraph; the attached sum of chords is absorbed by Young's inequality. Summing both bad sets now costs at most \(C N\sigma\) in logarithm.

## Identity-bridge lower bound

At \(n=\lceil\sqrt\beta\log\beta\rceil\), partition all four axes at scale \(\ell=\lceil\beta^{3/16}\rceil\), keeping the short circle whole when \(R<\ell\). The inverse norm on pinned differences is at most \(C\ell^{5/2}\), even for a self-loop, since each box contains at most \(C\ell^4\) sites with paths of length \(O(\ell)\) to its pin. Thus \(\eta\ell^{5/2}=O(\beta^{-1/32}\log\beta)\) for \(\eta=C\beta^{-1/2}\log\beta\), and \(p\log\beta\le C V\ell^{-3}\log\beta=O(V\sigma)\).

For \(H\) below n, the diagonal bound through \(n^2\) steps is at most
\[
 C\left(j^{-2}+j^{-3/2}/R+H^{-2}j^{-1}
                          +(H^2R)^{-1}j^{-1/2}\right).
\]
Sum and use the time spectral decay after \(n^2\), multiplying the value at that time by \(O(n^2)\) for the tail. This yields \(C(1+H^{-2}\log n+n/(H^2 R))\le C\log\beta\) since \(H^2\ge\sqrt\beta\). The log-sized Gaussian threshold therefore still has a polynomially small individual tail of any fixed order by the choice of its coefficient. The cubic symmetry, pinned Jacobian and determinant accounting in cold-hodge-return.md apply. The determinant at identity is already scalar with multiplicity b, and the remaining \(N\log n\), \(N\log\beta\), \(V\eta^2\log\beta\) and \(V\beta\eta^4\) all cost \(O(V\sigma)\).

The lower comparison is for the unnormalized power \(K^n(I,I)\), \(K=\Pi A\). Its upper bound by \(\|A\|^{n-2}\|K(I,\cdot)\|_2^2\) costs a further \(C N\log\beta\) before division by \(n-2\). Since \(E_f=O(N)\), replacing \(n/(n-2)\) by one in the main term costs \(O(N/n)\). This proves the claimed \(C N\sigma\) lower error without using an upper pressure bound or a nontrivial good-background event.

## Controls

work/trace-resume/bias_hodge_check.py SHA-256 1cd946c453492621bd25099bb8449eee4db8b55089a568af9203c44a6b3da740 checks 36 exact thin- and thick-period scale choices, exhibits the loss from the direct squared-operator perturbation at six thin scales, and tests the positivity-sensitive block summation on a rank-one matrix before and after deletion of its diagonal entries. The previously verified curved-background and pinning identities remain unchanged.
