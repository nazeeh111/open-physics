# Refined bridge and slow endpoint comparison

Verified root Stack+ 960519a8ce39734e117375e29553830a22f4b25b017e6b009507e62af58303e4 against work/channel14/cold-refinement.md SHA-256 044a92d398ddec04c2f30572fa576f2899cd427ccc381d1cf061d1e5fbf5c80e. The stated refinement passes under its good-gauge hypotheses. The conclusions on pairs of signs require a common target center as described below.

For the determinants, the count \(O(N\log n)\) from the free scalar modes is admissible even with no polynomial upper bound on n since \(\log n\le(\log\beta)/2+n/\sqrt\beta\). At \(J=\lceil\beta^{1/4}\rceil\), winding around a long spatial period is impossible up to J. Sorting a contractible part while keeping the time order intact is the same operation as in cold-hodge-return.md. The nonzero short displacement \(bR\) leaves a repeated product whose squared adjoint chord is at most \(C b^2\) times that of one short product. Summing \(j^{-3}e^{-c b^2 R^2/j}\) costs \(C/(b R)^4\) by dyadic grouping around \(b^2R^2\). The R choices of base height then give the stated \(R^{-3}\) coefficient. For the curvature contribution, the return bound and the \(j^4\) sorting cost yield \(C(J^2+J^{5/2}/R)\le C\beta\). The lazy-walk tail and the adjusted pin count fit \(V\delta\).

For the spatial smoothing, an increment of the ambient averages has expected squared image distance controlled by a fixed multiple of the original squared difference. The derivative bound of the rectangular orthonormalization follows by differentiating its QR equations: the skew rotation below the diagonal is determined by the strictly lower entries of the variation multiplied by the triangular inverse, and the perpendicular variation has the same inverse. The projection composed with the inverse on the group fixes initial data. The four weighted costs, consisting of total gradient and winding errors plus their respective terminal-layer errors, can be realized simultaneously by minimizing their normalized sum. The same choice works when some individual budget vanishes because the corresponding nonnegative term then vanishes almost surely. For the last short product put
\[
          A_v=v M+R m N(\log\beta)^k/\beta .
\]
The summed winding cost during smoothing is \(O(mA_v)\) before its \(R^{-3}\) weight, and the final-layer cost is \(O(A_v)\).

For the slow part put \(u=t/m\), \(G_r(u)=F(ur/R)^{-1}F(u(r+1)/R)\). The matrix \(F(v)=\exp(-vL_0)\exp(vL)\) is smooth on the whole bounded parameter set. To estimate \(G_r\), write it as a function of \(u,r/R,h=1/R,L,L_0\), equal to I at \(h=0\) or \(L=L_0\). Mixed derivatives in h and L, also after a u derivative, are bounded. Thus \(\|G_r-I\|+\|\partial_u G_r\|\le C|L-L_0|/R\), and the Lipschitz constant in L is \(C/R\). The ordered product of the first r new links is precisely \(F(ur/R) Q_r\). In particular the final product is \(F(1)P=A^{-1} A P^{-1}P=I\). Reversing the increment order would not telescope.

The Haar expectation for the common shift follows by integrating the squared derivative of the regular logarithm along a translated shortest path. The root-space singularity is bounded by the reciprocal minimum eigenvalue separation. The squared Vandermonde factor gives \(O(t^3)\) measure for separation below t by integrating in one angle difference on the determinant-one torus. A net of \(O(1/t)\) points excludes contact of a translated fixed path with the exceptional set almost surely. One can choose the same A for the total log-displacement and log-gradient bounds at both endpoints. The transverse change in the new short links is bounded at each r by \(C|\Delta V_r|+C(|\Delta L|+|\Delta Q_r|)/R\), because the conjugated increment differs from identity by \(O(1/R)\). Summation uses \(\sum_r|\Delta Q_r|^2\le R^2\sum_r|\Delta V_r|^2\) and the terminal product estimate. The prefix gauge reset costs \(O(R^2N(\log\beta)^k/m)\) after multiplying by \(\beta\). One reset at each outer and inner end and two m-step portions on each side give time \(4m+4\).

## Uniform optimization

For every \(m\) between \(c\beta^{1/4}\) and \(c'\sqrt\beta R\), with the constants chosen to fit the available shift tests, \(R^2/m\) and \(m^2/(\beta R^2)\) are bounded. Thus the full cost is at most
\[
 C\{N(\log\beta)^{k+1}+m(N\delta+vM/R^3)+v M\beta/(mR)\}.
\]
The last two terms are minimized up to fixed factors by
\[
 m\asymp \max\!\left(\beta^{1/4},
          \sqrt\beta R\,\sqrt{v/(v+R^4\delta)}\right).
\]
Use the first alternative at \(v=0\). With the lower cutoff the excess is at most a constant times \(\beta^{1/4}(N\delta+vM/R^3)\). When this cutoff is active, \(v/(v+R^4\delta)\lesssim1/(\sqrt\beta R^2)\) forces \(v\lesssim R^4\delta/(\sqrt\beta R^2)\), so the extra cost is \(O(N)\). After rounding, the uniform optimized bound is therefore
\[
                  C N\left((\log\beta)^{k+1}
                 + R^{-3}\sqrt{\beta v(v+R^4\delta)}\right).
\]
At the fixed length in the packet this reduces to its stated cost. In particular \(v\le C R^4\delta\) implies the claimed \(O(N\beta^{1/8})\).

For a longer power \(2n+j\), if the comparison holds at n on a set \(\Omega\) with \(\int_\Omega\psi^2\ge p>0\), sandwich the two n-step bounds around \(\langle1_\Omega,P^j1_\Omega\rangle\ge(\int_\Omega\psi)^2\ge p^2/\|\psi\|_\infty^2\). This adds \(O(N\log\beta+\log(1/p))\), independently of j.

## Signs and common labels

For a real excited eigenfunction let \(v_\pm\) denote the two unit normalizations of its sign parts. The cross term in the identity for \(\lambda^n\) can use the larger of their two coefficient ratios, at least one. This argument requires a lower bound on one pair of sets each carrying sufficient first mass for its own sign. If the hit estimate initially gives the union of the q center translates of a small-winding set, a center-invariant \(f\) has center-invariant sign parts and \(\int_{\Omega_1}v_\pm\ge q^{-1}\int_{\cup_z\Omega_z}v_\pm\), directly by the union bound. Both signs can then use the optimized common-center bridge. For general \(f\) the two signs can concentrate at different centers, so use the unrestricted scale unless a separate common-overlap estimate is established.

work/trace-resume/coldplus_hodge_check.py SHA-256 c4b43938f34b693a8b6691848636f08c409f457fa6a00739f3fab27ebbcd892d verifies 510 noncommuting \(SU(2)\) prefix identities and rejects the reversed increment in all 12 cases with more than one short link. The 105 exact rational scale comparisons include zero displacement and the floor regime.
