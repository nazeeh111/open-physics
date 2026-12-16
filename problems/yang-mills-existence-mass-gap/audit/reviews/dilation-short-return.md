# Independent review of the short-band and mixed-pair arguments

I froze the source and both excerpts in work/gap-only/short-input and verified the local Stack+ packet 66c46ad6c91b85ba25611a524046232434c7eeae29aad471378d4b862b87ea0c. The source SHA-256 was 2d0175114c9cca13421b6e16559c0b0e48a6fde034ffbf440db9eb0b957fe943. The excerpt digests were 93a4ce419c2b5312fb7765017a9c562ef2b6aa30db5533c0ea5f5f9c83539356 for sharp.tex and a028cb95e293177c967c728deb81e9af80d89662ac80331aac6722ab36f463e9 for example.tex. This review concerns the two added arguments against the stated hypotheses and earlier commutator formulas.

## Decision

I found one sign error in the frozen mixed example, reported it to the author and verified its correction in trace-threshold.tex at SHA-256 a7fe75b29258b9bb075dab2f71552f3e934db7903183c576902d3dd5d02d42f6. There is no remaining obstruction to the two local arguments. At this check the separate example.tex staging excerpt still used the old sign, so use the corrected full source for integration.

## Mixed quadratics

The trace convention is \(\Theta=T^\alpha{}_\alpha\) at line 80. With the displayed plus sign in front of the improvement at lines 1307–1309, its trace is \(+3\lambda\Box{:}\phi\varphi{:}\), since \(\eta^{\alpha\beta}\eta_{\alpha\beta}=4\). The initial sign on line 1313 was negative. The mixed-pair projection contains the square of this coefficient, so the sign change leaves its calculation unaffected.

All three quadratic species are even under the joint sign. In the even subspace a nonvacuum state has massive total momentum unless it is composed solely of massless quanta with collinear momenta, a product-null set. The improvement is a spatial divergence in all time-row components. The translation charges therefore persist. The vacuum massive-massless term is proportional to \(s\) in magnitude and has support beginning at \(m^2\), whereas the two-massive term starts at \(4m^2\). They are orthogonal in the free Fock space. Restricting to the cyclic subspace does not decrease the squared norms calculated there, and estimates from an ambient particle projection remain legitimate lower bounds since the free Hamiltonian preserves those sectors.

The only contraction with two outgoing massless legs joins the two massive legs. On the separated Euclidean locus, with \(p_n=\mathbf p\cdot n\), the two Laplacians yield inside the real part
\[
 e^{irp_n}\left[m^4G+4im^2p_nG'-4\big(2|\mathbf p|^2G'/r+
                       p_n^2(G''-G'/r)\big)\right].
\]
The two terms of \(|\mathbf p|^2G'/r\) are the time and spatial Hessians. The coefficient at order \(p_n^2\) agrees with lines 1337 onward. For \(c=1/(4\pi^2)\), \(G(r)=c/r^2+o(r^{-2})\) in the rescaled twice-differentiable sense gives \(G''-G'/r=8c/r^4+o(r^{-4})\). This verifies the leading \(-32c/r^4\). Choosing momenta with both first components nonzero and then scaling them to zero separates the small-energy assertion at fixed small \(r\) from the norm limit at fixed nonzero momenta. The latter uses a genuine six-dimensional open set. The convergence of the two-wave expression after multiplication by \(r^4\) is uniform on compact sets away from zero momenta because the individual waves and their derivatives there are bounded and the propagator converges with two derivatives. Heat factors are uniformly positive on the chosen compact set for fixed padding. Neither step requires an opposite-momenta set of positive measure.

## Short bands

At lines 1144–1161 the identity follows by moving the symmetric \(C\) against the opposite entry and using \(4Z=[C,S]\). The undifferentiated terms are bounded by \(b\|Z\eta\|[(2/e)\|CZ\psi\|+2\|C\psi\|]\). In the first differentiated contribution, expand \(bC(vZ\psi+2Ht v'\psi)\) by moving only the functions of \(t\) left. Thus \(H\) remains inside the word and introduces no unbounded negative power of \(b\). Every differentiated term has total weight at most three, and the opposite side on the transition is the extra smooth cutoff times \(tv\psi\) of weight zero. In the other pairing the cutoff times \(Z\eta\) has weight one, and the differentiated part of \(tbC\eta\) has weight at most two. All cutoff derivatives satisfy the required band estimates. Using the quoted transfer estimate for both entries and absorbing the linear term yields
\[
 \|Z\eta\|^2\le C_{\psi,\theta}\big(b^2+\delta^{-3}\|\Pi\psi\|^{2\theta}\big).
\]
The passage to the \(S^{1/2}\) bound introduces only a fixed factor \(2/e^2\) after division by \(b\). Under the punctured-null hypothesis the resulting lower bound for a width \(\delta=b^q\) is \(c b^{2+(1+3q)/\theta}/\log^{6/\theta}(1/b)\). This implies the stated exponents with arbitrary positive slack. At a smooth zero of order at least four the adjacent integral is \(O_b(\delta^5)\), so \(\theta>3/5\) suffices. This reasoning requires the punctured-null lower bound for the assertion about zeros. It does not rule out quadratic zeros by itself.

## Counterchecks

I ran python3 -B work/gap-only/short_audit.py, SHA-256 5ae2afef50ad6fa10b273a9192fcfd411c85fb9e34df6d3cd95a1a8ebfca415e. It evaluates 24 rational commutator and integrated pairing tests on the differential example \(H=x,S=x^2,C=\partial_x x\partial_x,Z=x^2\partial_x+x\). Every test fails if the second-derivative term is dropped. A separate numerical heat-integral test at \(m=1\), after multiplication by \(4\pi^2r^4\), gives values from \(-29.16729\) at \(r=0.5\) to \(-31.9999931\) at \(r=0.001\). These finite checks test signs and scaling. The analytic argument above supplies the limit.
