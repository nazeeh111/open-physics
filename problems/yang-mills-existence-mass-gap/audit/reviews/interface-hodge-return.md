# Sharp interface normalization, matching path and sign separation

I verified root Stack+ 78176ebd2d2211eed363c7fc434bec4f9877580648c799a57de3274ad9a8f3ff against work/channel14/sharp-interface.md SHA-256 0dc8556cdcbbae0e926414cdbc4df5952746a799d470cffa0360a8220b859ac5. The sharp action and determinant coefficients and the §5 gluing argument pass under the stated pressure, mark and good-slice estimates. There is one arithmetic correction to §1.

## Size correction

The assertion \(v_*M/R^3\ge N/\sqrt\beta\) in §1 fails once \(R>(\log(2\beta))^5\) in the extended range. The actual equality is \(v_*M/R^3=ND\) with \(D=L^5/(\sqrt\beta\min(R,\beta^{1/6}))\). Hence \(ND\ge N L^5/\beta^{2/3}\), sufficient for the logarithmic losses in the near-eigenfunction projection since \(H\ge C\beta\). The repeated-cylinder proof absorbs its incident-component count because \(v_*s\ge R L^5\), and \(N L^{10}=o(Ms)\) under the displayed range. In later uses of the stronger pressure hypothesis the projection can simply use a larger D when convenient, provided \(R^4D=o(1)\).

## Action and determinants

For the face expressed in the reference frame as \(\exp X\exp X' D\exp(-Y')\exp(-Y)\), write \(F=D-I\) and \(A=X+X'-Y'-Y\). On a sign-symmetric coordinate law supported in a ball of radius \(\eta\), the linear term is \(A+O(|F|\eta)\), the quadratic term is \(O(\eta^2)\), and the mean odd terms vanish. Squaring gives
\[
 \mathbb E|U_p-I|^2
 \le |F|^2+\mathbb E|A|^2+C(|F|\eta^2+\eta^4)
 \le (1+e)|F|^2+\mathbb E|A|^2+C_e\eta^4 .
\]
The \(A\) coefficient stays one even on self-loops or doubled periods. The expected divergence and curl squares with the independent direction laws are bounded by the four corresponding Dirichlet Laplacians. This proves the stated sharp constant in front of \(\beta\mathcal S(B)\), since the Wilson weight is \(|U_p-I|^2/2\).

The gauge insertion contributes one pinned scalar determinant to the logarithm and the four directional Gaussians contribute \(-\tfrac32\log\det L_{n-1}-\tfrac12\log\det L_n\), before mass regularization. Schur comparison therefore leaves at least \(-\tfrac12\log\det L_{n-1}-\tfrac12\log\det L_n-Cp\). The phrase “at least” is essential to the bound. A lazy closed word with short displacement \(kR\ne0\) pays the adjoint deficit \(b-\operatorname{Tr}\operatorname{Ad}\) with coefficient \(1/j\). For \(\mathrm{SU}(q)\), the deficit is \(q^2-|\operatorname{Tr}P^k|^2\) on the sorted word. The squared difference between the sorted and actual adjoint matrices costs at most \(C A^2\mathcal S(B)\) over all admissible starts, with A the number of sorting interchanges and no multiplicity dependence on k. Use the conditioned dyadic bound of pins-spatial-return.md for the sorted-word error. It gives the factor \(C_e(L^3+\sqrt\beta L^2/R)\mathcal S(B)=o_e(\beta)\mathcal S(B)\). The sorted defect is nonnegative, so dropping the time killing and enlarging the set of starting rows gives a valid upper bound on this determinant loss.

For a fixed sign of k the coefficient \(\sum_j p_j(0,0,kR,0)/j\) equals the nonzero Fourier coefficient of \(-\log(\lambda_4/16)\) in the compact angle after integration in the three remaining angles. Factoring the polynomial at a positive mass and then decreasing that mass gives \((|k|R)^{-1}\int e^{-|k|R\omega(\lambda_3)}\). The two signs give a factor two and the R compact origins cancel the denominator R. The two determinants are averaged, so their sum adds no further factor of two. This proves the asserted \(R^{-3}W_R\). The exact integer Fourier controls in work/trace-resume/four_leaves_check.py SHA-256 86f790b57914d2eb5670cc4085b89058e5281385437f79b3fe796c687837961b verify 3,705 coefficients and reject 3,344 missing-sign substitutions.

## Endpoint path and gluing

After translating the outer endpoints by their own center seams, use the good-slice proof of coldplus-hodge-return.md with \(k=9\). The estimates on the common logarithm control the actual product bounds as well as the kinetic energy. Since \(W_R(P)\le C|P-zI|^2\) with C independent of R, the cost up to either canonical seam is \(O(NL^{10}+v_*Ms)\). Reversal of the second construction keeps all squared chords and potentials unchanged.

In the diagonal connecting segment the short links are \(\exp(y L_1/R)\) with the central factor z on the distinguished seam. Their product is \(z\exp(y L_1)\). Tangential links are identity, so all spatial plaquettes are flat. At \(y=1\), the ordered prefixes at heights \(r<R\) furnish a gauge, constant over the transverse torus, taking the configuration to the second seam configuration. One may apply this gauge simultaneously to the entire following segment, with its terminal value absorbed by gauge invariance of the projected endpoint kernel. Equivalently one may choose the temporal links at the seam between segments according to the transition gauge. No cost for a jump of the tangential frame should be added. The canonical seam matches exactly after this adjustment.

For the angle profile sampled in steps of \(1/(\sqrt\beta R)\), Cauchy gives \(\sum (\Delta y)^2\le (\sqrt\beta R)^{-1}\int (y')^2\). Multiplication by \(M\beta |L_1|^2/(2R)\) leaves \(Ms |L_1|^2/2\) times the integral. The potential sum tends to the corresponding term times \(Ms\), with error \(O_\varepsilon(M/R^3)=o(Ms)\) since the square root of the potential is uniformly Lipschitz and the paths have uniformly bounded speed. The count \(W N D=O(Ms R^4D)\) is negligible. All path lengths can be fixed independently of the endpoints by waiting at the canonical seam. On the two sign or phase sectors the normalized pairing identity then gives exactly one bridge cost. For a nontrivial character a, the phase separation is at least \(2\pi/q-\pi/(4q)\) modulo \(2\pi\) on the two translated pieces. The neutral sign argument requires the common well, as already stipulated.

## A sharper endpoint normalization

The raw Gaussian count \(4V-3N-3V-k=-2N+p\) yields a positive \(bN\log\beta+O(N+p\log\beta)\) contribution. Keep this term explicitly. A spanning tree of the spatial graph has \(N-1\) independent group integrations in the projected kinetic kernel. Integrate from its leaves, replacing each unused normalized kernel by \(C\beta^{b/2}\) and each retained tree kernel by its integral one. This gives
\[
 \sup_{x,y}P(x,y)\le e^{CN}\beta^{b(2N+1)/2},\qquad
 \int P(x,y)\,dy\le e^{CN}.
\]
The second bound uses the unprojected Markov convolution and the norm lower bound. By symmetry \(\|Py\|_\infty\le e^{CN}\beta^{b(2N+1)/4}\) for every unit y. The two \(L^1\)-mass losses therefore cancel the positive count above to \(O(N+\log\beta)\). The Dirichlet endpoint determinant loss can also be reduced to \(O(N+V/\beta)\). For each spatial frequency k it is bounded by \(C+\log^+ \min(n+1,C/|k|)\) by the hyperbolic sine formula. The nonzero two-dimensional long frequencies have uniformly integrable logarithm by dyadic counting. At the single simultaneous long zero, \(R\log(n+1)\le C N+C V/\beta\) since \(H\ge\beta^{1/4}\). This refinement alone does not remove the \(O(N)\) and smoothing terms in the sign argument. The separate cyclic entropy approach in development addresses those remaining costs.
