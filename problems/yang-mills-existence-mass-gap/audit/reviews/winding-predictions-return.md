# Winding currents and endpoint predictions

## Independent bounded review

I read Stack+ packet `866bde98623b2e3950ade1bd6873ef76cf5d7f2c2fd8df26a6bc33e446992731` with `stack+ review show` and its two file views. The packet passed integrity verification.

- W denotes `work/ym20-phase/winding-predictions.tex`, SHA-256 `5a5e98db960c55fa9bca8e2e7f9da4521cec4d3f9e8216c64a5b3d59e837e12d`.
- R denotes `open-physics/problems/yang-mills-existence-mass-gap/paper/rotating-bridges.tex`, SHA-256 `ddf72129ed224c1b43997652d687d370be0cd1efb9ea404a22a80aad80eabc18`. I checked the transfer, skeleton, displacement, filtering and phase comparison passages. The copy at the cited commit has the same digest.
- M denotes the cited `problems/yang-mills-existence-mass-gap/paper/measured-heat.tex` read from `open-physics` commit `fd7057ddc27dd5be5e161354fa854191edb8d004`. I checked the heat inequality, cyclic score and mesh transfer arguments, particularly M 676–762.

The intended separation concerns one fixed bounded observation. Its reflected correlation and the change in prediction have the rates of a gapped transfer, while even the optimized weighted polynomial cost has zero exponential rate. For Wilson fields the proposed implication runs from a common rate of prediction decay through reflected moments to a gap on a separately identified physical space.

**Decision.** I found no blocking mathematical divergence from either stated theorem. The Wilson implication is conditional. The checks below address the parts where a changed normalization, loss of an endpoint, or interchange of limits would affect that decision.

## W1. Cycle and current

**Informational.** W 243–335, 569–698. A direct computation gives a stronger check on the cycle gap. Divide $H_\ell$ by $\ell$ and write $\rho=\rho_\ell$. Reflection through $0,\ell$ splits the space into odd and even functions. After conjugation by square roots of the stationary weights the odd sector has diagonal $1+\rho$ and adjacent entries $-\sqrt\rho$ on $\ell-1$ vertices. Its eigenvalues are

$$u_j=1+\rho-2\sqrt\rho\cos(j\pi/\ell),\qquad 1\le j<\ell.$$

In the even sector factor the radial generator as the weighted gradient squared. The edge Gram matrix has the same adjacent entries, interior diagonal $1+\rho$ and end diagonals $1+2\rho,2+\rho$. With $x=(1+\rho-u)/(2\sqrt\rho)$ the tridiagonal determinant after subtracting $uI$ is

$$(\sqrt\rho)^{\ell-1}\big(2(1+\rho)-u\big)U_{\ell-1}(x).$$

This follows by expanding in the two diagonal corrections $\rho,1$ and using $U_\ell+U_{\ell-2}=2xU_{\ell-1}$. Including the radial constant mode, the full spectrum is $0$, each $\ell u_j$ twice, and $2\ell(1+\rho)$. Direct symmetric diagonalization of the full rate matrices for $\ell=128,257,512$ gave gaps $4.8300880,6.5231471,8.5065771$. Maximum absolute discrepancy over the three full spectra was below $4.8\times10^{-12}$.

I also computed the pairing in W 656–661 by conditioning on the central state and uniformizing jumps at rate $2\ell$. For each possible step $x\to y$ of increment $h$, update the first and second moments from $u(y)+h$ and $v(y)+2hu(y)+h^2$, averaging under the step probabilities including zero increments. Mix step counts with the Poisson law and evolve the observation independently by the ordinary step kernel. At $\ell=128$, $d=1$, $k=7$, the two halves give $2\pi[f_\ell(v-u^2)]=1.7957451520597738\times10^{-35}$. Direct spectral integration of W 657–660 gave $1.7957451520606173\times10^{-35}$. This checks the contribution from both halves and the factor $1/\ell$.

## W2. Weighted cost and regulator order

**Informational.** W 342–378, 443–565, 709–815. For independent spatial sites both residuals have mean zero so that the spatial normalization cancels exactly. At one site the summable tails of the mark control the error for each fixed coefficient of the finite quadratic form. Limits at fixed degree therefore precede the growing choice of cycle index.

At $d=1,k=8,m=2$ I enumerated all $2^{17}$ stationary spin blocks on $1,\ldots,17$, using the single-site conditional probabilities to build the residual Gram matrix. I compared it to the Fourier formula with 8,192 equally spaced frequencies. Entrywise discrepancies were below $1.85\times10^{-13}$ for the even update first and $3.64\times10^{-15}$ for the odd update first. The normalized minima on the central spin alone were $0.00050078937$ and $0.00006786792$. Enumerating the four-anchor prediction of the projected pair gave $1.64610171125884\times10^{-9}$, agreeing with W 460–464 to relative error below $5\times10^{-14}$.

The spin interval bound makes the limiting Gram matrix positive definite at every fixed $k$. Consequently in this example even the finite-regulator optimized values converge in the prescribed order. The formula $1/(\mathbf1^TG^{-1}\mathbf1)$ is continuous in a neighborhood of the limiting matrix. This extra observation makes no uniform assertion in $k$.

The constants in the winding argument can be chosen in compatible order. For $\mathcal D(p;A)\le1$, with $c=e^{-d}/(1+e^{-2d})$ the Lagrange sum in W 552–564 gives $\sum|p_j|\le C_d\sqrt{k}(4e/c^2)^m$. In W 608–626 the quadratic Taylor remainder in the two jump rates costs at most $e\ell\theta^2$. For $d\ge1$, choose $\theta=1/(8ed)$ and take $\ell$ large enough for $a_\ell\le1/(8d)$. The tail is at most $2\exp(-\ell/(16ed))$, yielding $\exp(-\ell/(64ed))$ after Hölder. Thus $\ell=\lceil A_d k\rceil$ with

$$A_d>64ed\left(1+\tfrac12\log(4e/c^2)\right)$$

suffices to offset coefficient growth and all polynomial losses. Jensen's additional $(\log\ell)^3$ in the negative exponent is lower order than $\sqrt\ell\log\ell$.

The duplicate-site estimate uses the free stationary block on one component. The intermediate list has density $\mathbf1_{\{x_i=x_{i+1}\}}/T(x_i,x_i)$ on the block. The fixed-degree filtered vector omits both block ends, so its end gradients vanish and its interior gradients agree with the full path. Using the full product minimum stay probability, or applying this step to the squared current with its exterior endpoints, would lose the argument. The manuscript avoids both operations.

## W3. Displacement and finite-period sign

**Low severity, optional clarification.** W 97–105, 883–942. M 683–692 requires a positive lower bound on every remaining time interval after smoothing. R 648–650 specifies the exceptional gap in $[d,2d)$. W says the complementary arc can have a different gap. This is harmless for the theorem. One can use R's convention explicitly or apply M directly to the four-anchor marginal. In the latter case the four gaps are $d,(r-2)d,d,P-rd$, all at least $d$ for large $P$ at fixed $k$. Moving either inner slice with the test $B$ fixed commutes with integrating all other slices, by composition of the unmarked kernels. This gives the two score bounds using just four variables and resolves the gap choice.

I tested the two-edge calculation on a three-state transfer with orthonormal eigenvectors parallel to $(1,1,1),(1,-1,0),(1,1,-2)$ and eigenvalues $1,0.69,0.10$. The minimum entry of $T$ is $0.005$ and that of $T^{1/2}$ is about $-0.02929$. The marked strip was $M_F=T(T\circ F)T$ with entrywise multiplication and

$$F=\begin{pmatrix}
0.2+0.3i&-0.8+0.1i&0.6i\\
0.1-0.7i&0.9&-0.3+0.4i\\
-0.1+0.6i&-0.9+0.1i&0.1-0.2i
\end{pmatrix}.$$

I summed all 81 anchor configurations at $b=3,k=5$, in units of one step. For periods $16,20,24$ the two score contributions summed to the derivative of $\operatorname{Tr}(M_F^*T^sM_F T^{P-6-s})/\operatorname{Tr}(T^P)$ within $7\times10^{-19}$. At period 16 the contributions were $-0.00121884851$ and $+0.00098540338$, while $C_5-C_6=-0.00012260238$. This verifies the need for both endpoints and shows why the sign of the drop follows only after passage to the bounded moment limit. This calculation tests transfer algebra on a finite model.

## W4. Scope of the gap claim

**Essential remaining hypotheses, explicitly acknowledged.** W 857–881, 956–1053. The bound on $\mathcal B_k$ can use an unbounded sequence specific to each fixed bounded approximation. Any positive mass on $[a,b']\subset(e^{-\kappa},1)$ gives a lower bound $(1-b')a^k\nu([a,b'])$ at every lag. Exclusion therefore applies to every common moment extraction. R 1249–1323 then needs fixed finite spatial averages as well as the individual clipped marks. The rate must be common to all of them. R 1325–1355 further uses continuity in the phase, full support, dense determining vectors, equality of physical heat moments, a simple vacuum and a nonzero complement.

For an exact Wilson check, take $\beta=0$. Product Haar law gives pressure zero, $B=0$ for interior marks at large lags and reflected correlations $|\mathbb EF|^2$ for separated copies. Any limit has only possible mass at $1$. An arbitrary positive prediction rate in this example cannot by itself supply an excited physical state. This separates the need for the physical hypotheses from the score calculation.

Establishing the Yang–Mills gap by this route would require a Wilson estimate for the conditional covariance sum in W 1010–1039 with the common rate on the same extraction, plus verification of the full matching and physical hypotheses just listed. The product calculation and the volume-dependent heat trace provide no such bound. I made no changes to either manuscript.
