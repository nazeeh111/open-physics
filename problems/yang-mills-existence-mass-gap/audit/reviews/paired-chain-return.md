# Selected two-wall packets, Gaussian sums and diagonal comparison

I verified the workspace-root Stack+ packets 426440e9a568235231189dfdefb25d8d51d46e8fe87beb6605356670380074d4 for work/channel14/paired.md SHA-256 6864b1e3cf9b38f082fdde26c2a33e62cbf7c027804f1552e7292a5b1c5f8e9f, and 60a1c372fa0f48aa7d3c54342dcbee1cfbea13cb37c1bdb2f122882f47c5ee78 for work/channel14/chain.md SHA-256 be50ac2e51152de991e59e03e904bc2b6421b0a3af2bf7f00c667efe45462175. I compared the wall and multiplier assumptions with work/active/replay-cp4/paper/wall-prediction.tex SHA-256 d3498c2b0c97684e9938858b8ac88b91cfa54d3866066b8a40dd624da04c6032, in particular its Sections 3 through 7. The finite conditional comparison and the proposed use of the same-phase bounded-energy assumptions pass. No lower bound on the Wilson norm loss or independent reconstruction is established here.

## Conditional laws on the tilted torus

On both swept strips orient each cut from its outer wall toward the interior. Use the inverse advancing bond in the strip with reversed time orientation. Denote by $A$ the outer spatial links and by $B$ the inner spatial links transported to the outer frame with that cut's advancing array. The kinetic weight is proportional to $\exp(\beta\langle A,B\rangle)$. For any positive reciprocal coefficients $t,t^{-1}$ on the two spatial arrays the quadratic term of the Gaussian likelihood with signal $tA+t^{-1}B$ at precision $\beta$ cancels this interaction. The other quadratic terms are constant. At fixed terminal data the two remaining linear factors split.

One can avoid a temporal gauge change. Assign each cut's advancing array to the inner endpoint's component. In a temporal direction with no repeated time bonds, every plaquette containing a given advancing link lies in its own one-step family. Thus after cancellation this link appears only in the transported inner factor. The remaining interactions and the two separate selectors lie within components of the complement of the cuts. For a chain of cuts this remains true when successive cuts are adjacent. A single spatial slice can be the inner boundary of one and the outer boundary of the next, with no identified advancing variables. The central and outer arcs must remain disjoint and have positive lengths. Given all terminal data the remaining density is a product over these components. The distinct two-wall variables use disjoint groups of components, proving their conditional independence. This reasoning uses the order of the strips and does not require a choice of temporal holonomy around the torus.

The finite selectors can vanish. The full tilted measure need not be equivalent to product Haar on all coordinates. Its marginal on any swept wall list is equivalent to product Haar, since all selector arguments avoid those coordinates, their product has positive integral, and the Wilson weight at fixed parameters has positive lower and finite upper bounds. Thus equality of two functions on distinct walls almost surely would force each constant. The Markov projection $B_s=\mathbb E[B_t\mid\mathcal W_s]$ for $s<t$ survives subtracting the tilted finite expectation of the packet. It uses the two bounding slices and the separation from the inner packet. Nestedness of the two-wall sigma-fields is unnecessary. For $b_0>0$ the normalized distinct correlations $b_s/b_t$ are strictly between zero and one. Independently, any fixed terminal Gaussian posterior has a strictly positive density relative to the prior, so a nonconstant normalized test has positive residual variance.

## Scalar coefficients

For a bounded signal, the conditional moments under a terminal Gaussian observation equal those under its full path by sufficiency. Writing process norms in the stated measure, the product rule for $J_s^*p_s$ gives $\langle u-CJ,p\rangle=A$ by terminal conditioning, and the rule for $\operatorname{tr}(J_s^* C_s J_s)$ gives $\|u-CJ\|^2+\|Z\|^2=A$. The identity for $\langle Z,F-m_b\rangle$ uses the same terminal conditioning. Expanding the two residual squares gives $\eta(1-\eta)-A$. Since $v+\eta$ is the remaining full variance, integration of $-v'/(v+\eta)$ gives $-\log\eta$. Completing the square in $w=p-u$ gives precisely the proposed excess over $g(\eta)$, including the factor $1/\eta$ multiplying the first two squares. If $v(s)=0$ for some $s<b$, the terminal conditional mean equals a past-measurable quantity. The conditional law of the terminal point given the past has strictly positive density everywhere. The mean must be constant, giving $v\equiv0$ and vanishing conditional covariance at every time. This justifies the degenerate convention.

For two centered unit tests with scalar correlation $r$, terminal conditional independence gives
\[
 \mathbb E\left\|\mathbb E_b(f+g)\right\|^2
 =4r+\mathbb E\left\|\mathbb E_b(f-g)\right\|^2 .
\]
Division by $2(1+r)$ yields the stated $\eta$ and the inequality with $G(r)$. With $\delta=g^{-1}$, $\lambda(q)=4\operatorname{arctanh}\delta(q)$, one has
\[
 \delta'=-\frac{\delta}{1-\delta},\quad
 \lambda'=-\frac{4\delta}{(1-\delta)^2(1+\delta)},\quad
 \lambda''=\frac{4\delta(1+\delta+2\delta^2)}{(1-\delta)^4(1+\delta)^2}.
\]
Consequently Jensen is valid. The inequality $\lambda(q)\ge 4\exp(-q-1)$ follows from $\delta=\exp(\delta-q-1)$. The total loss in the paired comparison is $-2\log(b_0/b_{m_n})$. With the multiplier $\chi_0(\theta)e^{2n|\theta|}$ the incoming squared norm costs at most $e^{4n\rho}\|A\|_2^2$ after the stated limits. Thus $4\rho$ is the correct comparison rate per $n$. For a step of physical length $d$ and count asymptotic to $na/d$, the paired threshold is $g(\tanh(dp_1))$. For fine steps a fixed positive margin in the proposed bound on the mean $Q$ gives a factor $e^c$ over the critical rate. All arguments use dimensionless products of spatial momentum and a physical length.

## Full chain and an exact finite optimum

Write $n$ for the number of adjacent gaps in this paragraph, $K$ for the covariance matrix and $\Delta_i=\log(b_{i+1}/b_i)>0$. With $u_i=\tanh(\Delta_i/2)$ the inverse energy in the draft is obtained by expanding $x_0^2+\sum_i(x_{i+1}-r_i x_i)^2/(1-r_i^2)$, $r_i=e^{-\Delta_i}$. It gives the two bounds with trapezoidal and alternating trapezoidal weights, including the factor $1+L$ with $L=\sum u_i$. In particular $2h\cdot x=\sum_i(-1)^i(x_i-x_{i+1})$ for alternating half endpoint weights. The sign and orientation are correct. The conditional variances make a diagonal matrix $D$ with $D\le K$ by total covariance.

Here is a strengthening of the finite comparison. Write $K^{-1}=A-B$ with $A$ diagonal positive and $B$ nonnegative, positive exactly at adjacent pairs. Let $P$ be the alternating diagonal sign matrix. Choose a strictly positive vector $v$ with $Bv=\rho Av$ at the largest eigenvalue of $A^{-1/2}BA^{-1/2}$. This is possible by irreducibility and $0<\rho<1$ by positive definiteness. For $x=Av$ one has $Kx=v/(1-\rho)$ and $KPx=Pv/(1+\rho)$. Thus
\[
 \eta=\frac{x^\mathsf{T}Dx}{x^\mathsf{T}Kx}
 \le\frac{(Px)^\mathsf{T}K(Px)}{x^\mathsf{T}Kx}
 =\frac{1-\rho}{1+\rho}.
\]
This ratio is minimal over nonzero $x$ for the sign-flip comparison by diagonalizing $A^{-1/2}BA^{-1/2}$ and using $PBP=-B$. Testing the Rayleigh quotient with the constant vector in the generalized coordinates gives
\[
 \frac{1-\rho}{1+\rho}
 \le\frac{\mathbf1^\mathsf{T}(A-B)\mathbf1}{\mathbf1^\mathsf{T}(A+B)\mathbf1}
 =\frac{1+\sum_i u_i}{1+\sum_i 1/u_i}
 \le\frac{L(1+L)}{n^2+L}.
\]
The same penultimate bound follows with the explicit weights $P K^{-1}P\mathbf1$ by Cauchy--Schwarz. Thus the original estimate follows with slack.

There is equality in the exact finite criterion within the larger Gaussian class. For a scalar normal chain of covariance $K$, use one row of observations per adjacent pair, acting by
\[
 \sqrt{B_{ij}}\left(\sqrt{v_j/v_i}\,X_i+\sqrt{v_i/v_j}\,X_j\right),
\]
with terminal precision one. The row Gram on the chain is $\rho A+B$. The terminal posterior precision is $(1+\rho)A$, giving independent components. At arbitrary $s$ the posterior covariance maps $x$ to $v/(1-\rho+2s\rho)$. After normalizing the scalar sum its $p_s$ has fixed direction and squared norm
$2\rho(1-\rho)/(1-\rho+2s\rho)^2$. With $u_s=p_1$ deterministic, the integrand reduces to $2\rho[(1-\rho+2s\rho)^{-1}-(1+\rho)^{-1}]$. Integration gives exactly $g((1-\rho)/(1+\rho))$.

With fixed $r$ and the original symmetric sum channel of precision $\beta=r/(1-r^2)$, the terminal posterior variances are $1-r$ at the endpoints and $u=(1-r)/(1+r)$ in the interior. If $M$ denotes adjacent sums and $e$ the trapezoidal vector, then
\[
    (K^{-1}+sM^\mathsf{T}M)^{-1}e=
             e/(u+4s)+O_{\ell^2}(1)
\]
uniformly on $[0,\beta]$. The error before applying the inverse is supported within one vertex of the two ends and the inverse norm is at most $1/u$ by the row bound on $K$. In particular $e^\mathsf{T}Ke\sim n/u$. Conditional variances and their derivatives converge to the scalar formulas with denominators $u+4s$. Near the endpoint the squared mean difference of the scores is $O((\beta-s)^2)$ and the remaining variance $v$ is at least $c(\beta-s)$ by uniform positivity of the squared score norm for all large $n$. The limiting integrand is $4[(u+4s)^{-1}-u]$, giving $Q\to g(u^2)$.

## Phase and detector

For the tilted comparison, first choose each fixed $n,j$ and each finite list of marks with uniform support buffers on that list. Select the remote cylinder and reflected copy at fixed errors relative to positive normalizing mean, choose the sufficiently large period and then the sufficiently fine mesh, taking limits in the corresponding order. The conditional reflection square at the zeroth pair of walls is the selected Gram norm because the separate kernels use disjoint auxiliary randomness. Centering removes only the squared finite mean. That mean vanishes after selection and polynomial approximation by spatial invariance and the zero-mode multiplier. No finite tilted torus translation symmetry is needed. The incoming norm uses conditional Jensen and the same moment convergence. Take polynomial degree and family truncation to infinity at fixed $n$ before the large-$n$ limit.

For the unamplified dense chain, each summand of the squared packet norm is nonnegative. If the weighted norm has an upper bound on its lower root by $e^{-dE_*}$, a nonzero component of the spectral measure in the open band below $E_*$ would give a positive restriction below some smaller energy. Its weighted summand contradicts this root bound. The countable dense cylinders must include the buffered increments on each sufficiently fine level in the sense of approximation in ordinary $L^2$. This suffices by contraction of the reflection map. The stabilized filtered word is an absolutely convergent sum on the chosen cap, where the inverse heat factors are individually bounded and commute with the forbidden projection. Projected physical matching suffices as long as the same phase and grid are used. The cone ensures absence of spatial aliases at $d\Lambda<\pi$. At any invariant mass below $\sqrt{E_*^2-p_0^2}$, a nonzero timelike or null point can be moved by Lorentz covariance to the open band below $E_*$. This uses the lower radius, in contrast to the amplified radial filter. A simple vacuum and nonzero complement are separate necessities for the finite positive threshold. The actual Wilson estimate and the stated matching hypotheses remain separate inputs.

## Finite controls

Run python3 -IB work/dynamics-resume/paired_chain_audit.py, SHA-256 0f7aad65df97a3a7b8d448459b7609de016787376faf0e23858de8e949532943. It checks 78 rational Ornstein--Uhlenbeck covariance chains, 39 numerical scalar equality integrals and six adjacent-cut sign systems with six wrong residual couplings rejected. One isolated sign link could not detect the residual because a free advancing gauge randomized it. The final test uses a square with a constrained product of the four gauge ratios.
