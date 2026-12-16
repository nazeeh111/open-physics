# Central-slab interpolation for the finite selected packet

I verified Stack+ packet dba41486fdf3f9338c9dd9a95f011d6394f33d9d379a5da5433929fd3c6e356c at the workspace root, including work/channel14/horizon.md SHA-256 92e6dc901a3a09cefc3472e38906d5781431593817d2332878af583ea33ad480. The finite bridge comparison passes under its support, invariance and matching assumptions. The quantitative gradient lower bound remains open. A sharper full-gradient optimization follows below.

## Markov and differentiated estimates

The complementary arc attached to the two outer walls supplies an initial weight, the inner arc a terminal weight. The raw bond transition on the two swept strips is the product of the Gaussian kernels in the two appropriate frames, with the advancing gauges integrated independently. For an oppositely oriented step one uses the inverse temporal array and Haar invariance. When a bridge ends the next raw pair is read in its own frames. On each open step high-dimensional forward and backward heat factors then describe its conditional laws, as in the ground-chain proof of *Wilson transfer energies, Euclidean gradients and thermal pressure*, with the projected Perron factors replaced by the propagated endpoint weights. In particular the conditional packet predictor $f_t$ is a quotient of backward heat evolutions. All conditional separations concern the two strips together. There is no holonomy constraint on these open intervals.

At fixed system the terminal conditional functions can be taken bounded and continuous as soon as there is a buffer of unmarked steps. Gaussian splitting on each interval gives
\[
       (b_t^2)'=\beta^{-1}E|\nabla f_t|^2,\qquad
       E|\nabla F_t|^2=2\beta s_t',\quad F_t=f_t/b_t.
\]
One transfers derivatives of the forward heat density to the backward quotient by integration by parts. Bounded ratios and Gaussian tails on every compact interior interval justify the calculation. At an integer the limiting gauge frame has no effect on invariant predictors. Taking one-sided limits and summing the nonnegative integrals therefore gives the cost $2\beta S$. The projection tower gives the covariance $\exp(-|s_t-s_u|)$ for the normalized martingale along this Markov filtration. The full conditional expectation on the left side is normalized only by its deterministic norm. No derivative of that scalar in the spatial coordinates appears.

For real deterministic integrable weights $w$ set $W=\int w(t)F_t\,dt$. The stationary exponential kernel on the log interval has equilibrium measure $ds+\delta_0+\delta_S$, with potential exactly two including at both endpoints. Positivity of the kernel and Cauchy give $\operatorname{Var} W\ge 2(\int w)^2/(S+2)$ by pushing $w(t)\,dt$ forward along the log profile. Apply this coordinatewise in the covariance representation, or directly to the expected vector inner products. Centering before normalizing is needed for the variance. If a gauge family is in a nonzero spatial band under a translation-invariant torus law, the means vanish. Centering is invoked separately in a selected tilted measure.

The projected quantity $G=E[W|U]$ uses only one two-wall bond at each position, added over the strip. Its gradient is computed after Gaussian convolution; the possible derivative growth at an endpoint is at most a constant times $(t(1-t))^{-1/2}$ at fixed regulators, so smooth bounded weights pose no issue. The bridge law at each position has covariance $\beta^{-1} B$, $B(t,u)=\min(t,u)-tu$. Its $L^2$ operator norm is $1/(\beta\pi^2)$, giving the elementary loss estimate in the plan. Finite-dimensional Riemann sums on compact interior intervals prove the covariance form of Gaussian Poincaré; one then lets the endpoint cutoffs decrease to zero using the finite integrated gradient energy. The angular band is preserved by the translation-covariant unweighted kernel, conditional averaging and deterministic weights.

## Optimized weights and full gradients

On a unit fractional interval put $m(t)=\min(t,1-t)$. Suppose the test quotient has lower bound $\lambda$ with relative advancing-link weight $\eta\ge0$, and let $\mu=\lambda/\beta>0$. For zero lower bound the desired implication is immediate. Set
\[
 \mathcal M=B+\mu^{-1}(\mathbf1\otimes\mathbf1+12\eta\,m\otimes m).
\]
For each positive bounded profile $v$ symmetric about $1/2$ and bounded away from zero, apply weighted Cauchy to the adjacent spatial derivatives. The row integral is at most $\int v$, as the weights are the complementary $t,1-t$ on adjacent steps, with a missing term at the outermost or innermost layer. For advancing derivatives the simultaneous gauge action gives a norm bound $\sqrt{12}\,m(t)$ times the ambient derivative as in Lemma 2.1 of the bridge paper. Weighted Cauchy over $t$ then gives the term $12\eta\,m\int m v$. The bridge Poincaré term admits the bound $(Bv)/v$ by the pointwise two-term quadratic inequality against its nonnegative kernel. Adding these three bounds yields
\[
 \beta\operatorname{Var}W\le
    2\beta \int_0^K \frac{(\mathcal M v)(\{t\})}{v(\{t\})}
                                       w(t)^2\,ds_t .
\]
Here $\{t\}$ denotes fractional time. The only use of $\lambda$ is on the conditional observable $G$ in the designated test space. The two swept walls are incorporated by direct sums of gradient coordinates.

The coordinator's optimal spatial profile $H(t)=\sqrt{1+\mu t(1-t)}$, $v=\mu(1+\mu/4)H^{-3}$ indeed satisfies $\mathcal M v=H$ for $\eta=0$, and $w=\sqrt{v/H}$ gives integral $2\operatorname{asinh}(\sqrt\mu/2)$ per step. The following generalization handles all $\eta$. Put
\[
 T=\sqrt{1+(\mu+12\eta)/4},\quad
 D=\frac{6\eta}{T+1},\quad A=\frac\mu2+D,\quad
 c=\sqrt{(2+A)^2-4T^2}.
\]
Then $c>0$, since $2+A-2T=\mu T/[2(T+1)]$. Define
\[
 H(t)=\sqrt{1+2A m(t)+(A^2-c^2)m(t)^2},
 \qquad v(t)=c^2/H(t)^3.
\]
On each half interval $-H''=v$, and $H(0)=H(1)=1$, $H(1/2)=T$, $H'(1/2-)=D$. Thus $\int v=\mu$, $\int mv=2(T-1)-D$ and $12\eta\int mv/\mu=D$. The derivative jump of the tent function in $\mathcal M$ is exactly the needed $-2D$. Equality $\mathcal M v=H$ follows from the common second derivatives, boundary values and midpoint jump. With $w_*=\sqrt{v/H}$ extended periodically to each step,
\[
 \int_0^1 w_*=
  2\operatorname{atanh}\frac{c}{2+A}
  =2\operatorname{arcosh}\left(1+\frac{\mu}{4(T+1)}\right).
\]
Therefore $S(S+2)$ is at least $K^2$ times the square of the last integral. Its squared coefficient divided by $\mu$ tends to $2/(1+\sqrt{1+3\eta})$ as $\mu\downarrow0$. For the full gradient this is $2/3$.

For optimality within the scalar weight argument, $h_*=\sqrt{vH}$ satisfies $w_* h_*=v$, $H h_*=c$. If another real weight $w$ satisfies $w\mathcal M w\le I$ in operator order for multiplication by $w$, then
\[
 c\int_0^1 w
 =\langle wh_*,\mathcal M w_*h_*\rangle
 \le\|h_*\|_2^2
 =c\int_0^1 w_* .
\]
This uses Cauchy in the positive form of $\mathcal M$. Strict positivity of the Dirichlet Green kernel as an operator yields uniqueness for the positive maximizing sign. This optimality statement concerns the indicated weight argument only.

The resulting implication under the specified spectral convergence and joint translation hypotheses uses the lower edge of the spatial band. In taking any limsup in the gradient hypothesis, require the same choices of approximations as in the packet limits. A selected phase can be deduced from a vanishing unweighted average if the nonnegative spectral tests vary continuously with the character and the phase belongs to the support. There is no general inference from an arbitrary limiting Perron sector.

Run python3 -IB work/trace-resume/horizon_bridge_check.py at SHA-256 220983e1535af4d0c980ccfd1dc0aad0c6c8d8333a6d6a9557cff46e30bf2853. It checks 120 equilibrium potential inequalities and 35 numerical weight profiles across both relative metrics, including independent quadrature of both integrals.
