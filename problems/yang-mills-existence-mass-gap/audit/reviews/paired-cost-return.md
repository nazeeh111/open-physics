# Paired prediction and simultaneous Gaussian cuts

Verified the workspace Stack+ packets 426440e9a568235231189dfdefb25d8d51d46e8fe87beb6605356670380074d4 for work/channel14/paired.md at SHA-256 6864b1e3cf9b38f082fdde26c2a33e62cbf7c027804f1552e7292a5b1c5f8e9f and 60a1c372fa0f48aa7d3c54342dcbee1cfbea13cb37c1bdb2f122882f47c5ee78 for chain.md at SHA-256 be50ac2e51152de991e59e03e904bc2b6421b0a3af2bf7f00c667efe45462175. The conditional square identities, chain covariance estimate, sharpness and numerical scaling pass. The upper bound needed for the selected hierarchy remains open. My check of the physical use is conditional on the stated matching and word-space hypotheses.

## Posterior squares

Take the Brownian noise independent of the whole signal and test family. Conditional expectations use the observation filtration, for which the single observation at the current precision is sufficient. Bounded $X$ and a bounded test make every stochastic product below integrable. Truncation and the square-integrable martingale isometry extend the identities to tests of finite second moment. Writing $p,C,u,J$ as in the plan, the drift of $J^* C J$ is $u^* C J+J^* C u-J^* C^2J$. At the endpoint its expected trace is $\|Z\|^2$. The drift of $J^* p$ is $u^*p-J^* C p$ and its endpoint pairing is $\int E\, u_s:p_b\,ds=\int E\|u_s\|^2ds=A$. Consequently $\|R\|^2+\|Z\|^2=A$, and both pairings in the plan equal $A$. Using $\|p\|^2=1-\eta$ gives the first two squares. The remaining completion follows directly from
\[
 \frac{\|w\|^2}{v}+\frac{\|u\|^2}{\eta}
     -\frac{\|w+u\|^2}{v+\eta}
    =\frac{\|\eta w-vu\|^2}{\eta v(v+\eta)}.
\]
The integrated third term uses $v'=-E\|p_s\|^2$ and contributes $-\log\eta$ before subtraction. If $v=0$ at an interior precision the terminal predictor is a function of the earlier observation. The conditional law of the terminal data has an everywhere positive density, so the predictor is constant. The derivative of its smooth terminal version also vanishes. This gives $p=u=0$ and the zero convention.

For conditionally independent unit centered tests $f,g$ of correlation $r$, the normalized sum has terminal variance defect $(1-r)/(1+r)-E|E_b(f-g)|^2/[2(1+r)]$. At a symmetric pair of identically tested endpoints, the centered sum normalizes the raw covariance by $\sqrt{2/(1+r)}$ relative to the first endpoint. In that case $w$ is the same factor times $2\operatorname{Cov}_s(B,f(A))$, while $v$ is the squared factor times the conditional variance of its terminal prediction. This gives exactly $4Q_f$ under the stationary convention.

## The walls and the precision matrix

At a cut in the original temporal orientation the observed sum is $A+g\cdot B$. At precision $\beta$ the kinetic coupling cancels and the only new factors are $\exp\langle y,A\rangle$ and $\exp\langle y,g\cdot B\rangle$, up to constants. The advancing gauge $g$ occurs nowhere else once those plaquettes have been removed. Attach it to the second region or integrate it there. This proves independence also for adjacent cuts and avoids any holonomy assumption on the full torus. A reverse orientation uses $g^{-1}$ and Haar invariance. The conditional projection defining the wall signal must use the two-sided selected law throughout.

The tower in the conditional norm section of the project source wall-prediction.tex gives $E\,U_i U_j$ in the scalar case, or the expected inner product in the vector case, equal to the stated nonuniform exponential kernel. Its inverse form follows by expanding $x_0^2+\sum_i(x_{i+1}-r_i x_i)^2/(1-r_i^2)$ where $r_i=e^{-\Delta_i}$. Evaluation on the constant vector and completing squares on the difference terms against the alternating endpoint weights give $e^T K e\ge K_{\rm len}^2/(1+L)$ and $h^T K h\le L$. Here $K_{\rm len}$ denotes the number of cuts and the other $K$ is the covariance matrix. Conditional independence makes the posterior diagonal variance matrix bounded by $K$ in positive order. Its values on $e,h$ coincide, which proves $\eta\le L(1+L)/K_{\rm len}^2$. Concavity of the hyperbolic tangent gives the remaining inversion. Coincident log levels are allowed by continuity of the final quadratic inequalities.

## Uniform Gaussian sharpness

For an equal-step scalar chain with $K$ cuts, correlation $r$, and $u=(1-r)/(1+r)$, let $M$ be the neighbor-sum matrix and $\Gamma_{ij}=r^{|i-j|}$. Then $X=M A$, $S=M\Gamma M^*$ and $F=c^* X$ where $c$ is the constant vector normalized by $c^*S c=1$. At $b=r/(1-r^2)$ the posterior precision of the original sites is $\Gamma^{-1}+bM^*M$. It is diagonal, with inverse diagonal $1-r$ on the endpoints and $u$ in the interior. In particular the interior variance is $u$, not $u^2$.

The conditional covariance of $X$ is $C_s=S(I+sS)^{-1}$. Write $D_s=C_s-C_b$. The integrand of $Q$ is $c^*D_s^2 c/(c^*D_s c)$. The eigenvalues of $S$ are bounded by $t=4/u$ by row sums. Each eigenvalue function $x/(1+sx)-x/(1+bx)$ is increasing for $0\le s\le b$. Hence
\[
 Q\le \int_0^b \left(\frac{t}{1+st}-\frac{t}{1+bt}\right)\,ds
    =g((1+bt)^{-1})=g(u^2).
\]
Likewise $C_b\ge u^2 S$, so $u^2\le\eta\le u^2+u/K$. Thus
\[
     0\le g(u^2)-Q\le \log(1+1/(K u)).
\]
This proves the sharp coefficient also when the spacing changes with $K$ and $Ku\to\infty$. It requires no convergence of a spectral distribution. Gaussian variables here are a separate calibration with finite moments and explicit conditional formulas.

## Scaling and obstruction

For one cut, if $\delta=g^{-1}(Q)$ then $\lambda(Q)=4\operatorname{atanh}\delta$. Its derivative on $Q>0$ equals $-4\delta/[(1-\delta)^2(1+\delta)]$ and is increasing, so Jensen applies to a mean cost. The relation $\delta=\exp(\delta-1-Q)$ gives the stated lower bound on the summed cost. The normalization in the original wall proof involves the squared incoming norm with bound $\exp(4n\rho)$, so the comparison there needs the strict $4\rho$ margin. For the new joint chain the same exponential relation gives $S\ge 2K\sqrt{\delta}-1$. With $K=nd/\varepsilon$, the indicated bound on $Q-2\log(2/(\varepsilon E_*))$ gives $S\ge nd E_*-1$ in the required order. The support test uses the lower edge of the open modulus band, under the separately required same-character matching and totality.

An unweighted expectation of the posterior covariance drop does not suffice. Take $F=X=\pm1$ with equal probabilities. The sign estimator has squared risk at most $4e^{-b/2}$, hence $Q\ge b/2-1-\log4$. In contrast $\int_0^b E(C_s-E_s C_b)ds\le \int_0^b E C_s ds=2I(X;Y_b)\le2\log 2$. This isolates the conditional weighting in the proposed majorant. This scalar obstruction does not describe the Wilson posterior.

Run python3 -IB work/trace-resume/paired_cost_check.py, SHA-256 e914d32021426f8646ff67adcef838a2286f3cbfd682eadaa4b76ecd1ddfb733. It checks 60 rational precision matrices, catches 198 incorrect squared interior variances and tests 82 scalar obstructions.
