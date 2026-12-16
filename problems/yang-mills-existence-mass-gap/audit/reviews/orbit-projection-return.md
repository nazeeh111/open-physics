# Conditional projection after group heat

I verified work/trace-resume/orbit-heat-plan.md SHA-256 db7f3542805672a05027580b712a8ab4e08c82201d79a2bceed8aabc8c43d2f1 in Stack+ packet cdd05554b36aced5c3369da174f9ed5d63d1339e6d2e4e5285132bd341a857af. The use of the observed slab projection and the pressure consequence pass. My review concerns the last section and its quantitative input from the proposed information bounds, not an independent audit of the entire free-box comparison.

Let $g=G_{s,Y_s}-f_s(Y_s)$ and $e_*$ be the predictor using both raw slab ends and the source, centered by $f_s(Y_s)$. Conditioned on those ends, the internal slab, its independent gauge rotations and its independent product heat record $Y$ are independent of the remote slice. The source $Y_s$ uses fresh Gaussian noise independent of all this information and $R$. Thus $\Pi e_*=\mathbb E[R\mid Y_s,Y]-f_s(Y_s)$ under projection onto $(Y_s,Y)$. The Gaussian identity gives $\|\Pi e_*\|^2=2I(R;Y)$ in the direct integral over source precisions. The conditional predictor of $G$ at fixed source and heat observation is given by the quotient of heat convolutions with the tilted slab marginal. Independent gauge averaging has no effect here because the tilted slab marginal and $G$ are invariant under all slab gauges.

The total integrated variance of the centered predictor is $\|g\|^2$, and its heat-time counterpart is $\|\Pi g\|^2$. Their difference equals the integrated Dirichlet energy by differentiating the heat quotient, so the left side is $\|(1-\Pi)g\|^2$. Put $I=I(R;Y)$. The lower bound follows from
\[
 2H\le \sqrt{2H}\sqrt{2I}+\|(1-\Pi)g\|\sqrt{2(H+2D)}.
\]
The same calculation permits a slightly stronger bound. With $x=\|(1-\Pi)g\|/\sqrt2$, Cauchy on the two orthogonal projections gives
\[
 H\le\sqrt{(H-x^2)I}+x\sqrt{H+2D-I}.
\]
It implies
\[
 x\ge\frac{(H\sqrt{H+2D-I}-\sqrt{2DHI})_+}{H+2D}
\]
when the denominator is positive. For the stated consequence the simpler original bound suffices and is monotone in $H$ when $I,D$ are held fixed.

At the proposed heat time, $a^8=h^4\beta^{2+1/200}$. With $q=\lfloor\beta^{1/100}\rfloor$ the claimed upper bound on $I(R;Y)$ is $O_{P,T}(\beta^{-1/200}(\log\beta)^2)$, tending to zero. The lower bound on full orbit information grows like $\beta^{1/200}$ at a fixed positive fraction of time layers. These two statements are compatible. The full orbit upper bound cannot give the asserted vanishing at that choice of time. Also
\[
 \beta h^2\int_0^{\tau_h}\beta^{1/400}e^{2\lambda\tau}\,d\tau
 \le (2\lambda)^{-1},
\]
with exactly cancelling powers. Thus a constant bound on the proposed integrated growth gives the stated temperature recursion, provided the uniformity includes fixed physical slab lengths at all larger time periods. For an exponential iteration choose a fixed physical subtraction, with a common extraction and the very same bare coupling at the two lengths. Replacing the prefactor by a little-oh at fixed length would force vanishing at that time if the shorter pressure is bounded. No such growth bound is proved by the information theorem.

The uniform terminal comparison in gauge-heat-plan.md concerns arbitrary priors via gauge averaging. It does not give the Wilson-specific additional power of $\beta$ or the separation between $I(U;Y)$ and $I(R;Y)$ found in this plan.

Independent controls in work/dynamics-resume/projection_patch_audit.py, SHA-256 6d3c0f228e2fe6abb9df77f66deaa7fbe00ec09228738f4545abd45dffa1ace9, test 346 rational discriminant identities after squaring the two-projection inequality. Tests with other names there refer to a separate cover comparison.

## Refined pressure entropy estimate

I verified orbit-heat-upgrade.md SHA-256 b27bd44f50075d382faa76f27c42790e622820eda461babfb438a7fa338d7d1f in Stack+ packet 77c872d2d222aa2b1ad7175070a0d3aa293a1f120a759a4376343aca0f755a30. The final manuscript orbit-heat.tex SHA-256 b98f14561c434eaf7ab1c792401ec8b7a56bc824b06a40b42d490848fe811286 in packet 306094540a771e346e208fcbfd9b07885984624d6d930fcf39037c5679cf1b01 also verifies. My pressure input check used the pinned copy work/active/replay-cp4/paper/pressure-correction.tex SHA-256 2fe58c6f156487d0ddf95903b7288964995e0a625eed24b52cc52e4e791edd75. I used its proved statements on the box and chart, including the bound on the upper side of the variational formula before optimizing the pressure coefficient. I did not independently reprove the full pressure expansion.

The good-box estimate there bounds the normalized contribution by $\log Z_{\rm lin}-D_0/2+Cb/\beta$. The entropy $D_0$ is an average over the conditioning data and the Gaussian curl subspace is fixed before those data are sampled. The marginalized chart on a good box therefore has relative entropy at most $D_0$ by convexity. Including the independent Gaussian replacement on a bad box gives the stated $p_B D_0$ by a second application of convexity. The mixed density entropy error on removing the bad event is only the entropy of its indicator. The deterministic omitted subcomplex costs a fraction $O((s/(h_{\rm top}\eta))^3)=O(\beta^{-69/64})$. The incomplete box boundaries cost $O(\beta^{-3/2})$ under the stronger minimum-period restriction. Both are small enough, even allowing the Gaussian pressure logarithm in the latter term.

The entropy chain rule at the initial projection leaves the total correlation of the disjoint fields and the remainder, with positive coefficient. It is important to retain this quantity before discarding the boxes meeting the remote slice. Grouping the omitted boxes with the remainder gives a marginal determining $R$. Data processing then gives the claimed conditional entropy bound by the retained total correlation and marginal Gaussian entropies. The prior on a retained box need not satisfy a uniform estimate conditional on $R$. The chart moment and perturbation bounds in the cited source are sufficient for the subsequent curl comparison. The bound with $p=48$ for the event at the chart-tail threshold must use the actual threshold specified in the final manuscript, not a larger target power from a preliminary note.

The source projection and its integrated energy in the final section agree with the previous verification. At the refined time $\tau_h$, $\exp(-4\lambda\tau_h)=h^4\beta^3/(\log\beta)^2$. Hence the remote bound gives $O_{P,T}(1/\log\beta)$ and the full-orbit lower bound gives order $\beta/(\log\beta)^2$ at a positive slab fraction. The factor $(\sqrt\beta/\log\beta)\exp(2\lambda\tau_h)$ equals $h^{-2}/\beta$. Its cancellation with the initial bound gives $8A D/(\lambda(hL)^2)$, and comparison with the factor two on the lower side gives $4A/(\lambda t_0^2)$ in the limit-point inequality. The shorter period is rounded up, so its logarithmic trace is bounded above by the floor-rounded one at the same physical time. This makes the iteration at a fixed physical time decrement valid. The final conditional consequence uses no retuning of couplings and no assumption about the infinite-volume Perron state.
