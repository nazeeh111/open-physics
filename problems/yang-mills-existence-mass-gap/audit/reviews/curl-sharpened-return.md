# Sharpened curl test and extremal measure

Workspace-root packet 34ba4475465c0536a602b90d644303cbe14e7783156d1c10c51587630da72c77 verified current. I compared curl-weight.tex SHA-256 88fc66d9e44db9fd3d240f0083685a7d3169ac37836eb295940c6ca70023fa43 with curl-weight.v1 SHA-256 e162e18fb518c5feecfbd5b48f4bed90cd8e6026dcbc261c94719d957ef1b8ae.

**Decision.** The changes pass. Section 2 now explicitly assumes index symmetry, addressing my substantive concern. The orbital derivative acting on the linear rotation coefficient accounts for the derivative index of the curl. The earlier report curl-combined-return.md continues to apply to the unchanged arguments.

## Extremal measure

The two beta bounds and logarithmic integral are exactly $1/2772$, $8/693$ and $2/3465$ with the respective powers in the manuscript. With $v=B\sqrt u$ the below-window contribution stays bounded. Its ratio to the logarithm vanishes. The limiting coefficient is $4\pi^2\gamma(1/2)(3465/2)=3465\pi^2\gamma$.

For the optimality example write $d\mu(y)$ as the image of $\sigma^{-3}d\rho_2$. The inverse-square bound becomes $\int e^{-y}d\mu(y)<\infty$. Each added atom costs exactly $1/t_j$ there. For the unmodified constant density the integrand in the variable $z=e^{t-y}$ has upper endpoint $e^t$ and a nondecreasing kernel cutoff $e^{t/2}$ in $x$, so monotone convergence gives the stated limiting integral. At $z=e^{t-t_j}$ the interval from $2M$ to $3M$ lies below that cutoff for $t,t_j\ge2\log3$, with $M=\max(1,\sqrt z)$. There $x^2-z\ge3M^2$ and $1+x\le4M$. Thus one can take $c_1=3^{5/2}4^{-12}$.

For $t\le t_j$ the loss from deleting density $C$ is at most $C e^{2t-t_j}/(5544t_j^2)$. The added atom provides $c_1 e^{2t-t_j}/t_j$. For $t\ge t_j$ the loss is at most $(8C/693)e^{t_j-t}$ and the atom provides $c_1 e^{2t_j-t}/t_j$. Both comparisons hold simultaneously for all large enough initial $t_1$. The sums at fixed $t$ converge since $W(z)\le z^2/2772$ and $\int e^{-2y}d\mu<\infty$. Earlier additions and deletions have size $o(t_j)$ by the stated recursion. At the cutoff $t_j-1$ the new atom is excluded, giving the required upper limit along this sequence. This optimality is among the indicated positive measures only.


## Abel cutoff and profiles

The new cutoff $a_R R=\log^2(R/t_0)$ tends to infinity faster than $\log R$. The exact incomplete gamma integral of $t^9(1+a_R t)e^{-a_R t}$ beyond $R$ is $R^{10}e^{-a_R R}$ times a polynomial in $(a_R R)^{-1}$ with finite constant term. This permits the full logarithmic coefficient. On $6\le(a+E)t\le8$ and with the chosen $B$, the time range is above $t_0$ and $t|p|\le8$. The spatial real part is at least $\cos 1>1/2$ and the temporal product including the Abel factor is at least $e^{-10}$. Integrating the resulting $t^{11}/4$ bound yields $e^{-10}(8^{12}-6^{12})/48$, approximately $62938.20108$.

Run python3 -B work/dynamics-resume/curl_extremal_audit.py, SHA-256 ad6feb7f582a7ce8b2277347f9566832bebde43a009f6af5ea1f3300674ddcaf. The controls check the compensation inequalities, including the failure of the simple estimate when deletion starts earlier than half the log position, the truncation interval, the smooth-profile coefficient and the accelerated tail.
