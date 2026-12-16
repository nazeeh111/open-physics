# Independent review of entropy transport at real Wilson couplings

I verified Stack+ packet 0bfa16e54b033ed68856336d2691b9015e1d2b9fd1ad717bd7a194cebde23956 with --current, obtained an empty stale set, and compared all six working SHA-256 digests with the manifest. Line references below use the pinned real-coupling.tex, SHA-256 cbb0170a1434146d9568a68c823c760d91d2242c8a5329f949eba98f19e4cfaf. I read the pinned requirements, analyzed the proof and script, and checked the matching, tail and cooling interfaces in the cited papers. This is a bounded review.

## Verdict

The finite theorem and both conditional implications pass this review. I found no counterexample to the stated estimates. Neither required uniform Wilson bound follows from these deductions. For precision, in lines 206–207 and 248 take “unique vacuum” to mean $\ker H=\mathbb C\Omega$, equivalently uniqueness of the translation-invariant vector up to scalars with the forward-cone hypothesis. Uniqueness only among Lorentz-invariant vectors would not exclude a nontrivial zero-momentum Lorentz representation.

## Checks of the proof

1. **Transfer and multiplicities, lines 52–115.** The normalized convolution is both positivity preserving and a positive semidefinite operator. The former follows from its kernel. The latter follows from the tensor-character expansion, including when the representation is reducible. Gauge projection commutes with it. Congruence by a bounded invertible multiplier gives $e^{-|h|\|V\|}\lambda_i(b)\le\lambda_i(b+h)\le e^{|h|\|V\|}\lambda_i(b)$ by the singular-value ideal property in both directions. Each isolated nonzero cluster is finite. At a simultaneous differentiability point the subsequence argument for orthonormal frames gives the required diagonal entries of $V$ even if ordered labels meet. The countable union of exceptional sets is null. At $\beta=0$ the whole path is trivial. For fixed $r$, summability of $\lambda_i^r$ and uniform logarithmic Lipschitz constants justify the differentiation. In the eigenbasis the midpoint numerator is $\sum_{ij}(\lambda_i\lambda_j)^{r/2}|(V-\bar v)_{ij}|^2$. Keeping only the diagonal gives the asserted speed bound. No derivative of an eigenvector is needed.
2. **Schedule, lines 117–139.** For $t=8m$ the shifts are $4m,4m+2,\dots,6m-2$. The largest period reached is $8m-4$. One interval of length $\Lambda/m$ in the integrated norm contributes at most $t\Lambda^2/(4m^2)$ to the sum over shifts of squared distances. Summing over $m$ intervals and dividing by the $m$ shifts gives exactly $16\Lambda^2/t$. The continuous length function permits the partition even with flat pieces.
3. **Entropy, lines 141–168.** The conjugacy relation is $1/(2\alpha)+1/(2\gamma)=1$. The squared distances satisfy $d_i^2\le1/4$. Since $-\log(1-d_i^2/2)\le d_i^2$, the loss is at most $4t\,d_i^2$. With $F=\log\operatorname{Tr}T_b^s$, the difference of $F(s)/s$ at $r$ and $ur$ divided by the difference of their reciprocal arguments is the weighted average of $S_b$ claimed in the text. All $s$ here exceed 2 and the Hilbert–Schmidt bound controls the extra logarithms under differentiation. For consecutive periods $r,r+2$ the required comparison is $r\le2t-1$, satisfied with room. The boundary comparisons reduce to $6z\ge2t+1$ and $2r_{m-1}\le2t-1$. Monotonicity therefore permits telescoping at the intervening common couplings, with total loss at most $64\Lambda^2$.
4. **Reference entropy and covariance, lines 170–199 and 254–270.** The local quadratic lower bound for $w$ uses injectivity of the differential of the faithful representation. The short-translation inequality uses the identity $2\langle f,(1-K)f\rangle=\int k(g)\|f-R_g f\|^2\,dg$. Telescoping costs at most $O(R^{-2})$ after squaring. The constant eigenfunction remains after projection. The higher-mode sum at $t/6\ge4$ is bounded by $(1-cR^2)^{t/6-2}\operatorname{Tr}K^2$ before taking the product, which gives the stated scale. At lag zero the kernel terms contribute nonnegative squares, so the susceptibility inequality still holds. There are $t/4+1$ periods in the derivative estimate.
5. **Limits, lines 201–249.** In part 1 choose $B,g$ before $k$, then one fixed $k$ before taking the mesh subsequence. This permits the aspect condition to depend on $g$. The parent side eventually exceeds twice the auxiliary spatial side. In the corrected bounded-purity theorem the heat condition $k_{\rm heat}\ge\max(N_k,P/(2g))$ holds at every parent mesh time at least $L/2$. Its rate in physical units tends to $1/(2g\,2^{J_g}\tau_k)$. The matching assumptions are those of the cited theorem, including full phase support, continuity, dense span and Lorentz-invariant joint spectral support. In part 2 write $A=\log(1/a)$. Then $t/(1+\beta)\gtrsim e^A\log L/(1+A)$ dominates $A+\log L$, with no ordering of these two logarithms needed. The logarithmic-cooling quantity is exactly $\log I_\beta(t)$ at physical time $at$. That theorem requires its additional periodic, local and translation hypotheses, including its mesh conventions. A nonzero vector in $\ker(H)^\perp$ has positive measure on some bounded positive spectral interval by countable exhaustion. The positive lower bound thus refers to a finite threshold under the stated assumptions.

## Discriminating checks

The supplied script passed 6,240 schedule, 1,200 conjugacy, 8,280 response and 24 path cases. Independently I tested a degenerate noncommuting example with a kernel, all in exact rational arithmetic. Set

$$
 X=\begin{pmatrix}1&2\\2&-1\\2&0\\0&2\end{pmatrix},\qquad
 T=XX^\top,\qquad V=\operatorname{diag}(0,1,4,9).
$$

Here $X^\top X=9I$, and $T^2=9T$. The compression of $V$ to the two-dimensional positive eigenspace is $\frac19\left(\begin{smallmatrix}20&-2\\-2&37\end{smallmatrix}\right)$. The variance of its eigenvalues is $305/324$. For every interior lag the normalized covariance is exactly this number. At zero lag it rises to $425/36$. These formulas follow by replacing $T^j$ by $9^{j-1}T$ for $j\ge1$ in the trace and using $T^0=I$. I evaluated all 1,302 lags at even periods 12 through 72 and checked the schedule inequalities separately at the first 166 admissible values of $t$. This tests the operator arguments only.

## Variable time and the free photon cost

The following are additional checks of a possible modification. They are independent of the proof under review.

For a fixed finite Wilson mesh use $E_i=-\log\lambda_i$, $p_i\propto e^{-sE_i}$. At differentiability points the entropy along a time path obeys

$$
 \frac{dS}{db}=-s(s'+s\alpha)\operatorname{Var}(E)
               -s^2\operatorname{Cov}(E,E'-\alpha E)
 \ \le\ \frac{s^3\operatorname{Var}(E'-\alpha E)}{4(s'+s\alpha)}
$$

whenever $s'+s\alpha>0$. Differentiate the normalized probabilities and complete the square. All derivatives of the logarithms are bounded by $\|V\|$ almost everywhere and polynomial factors of $E$ are summable against the Gibbs weights for $s>2$. For pure velocity scaling $E_i=v(b)\epsilon_i+\text{constant}(b)$, choosing $\alpha=v'/v$ eliminates the last covariance. Even $s v$ constant gives exact cancellation by the identity. This removes spurious cost due to common rescaling. The residual estimate needs the diagonal fluctuations after subtraction.

An integer implementation can instead use $Q_b(r)=\log I_b(r)$ and $\mu_b(r)=\langle V(0)\rangle_{b,r}$. At each integer $r>2$, $\partial_b Q_b(r)=2r(\mu_b(2r)-\mu_b(r))$ by the trace derivative. Interpolate $Q_b$ linearly between adjacent integers. Along a piecewise smooth path $s(b)$ with $r=\lfloor s\rfloor$, $u=s-r$, the derivative is almost everywhere

$$
 (1-u)\partial_b Q_b(r)+u\partial_b Q_b(r+1)
              +s'(Q_b(r+1)-Q_b(r)).
$$

For $\beta\ge1$, the choice $s=t/\max(\beta^{-1},\sqrt{b/\beta})$ starts at $\beta t$ with small initial Wilson entropy by the product estimate. The endpoint is exactly $t$. The cost of decreasing the period must be retained.

**Free test.** For independent oscillators indexed by $n\in\mathbb Z^3\setminus\{0\}$ at frequency $v\,2\pi|n|/N$, their order-two entropy at period $s$ is $G(sv)$ with
$$
 G(h)=\sum_{n\ne0}\log\coth(\pi h |n|/N).
$$
Each factor follows by summing a geometric series. For $N/t$ large, the modes in a fixed annulus of $t|n|/N$ give $G(t)\ge c(N/t)^3$. On $h\in[t/2,2t]$ one has $|G''(h)|\le C(N/t)^3/t^2$. Indeed, the second derivative of $\log\coth(x/2)$ is $\cosh x/\sinh^2 x$, so after multiplication by $x^2$ it is bounded near zero and decays exponentially at infinity. Summing in shells gives the bound. Along $s=t/v$, $0<v\le1$, the two node arguments $vr$ and $v(r+1)$ differ by $v$ and lie in that interval. In the derivative with respect to $v$ the first two terms weight $G'$ at the nodes with total weight $s$. The last term subtracts $s$ times the average of $G'$ between them. Hence the absolute derivative is at most $sv\sup|G''|\le C(N/t)^3/t$, and so is its integral over the velocity interval. Rounding cost vanishes at each fixed physical shape as the mesh goes to zero. For growing physical volumes this bound alone need not vanish.

But a pure photon branch persisting throughout that path already has initial entropy $G(t)$ at $v=1/\beta$. If instead it appears at a later coupling with bounded $sv/t$, any bound by initial entropy plus positive variation pays at least $c(N/t)^3$ by that point. This grows as $(\ell/\tau)^3$ in the small-aspect test and as $(L/\log L)^3$ in the cooling test. The conclusion applies if those modes really contribute to the thermal trace. It is not an assertion about the Wilson spectrum.

**Unrestricted optimization.** For each fixed $N,\beta,t$ the infimum of starting interpolated entropy plus total positive variation over paths ending at $(\beta,t)$ is precisely $Q_\beta(t)$. The lower bound follows from telescoping. For the reverse bound use the uniform large-period limit on the fixed coupling interval. The finite Wilson transfer has a strictly positive continuous kernel, so its top eigenvalue is simple by the strict improvement in the Rayleigh quotient on replacing a sign-changing function by its absolute value. Positivity of the top eigenfunction excludes two independent top eigenvectors. Norm continuity and compactness of $[0,\beta]$ give $\sup_b\lambda_2/\lambda_1=q<1$, and $\sup_b\sum_i(\lambda_i/\lambda_1)^2<\infty$ by the Hilbert–Schmidt bound. Thus $Q_b(R)=O(q^{R-2})$ and $\partial_bQ_b(R)=O(Rq^{R-2})$ uniformly for large integer $R$, using the bounded diagonal entries in the formula for $\mu$. Keep period $R$ while changing $b$ and then decrease to $t$. The entropy increases monotonically on the final segment, costing at most $Q_\beta(t)$. If a graph in $b$ is required, decrease over a vanishing final interval at fixed $R$, where the finitely many period derivatives are bounded, then send $R$ to infinity. For $\beta=0$ the transfer is rank one throughout.

This last equality identifies a circular optimization. Arbitrarily long time can move the whole difficulty to the last decrease. A useful anisotropy argument must independently estimate the remaining thermal response through the crossover, or establish a signed cancellation on the calibrated family. No such Wilson estimate is established here.
