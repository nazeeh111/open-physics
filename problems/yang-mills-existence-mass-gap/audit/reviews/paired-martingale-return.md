# Prediction between unlike Wilson boundaries

I audited work/channel14/paired.md at SHA-256 6864b1e3cf9b38f082fdde26c2a33e62cbf7c027804f1552e7292a5b1c5f8e9f against the selected realization and two-slice projection in wall-prediction.tex, lines 844–1008. The covariance identity, square deficits, constants and ordered-limit application pass. The last section below gives a sharper chain estimate.

## The terminal covariance

Use the notation of the plan. With $C_s=\operatorname{Cov}_s(X,X)$ and the columns of $p_s=\operatorname{Cov}_s(X,F)$, the innovation formulas give the drifts $-C_s^2$ and $-C_s p_s$ respectively. The first derivative of $v(s)=\mathbb E\|m_b-m_s\|^2$ is $-\mathbb E\|p_s\|^2$, so $\|p\|^2=1-\eta$. Conditional covariance decomposition gives $w_s=\operatorname{Cov}_s(z_b,m_b)$ exactly. By adaptedness of $u_s=\mathbb E_s p_b$,
\[
   \mathbb E\operatorname{Tr}(p_b^*J_b)
    =\mathbb E\int_0^b\|u_s\|_{\rm HS}^2ds=A.
\]
Integrating the product rule for $p_s^*J_s$ gives the pairing with $R=u-CJ$. Conditioning the terminal pairing on the record gives
$\langle Z,F-m_b\rangle=\mathbb E\operatorname{Tr}(J_b^*p_b)=A$
with real scalar products. The product rule for $J_s^*C_sJ_s$ gives the terminal norm
\[
 \|Z\|^2=\int_0^b\mathbb E[2\langle u_s,C_sJ_s\rangle-\|C_sJ_s\|^2]ds.
\]
This proves $\|Z\|^2+\|R\|^2=A$. Expansion of the squared residuals gives exactly $\eta(1-\eta)-A$. Bounded $X$ and $L^2$ truncation of $F$ suffice for the identities. If $v(s)=0$ before the terminal time, the terminal prediction is constant by the strictly positive conditional density. Then $p_s=0$ almost everywhere and $p_b=0$ by $L^2$ continuity of the innovations, so all terms vanish with the specified convention.

For positive $v$, the scalar identity before integration is
\[
 \frac{\|w\|^2}{v}+\frac{\|u\|^2}{\eta}
  -\frac{\|w+u\|^2}{v+\eta}
 =\frac{\|\eta w-vu\|^2}{\eta v(v+\eta)}.
\]
The integral of the third quotient is $-\log\eta$ by $v'$ and $v(0)+\eta=1$. Thus the lower bound $Q\ge g(\eta)$ has the exact nonnegative deficits claimed. A one-dimensional centered Gaussian of variance $\sigma^2$ with $F=X/\sigma$ gives posterior variance $\eta=(1+b\sigma^2)^{-1}$. One has $p_s=\sigma/(1+s\sigma^2)$, $u_s=\sigma\eta$ and $v(s)=1/(1+s\sigma^2)-\eta$. All deficits vanish. Conversely equality with $0<\eta<1$ forces $F-m_b$ to be linear in $X-z_b$ for almost every completed observation by the terminal square. Since the conditional prior is equivalent to the original law at every finite observation, fixing one such record gives an affine identity in the original variables. Gauge averaging rules this out for the specified physical nonconstant functions if the orbit mean of $X$ is constant.

## Two observations and selected walls

For $F=(f+g)/\sqrt{2(1+r)}$ the conditional independence hypothesis implies
\[
 \eta=\frac{1-r}{1+r}
    -\frac{\mathbb E\|\mathbb E_b(f-g)\|^2}{2(1+r)}.
\]
The denominator of the last term is $2(1+r)$, as in the plan. Writing $\eta_0=(1-r)/(1+r)$ gives
$g(\eta_0)=\log((1+r)/(1-r))-2r/(1+r)$.
In the identical stationary setting, the two endpoint posterior means agree at all precisions. The terminal covariance of $X=A+B$ with a single test is the antisymmetric terminal covariance of the stationary comparison. The factor from normalizing the sum cancels in $Q$, and $w$ for a single test is twice its current cross covariance. This gives precisely the factor four. For asymmetric tests one can also minimize the residual fraction over all linear combinations. With $d_f=\mathbb E\operatorname{Var}_b f$ and $d_g$ defined analogously, the smallest generalized eigenvalue of $\operatorname{diag}(d_f,d_g)$ relative to the matrix with diagonal one and off-diagonal $r$ is
\[
 \eta_{\min}=\frac{2d_f d_g}{d_f+d_g+\sqrt{(d_f-d_g)^2+4r^2d_f d_g}}.
\]

For two walls at indices $s<t$, the tower identity is sufficient although the wall sigma fields need not be nested. After centering the packet it gives $r=b_s/b_t$. On the two selected cuts the terminal Gaussian likelihood cancels the two temporal kinetic factors exactly. Passing to the transported frames leaves independent halves and Haar intervening gauges for invariant tests. The selecting factors, which avoid the swept strips, belong separately to the two resulting halves. Marginals of the interior walls have strictly positive full supports when the selecting weights have positive mass and do not meet the walls, by strict positivity of the Wilson density. Thus when the relevant norms are nonzero the correlation is strictly less than one. At the limiting translation-invariant selected law the angular multiplier vanishes at zero momentum, so the centering change to the two-wall norm vanishes at fixed $n$ after the prescribed trigonometric limit. The estimate of the last-wall norm cannot increase under centering. This uses the same character throughout and does not identify a Perron and periodic limit.

With $\delta=g^{-1}(q)$ and $\lambda(q)=4\operatorname{arctanh}\delta$ one has
\[
 \lambda'(q)=-\frac{4\delta}{(1-\delta)^2(1+\delta)},\qquad
 \lambda''(q)=\frac{4\delta(1+\delta+2\delta^2)}
                        {(1-\delta)^4(1+\delta)^2}>0 .
\]
Also $\lambda(q)\ge4e^{-q-1}$. Jensen therefore gives the stated fixed-physical-step and fine-step criteria. The partition loss is $-2\log(b_0/b_m)$ and must exceed $4\rho n$ with a uniform linear margin after the ordered limits. This agrees with the square norm factor $\exp(4n\rho)$ in the original wall estimate.

## Uneven chain sharpening

Normalize the centered wall predictions to $X_i$ at $K+1$ successive chosen positions, assuming all norms positive. Put $r_i=\exp(-a_i)=b_i/b_{i+1}$, $0\le i<K$. The Gram matrix $R$ has $R_{ij}=\prod_{i\le l<j}r_l$ for $i<j$ and unit diagonal. Its inverse satisfies
\[
 q^*R^{-1}q=|q_0|^2+
          \sum_{i=0}^{K-1}\frac{|q_{i+1}-r_iq_i|^2}{1-r_i^2}.
\]
Indeed the lower bidiagonal whitening maps have orthonormal rows in the $R$ inner product by the product formula. The off-diagonal entries of the inverse are $-1/(2\sinh a_i)$, the interior diagonal entries are $(\coth a_{i-1}+\coth a_i)/2$, and the endpoint entries use one in place of the missing cotangent. Let $D$ be diagonal with entries $d_i=1/(R^{-1})_{ii}$. If the wall variables become independent on completing the joint record, their respective mean conditional variances are at most the residual variance of their best linear predictions from the other walls, namely $d_i$. Thus a normalized linear combination has
\[
     \eta\le\frac{c^*D c}{c^*R c}.
\]
The minimum of this last quotient is $\lambda_{\min}(D^{1/2}R^{-1}D^{1/2})$. Testing the inverse form on $D^{-1/2}\mathbf 1$ gives
\[
 \eta_{\rm opt}\le
 \frac{1+\sum_i\tanh(a_i/2)}{1+\sum_i\coth a_i}
 \le\frac{1+K\tanh(\bar a/2)}{1+K\coth\bar a},\qquad
 \bar a=K^{-1}\sum_i a_i.
\]
Equivalently, choose $c=D^{-1}\mathbf1$ and apply Cauchy–Schwarz with the matrix $R$. The last inequality uses concavity and convexity respectively. At fixed $\bar a>0$ the limit is $1-\operatorname{sech}\bar a$. For $\bar a\downarrow0$ the right side equals $\bar a^2/2+O(\bar a^4+\bar a/K)$. At an assumed physical threshold $\bar a=d p_1$ with $K d$ of order $n a$, the relative endpoint loss is $O(1/n)$, compatible with fine-mesh limits before $n\to\infty$. The scalar cost for the optimized test remains to be controlled for the Wilson system.
## Sharper endpoint weights from the lead

The lead's subsequent alternating-sign argument improves the last coefficient by a factor tending to two. Let $D$ now be the true diagonal of the mean conditional errors. Then $0\le D\le R$ by the law of total covariance. For $e=(1/2,1,\ldots,1,1/2)$ and $w_i=(-1)^i e_i$, the precision identity above becomes
\[
 x^*R^{-1}x=\frac{|x_0|^2+|x_K|^2}{2}
  +\frac14\sum_i\left[\coth(a_i/2)|x_i-x_{i+1}|^2+
                         \tanh(a_i/2)|x_i+x_{i+1}|^2\right].
\]
Set $U=\sum_i \tanh(a_i/2)$. Then $2 w^*x=\sum_i(-1)^i(x_i-x_{i+1})$ and Cauchy imply $|w^*x|^2\le U x^*R^{-1}x$. Also $\mathbf1^*R^{-1}\mathbf1=1+U$. Consequently
\[
 e^*D e=w^*D w\le w^*R w\le U,\qquad
 e^*R e\ge K^2/(1+U).
\]
The normalized sum with coefficients $e$ therefore has $\eta\le U(1+U)/K^2$, as claimed. In the stationary long-chain limit this gives $\tanh^2(a/2)$ with unit-step ratio $e^{-a}$. At fine spacing the endpoint correction $\tanh(\bar a/2)/K$ again has relative order $O(1/n)$ at the critical comparison. This argument and the forecast mean identities were checked against exact matrices in work/infrared-resume/paired_wall_check.py.
