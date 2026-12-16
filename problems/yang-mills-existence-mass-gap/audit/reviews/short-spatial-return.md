# Uniform localization of the Wilson transfer

I verified workspace-root Stack+ packet 5b6ce968d35c9a98bf69de7e1b3344974d1a086803d0d01576cfb4d4eb7b30d1 against work/channel14/short-wilson.md SHA-256 5559dde97dda3b8b5e6ca8a99b7a038096889cb635e38006b4927b89865e3e72. Section 2 passes, with the proviso that the far-link convolution indicators remain in the far-link factors until their operator norms have been used. Below I give two improvements. The first removes the volume residual without changing the exponent. The second gives the matching precision $C N\beta^{-1/3}$ on the upper side for $1\le R\le H$, including one- and two-step short directions. This uses the heat-walk inequality of Section 3 and does not prove a uniform physical mass threshold.

## The original localization and a first strengthening

All bilinear tests can first be replaced by their absolute values since the kernels are pointwise nonnegative. On the low-potential set the two-sided endpoint restriction costs at most the indicated norm for each of the three exterior terms, by $F\le CM$ and the contraction of the free convolution. The scalar trace is $O(N)$, uniformly including repeated and parallel edges. The product partition of squares works also for a nonselfadjoint localized bound, since the two localized norms in a bilinear test can be integrated by Cauchy and $\int\chi_l(U)^2\,dl=1$ pointwise. A smooth nonnegative radial bump of width $r$ has translation derivative of $L^2$ norm $O(1/r)$. The overlap loss is exactly half the squared $L^2$ difference. On the near set the lower overlap bound thus has the exponential form stated, absorbed by $\beta'=\beta-C/r^2$. Tail costs of far links are uniform in the center by Haar invariance. Every nonempty far set $S$ retains the corresponding truncated convolutions and their cost $\exp(-c|S|/\eta)$, up to a change of constants.

For a given set $S$, the full plaquette derivative at an arbitrary center has the stated form even when $R=1$. The two occurrences of a repeated oriented spatial link then vary with the same parameter. The expansion of the matrix defect multiplied on the right by the inverse center plaquette retains that non-Lie-algebra offset and loses $O(r^2+r|I-U_{*,p}|)$ on each kept face. The constant-rank count per omitted row is uniform by incidence. Removing rows is a negative perturbation of the quadratic form with rank at most $C|S|$, so eigenvalue interlacing loses at most $C|S|$ in the trace of the bounded increasing function. Matrices on removed columns do not contribute since their retained rows are zero.

A direct way to remove the exterior term is to minimize $V$ over fields with all near links in the closed localization balls and all far links arbitrary. Denote a minimizer by $U_*$ and $V_*=V(U_*)$. Retain a fraction $\eta=\beta^{-1/4}$ of the magnetic action so the two ends provide at least $\eta\beta V_*$. Apply the same quadratic expansion to the remaining factor. The error is at most
\[
     C N\beta\eta^{-1}r^4+C\beta\eta^{-1}r^2 V_*
       \le C N\eta+C\beta^{1/2}V_*,
                  \qquad r=\beta^{-3/8}.
\]
The second term is absorbed by the retained action. The Hodge trace error from Section 3 is now $C N (V_*/N)^{1/4}$. It is absorbed up to $C N\beta^{-1/4}$ by optimizing $C v^{1/4}-c\eta\beta v$ over $v\ge0$. For $R\le\beta^{1/16}$ the additional winding error is $C R^4 V_*$ and is absorbed too. For larger $R$, use $\gamma F\le C N/R^4\le C N\beta^{-1/4}$ without a tilt comparison to the center. This removes the initial potential cutoff and its $e^{-N}$ logarithmic residual. It uses no lower bound on $H$ for the untilted estimate.

## A sharper localization with centered Taylor errors

Now take
\[
   r=\zeta=\beta^{-1/3},\qquad d_0=\beta^{-5/12},
                      \qquad \kappa=\beta^{-1/6}.
\]
Here $d_0$ denotes the near cutoff in chord distance. Keep a far factor for each link whose two inputs have distance greater than $d_0$. Its norm is at most $\exp(-c\beta^{1/6})$. On each near link let the localization center $l$ be random with law
\[
 \frac{\chi_l(U)\chi_l(U')\,dl}
        {\int\chi_a(U)\chi_a(U')\,da}.
\]
These laws are independent over near links when $U,U'$ are fixed. Use the same nonnegative radial $L^2$ bump as before. On its support $x=\log(U l^{-1})$ has $|x|\le Cr$ and
\[
                        |\mathbb E_l x|\le C d_0 .
\]
Indeed at $U'=U$ the distribution is inversion symmetric in this coordinate. Subtract that integrand in the numerator and use the $L^2$ translation bound $C d_0/r$, multiplying by $Cr$. The denominator is bounded below. The analogous estimate holds for $U'$ with the same distribution of centers. This is a comparison of the two inputs of the operator kernel.

On kept faces use these centers themselves, not a field of low magnetic energy, for the quadratic Taylor formula. Set
\[
       Q_l(U)=\tfrac12\sum_{p\ {\rm kept}}
           |I-l_p^{-1}+(D_l x)_p|^2 .
\]
Put $P=U_p$, $Y=P-I$, and view
\[
          T(x)=l_p-I+(D_l x)_p l_p,\qquad l_e=\exp(-x_e)U_e
\]
as a function of the small variables around the fixed field $U$. Then $T(0)=Y$, $|T'(0)|\le C|Y|$ by the face formula, and $T$ has uniformly bounded second and third derivatives. In particular $|T(x)-Y|\le C(r |Y|+r^2)$. The pure second derivative of $T$ in a coordinate corresponding to an edge occurring just once has pairing with $Y$ bounded by $C|Y|^2$ for a unit direction. To verify this, set only that coordinate nonzero. For one of the first two edges, $l_p=\exp(-Z)P$ and $D_l x=Z$ for a fixed orthogonal transport of the input, so $T-Y=(\exp(-Z)-I+Z\exp(-Z))P$. The quadratic coefficient at $P=I$ is symmetric. For either inverse occurrence, $l_p=P\exp(-Z)$ and $D_l x=Z$ with the corresponding transported signed input, again giving the same symmetric coefficient at identity. At general $P$ the coefficient differs by $O(|Y|)$, while the symmetric part of $Y$ has size at most $C |Y|^2$ since $P$ is orthogonal. This proves the claim without requiring $P$ near the identity. For $R=2$ the two positive links between adjacent short layers are separate coordinates, and all such occurrences are single.

For $R=1$ orient a mixed short plaquette with the long direction first. If only the repeated long link varies, write $A=\operatorname{Ad}(U_{\rm short}(x))$ at the base of the face. Then
\[
             l_p=\exp(-x)P\exp(Ax),\qquad D_l x=x-Ax .
\]
The pure second derivative is zero at $A=I$, $P=I$ and is therefore bounded by $C(|Y|+\|A-I\|)$. For $SU(q)$, $\|A-I\|\le C\sqrt{a_x}$ by the adjoint trace identity. The other short links still occur only once. The repeated-link term is essential when absorbing the error by the winding gain.

Every mixed second derivative between *different* edge variables has expectation bounded by $C d_0^2$ by independence and the mean estimate. Expanding $\frac12|T|^2$ using the norm bound on $T-Y$, the pure derivative estimate and the cubic remainder gives
\[
 \mathbb E_l Q_l(U)
 \le (1+C r)V(U)+C N r^4
     +C(d_0^2+r^3)\sum_p|Y_p|
     +C\mathbf 1_{\{R=1\}}r^2\sum_{p\ {\rm mixed}} |Y_p|\sqrt{a_{x(p)}} .
\]
The derivative-linear term is bounded by $Cr V$ even without averaging. With an arbitrary fixed large $K$, Young's inequality therefore gives
\[
       \beta\mathbb E_l Q_l(U)
         \le (1+C_K\zeta)\beta V(U)+C_K N\zeta
                 +\frac C K\,\mathbf 1_{\{R=1\}} F(U).
\]
Here $\beta r^4=\zeta$, $\beta(d_0^2+r^3)^2/\zeta\le C\zeta$ and $\beta r^4/(K\zeta)=1/K$. The same estimate holds at the other input. This use of different coordinates for distinct links is why the $R=1$ case must be handled separately.

Take $a=1-C'_K\zeta$ with $C'_K$ large enough that $a(1+C_K\zeta)\le1-\zeta$. Put $\gamma'=\gamma+(C/K)\mathbf 1_{\{R=1\}}$ and
\[
         T_l^*=\max_W\{\gamma' F(W)-\beta\zeta V(W)\},
\]
over the product of the closed center balls on near links and all possible far links. This is measurable by compactness, also by parametrizing the balls by fixed relative elements. Each of $U,U'$ is feasible. The joint two-end factor of the desired kernel is bounded by
\[
  \exp(C_K N\zeta)
      \mathbb E_l\exp\left(T_l^*
                  -\tfrac12 a\beta[Q_l(U)+Q_l(U')]\right)
\]
by Jensen. The localized weights arise by multiplying the law of the centers back into the convolution. Their inverse overlaps change $\beta$ by $O(r^{-2})$, hence by a relative $O(\zeta)$, including the normalization cost. On each fixed center chart the squared chord is at least $(1-Cr)|x-x'|^2$, and the square-root Haar density and convolution normalization give total cost $\exp(CN\zeta)$. Bound the resulting localized norm by the Euclidean oscillator as in the original plan. Its squared magnetic coefficient ratio differs from one by $O_K(\zeta)$, absorbed in the trace cost by bounded relative variation. The additive non-Lie offset cannot raise the oscillator norm by orthogonal projection onto the range and translation.

Take any maximizer $U_*$ of $T_l^*$ for that localized norm. For comparison extend $l$ on far links by the corresponding values of $U_*$. The ordinary operator norm of $D_l-D_{U_*}$ is at most $Cr$ by locality and bounded incidence, with no dimension factor. Apply the singular-value perturbation bound and the global Lipschitz estimate on $\omega(s^2)=2\operatorname{arsinh}(s/2)$ for $s\ge0$. This costs at most $C N r$ in the trace. Removing the rows touching far links costs $C|S|$ by interlacing. Hence the remaining task is a trace estimate at the same $U_*$ used in the maximum. No selection of a maximizer as a function of every pair of original inputs is required.

## Regularization and the missing low singular values

Write $g=\dim G$, $m=gN$, $\Delta=d^*d$ at $U_*$, $D=D_{U_*}$ and set
\[
       B=D^*D,\qquad P=B+dd^*,\qquad
       Y=\Delta^{\oplus3},\qquad P=Y+L .
\]
Use $\|L\|_1\le C\sqrt{NV_*}$ and $\|L\|_{\rm op}\le C\sqrt{V_*}$ from the local curvature commutators. Let $\omega_\kappa(s)=\omega(s+\kappa^2)-\omega(\kappa^2)$. The same trace subadditivity holds by the shifted resolvent formula for the derivative. Since its derivative is bounded by $C/\kappa$,
\[
 \tfrac12\operatorname{Tr}\omega_\kappa(B)
       \ge \operatorname{Tr}\omega_\kappa(\Delta)
                         -C\sqrt{NV_*}/\kappa .
\]
For example compare $\operatorname{Tr}\omega_\kappa(P)$ and $\operatorname{Tr}\omega_\kappa(Y)$ by varying the matrix along their line segment and using the derivative norm. Nonzero eigenvalues of $dd^*$ and $\Delta$ coincide.

The heat-trace improvement survives this regularization. The only change in the formula of Section 3 is the multiplier $\exp(-\kappa^2 t)$ in the positive density. On $R^2\le t\le2R^2$ this has a fixed positive lower bound if $R\le\beta^{1/12}$. Consequently
\[
 \operatorname{Tr}\omega_\kappa(\Delta)\ge
     \operatorname{Tr}\omega_\kappa(\Delta_{\rm free}^{\oplus g})
        +c R^{-3} F(U_*)- C R^4 V_* .
\]
Here the trace differences of neighboring short words cost at most $C R V_*$ by telescoping the side plaquettes, so including them in $F$ costs only an additional $C V_*$. For $R>\beta^{1/12}$ use just heat domination and $\gamma' F\le C N/R^4\le C N\zeta$.

To restore the lost additive constant $\omega(\kappa^2)$ in the trace, put $b_0=2(m-g)$ and retain the largest $b_0$ eigenvalues of $B$. The dimension $m-g$ is exactly the number of positive eigenvalues in the free site Laplacian with g colors. Let $k(y)$ count the eigenvalues of $\Delta$ at most $y$. For $0<y\le1$, heat-trace domination on the two long directions gives
\[
              k(5y)\le C N(y+H^{-2}).
\]
Indeed compare with the free trace at time $1/y$, using the one-dimensional Fourier sum bound $C(1+H\sqrt y)$ on each long direction and the bound $R$ in the short direction.

Intersect the following three spaces of link fields:
\[
   \operatorname{ran}\mathbf1_{(5y,\infty)}(Y),\qquad
   \operatorname{ran}\mathbf1_{[0,y]}(|L|),\qquad
   \big(d\,\operatorname{ran}\mathbf1_{(y,\infty)}(\Delta)\big)^\perp .
\]
On their intersection $P\ge4y$ and $dd^*\le y$ as quadratic forms. Hence $B\ge3y$ on a space of dimension at least
\[
         2m-3k(5y)+k(y)-C\sqrt{NV_*}/y .
\]
The min-max principle bounds the number of the largest $b_0$ eigenvalues below $y$ by $C N(y+H^{-2})+C\sqrt{NV_*}/y$.

For $H\ge\beta^{1/12}$ this count suffices as it stands. For $H<\beta^{1/12}$ assume $R\le H$. The branch $V_*/N\ge C_0\beta^{-8/9}$ with large $C_0$ can be finished before regularizing. The original trace bound costs $C N(V_*/N)^{1/4}$, absorbed by a small fraction of $\beta^{2/3}V_*$ there, and the same winding estimate holds. In the complementary branch $N\le H^3$ gives
\[
       \|L\|_{\rm op}\le C\sqrt{V_*}
                        \le C\beta^{-23/72}=o(H^{-2}).
\]
On the free torus with $R\le H$ the heat trace at time $C_1H^2$ is at most $g+1/4$ by the Fourier sum, for sufficiently large fixed $C_1$. Thus $k(c_1/H^2)\le g$ by heat domination and a sufficiently small $c_1$. Among $g+1$ disjoint intervals $[y,5y]$ of sizes comparable to $H^{-2}$ below this threshold choose one containing no eigenvalues of $\Delta$. Then $k(5y)=k(y)\le g$ and the middle space in the intersection is the whole space. The dimension bound is now at least $2(m-g)=b_0$ exactly. There are no eigenvalues in our selected list below $c_2/H^2$. Above it the $H^{-2}$ term in the counting bound is absorbed by $C y$.

Finally the nonnegative decreasing function $G_\kappa(s)=\omega(s+\kappa^2)-\omega(s)$ is bounded by $C\min(\kappa,\kappa^2/\sqrt s)$, using the first term at zero. Sum over the selected $b_0$ eigenvalues using first the cutoff $\kappa^2$ and then dyadic intervals above it. The counting result gives
\[
    \sum_{\rm selected}G_\kappa(s_i)
      \le C\big(N\kappa^2+N\kappa H^{-2}
                         +\sqrt{NV_*}/\kappa\big)
\]
in the larger-$H$ regime, where $H^{-2}\le\kappa$. The same estimate without the $H^{-2}$ term holds in the smaller regime. The dyadic sums use $\sum \sqrt y=O(1)$ up to unit size and $\sum_{y\ge\kappa^2}\kappa^2/y^{3/2}=O(1/\kappa)$. Since $\omega-\omega_\kappa=\omega(\kappa^2)-G_\kappa\ge0$, the selected list recovers $b_0\omega(\kappa^2)$ up to this error. After the factor one half the constant cancels the loss on the free site Laplacian, using its $m-g$ positive eigenvalues. Thus there is no $N\kappa$ loss.

Combine these bounds with $T_l^*$. Choose $K$ large and the allowed tilt coefficient small so $\gamma'\le c R^{-3}$ in the winding regime. The errors $C R^4 V_*$ and $C\sqrt{NV_*}/\kappa$ are absorbed by $\beta\zeta V_*$ up to $C N\zeta$, since $R^4\le\beta^{1/3}$ there and $\kappa^2\beta\zeta=\beta^{1/3}$. The sum over far sets costs at most $(1+\exp(C-c\beta^{1/6}))^{3N}\le\exp(C N\zeta)$. This proves the sharper claim
\[
       \log\|A(\gamma)\|
          \le -E_f+C N\beta^{-1/3}\qquad(1\le R\le H).
\]
With the Gaussian trial lower bound in the plan this improves the pressure requirement for the contour argument to $\beta\ge C_* R^{12}$, provided the independent estimates in the contour argument are used at those parameters. The first strengthening above retains the unrestricted untilted estimate at order $\beta^{-1/4}$. The improved bound here is a finite-volume estimate and uses no physical identification of the low level.
