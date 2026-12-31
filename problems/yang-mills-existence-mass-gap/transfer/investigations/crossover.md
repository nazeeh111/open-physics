# How soon can a Wilson time cylinder have a small thermal tail?

**Provisional research note, 30 December 2026.** Sections 13–19 remain provisional following a bounded review. The sharp upper comparison requires further scrutiny of the conditional integrals in (54). The finite checks exercise individual steps. The underlying represented histories are mathematical inputs from the pinned submissions. I have not independently verified their Lean developments.

## 1. Results and physical units

A short cylinder in [the wall test](../paper/walls.tex) has spatial side $L$, Euclidean time circumference $t$, mesh $a$, and the bare coupling of a larger parent torus of physical side $P$. A superscript or subscript $N$ on these quantities can denote cutoff depth. We use $n=L/a$ for the spatial size in lattice steps, $u=t/a$ for time steps, and $n_P=P/a$. In comparing shapes keep the mesh, representation and coupling fixed. Take $t,L$ in the same physical length unit in which $a_0=1$. Use $\hbar=c=1$. Put
```math
 Z_L(t)=\operatorname{Tr}(T_L/\lambda_1)^{t/a},\qquad
 p_j=(\lambda_j/\lambda_1)^{t/a}/Z_L(t),\qquad
 S_g=1-\sum_{j=1}^g p_j
```
for the positive Wilson transfer with eigenvalues in decreasing order. Thus $-\log p_1=\log Z_L(t)$, the negative logarithm of the largest thermal weight. $T_L$ includes integration over the temporal links. Gauge noninvariant states killed by this integration have zero weight.

**Theorem 1.** Take the actual isotropic Wilson law in the fixed faithful unitary representation of a compact matrix group with nonabelian simple real Lie algebra. Use one of the particular October or November construction histories identified in [Short physical periods, §2](pressure.md#2-which-trajectories-are-covered). On its parent spatial box, for all sufficiently small $t\ge a_N$, uniformly for all the parent periods,
```math
                       \log Z_P(t)\ge c (P/t)^3.                            \tag{1}
```
Here and below $c>0$ can depend on the group, representation and history. This lower bound is independent of the pressure upper estimate in that note. The proof uses the local blocking kernels and the weak effective action on the **original parent only**.

Fix $L_0>0$. On every auxiliary cube with $L_0\le L\le P$ and $L/a_N$ integral, the same input together with the upper comparison at lengths bounded below in [Short physical periods, §§8–10](pressure.md#8-recursion-in-the-short-period) gives, after decreasing $c$ and the upper threshold for $t$ if necessary,
```math
              \log Z_L(t)\ge c (L/t)^3,\qquad
              S_g\ge 1-g\exp[-c(L/t)^3].                                    \tag{2}
```
The upper threshold can be chosen independently of $P$ using §10 there. The simpler §§1–9 there suffice at each fixed $P$. The estimates include the ordered regime of mesh removal at fixed $P$ followed by volume removal. Nothing is asserted here about the numerical value of the upper threshold.

In particular allowing the short time to shrink to zero in the wall test cannot help, even if $u$ diverges. In the finite Poisson alphabet of that test let $\epsilon<1$ bound the relative total loss of the thermal weights. The new weights are ordered below the old ones before normalization, whence
```math
          S_g^{\rm count}\ge 1-\frac{g}{1-\epsilon}\exp[-c(L/t)^3].          \tag{3}
```
In the notation of the local wall comparison this forces
```math
    \sum_{j=1}^{m_{\rm cyc}-1} G_{m_{\rm cyc}/2,j}e_j
       \ \ge\ 1-\operatorname{sech}\big((m_{\rm cyc}/2)\kappa\big)
                -\frac{g}{1-\epsilon}\exp[-c(L/t)^3]
```
for any permitted initial coupling and even number $m_{\rm cyc}$ of wall intervals. This includes the signed excesses. In the proposed test the loss allowance itself must be very small. The obstruction persists for any $g$ with $\log g=o((L/t)^3)$.

**Theorem 2.** Independently, on a range of the original weak lattice one can compute the leading entropy with a sharp coefficient by a direct Gaussian determinant comparison. If $1\ll u\ll\beta^{1/80}$ and $n\ge\lceil\beta^{1/16}\rceil$ on the isotropic lattice, then
```math
            \log Z_L(ua)=\left(\frac{\pi^2\dim G}{45}+o(1)\right)
                                          (n/u)^3 .                         \tag{4}
```
The asymptotic results below include a family with unequal spatial and temporal couplings and an explicit change in the dispersion law. The dimension in (4) is the real dimension of the group. Theorem 2 uses no construction history. It also applies to $U(1)$. In particular an agreement at high temperature with a free field does not decide the physical gap.

Both results concern the interacting action. They give a forbidden range for the test. They leave open the finite positive physical time where the test might work. The hypothesis $t<L$ alone allows such times.

### Relation to the earlier papers

The two-arc upper bound (5) is the two-arc case of [Abdul-Hadi, *Temporal arcs and transverse information*, §2](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/crossing-pressure.tex#L256-L354). For related local estimates see [*Mesoscopic plaquettes*, comparison on free boxes](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/mesoscopic-plaquettes.tex#L125-L362) and [the effective-action comparison in *UV windows*](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/uv-windows.tex#L101-L410). The issue here is to control many simultaneous measurements in the original probability law over **all** shrinking physical times.

The coefficient in (4) already occurs with different estimates in Abdul-Hadi's [*Stefan–Boltzmann limit*, Theorem 1 and its corollary](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/thermal-window.tex#L104-L162) and [*Wilson pressure on rectangular tori*, thermal theorem](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/wilson-circles.tex#L208-L229). Those manuscripts state larger isotropic windows for connected groups, the latter in infinite spatial volume. [*Thermal state counts*, first theorem](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/wilson-counts.tex#L110-L137) also gives a lower bound exponential in minus a lattice time. The independent calculation in §§8–9 keeps one compact holonomy in each cut box, treats both senses of anisotropy and includes disconnected images. It gives a sharp exponential rank threshold on its range. We do not assume the results of these earlier manuscripts.

### Idea of the proof of Theorem 1

Two complete slabs carry at most $2\log Z_P(t)$ nats of mutual information if both empty intervening regions have width at least $t$. We extract a positive amount per spatial patch of side comparable to $t$. The patches are observed on one intermediate lattice. The comparison with a Gaussian lattice field will be in relative entropy per **four-dimensional** site. One cannot charge this error directly to three-dimensional slices. Instead we pack many disjoint pairs of slabs in the fourth direction as well and sum their entropy errors before selecting one pair. The Gaussian variables in different patches are dependent. A variational argument with compactly supported differential forms controls their entire covariance matrix in operator norm.

## 2. Information from two slabs

Throughout, relative entropy is $D(Q\|R)=\int\log(dQ/dR)\,dQ$, with the usual infinite value, and mutual information $I(A;B)$ is relative entropy of a joint law with respect to the product of its marginals. We use natural logarithms.

Let $K_s=(T_P/\lambda_1)^{s/a_N}$ for positive integer numbers of steps. It has a nonnegative symmetric kernel and is a positive operator. The link factor in temporal gauge is an exponential of a real unit-vector inner product times a constant. Its power series gives a positive definite kernel. The simultaneous gauge action commutes with it, time links insert the gauge projection, and equal end weights preserve positivity. This also gives
```math
             K_s(x,y)\le \sqrt{K_s(x,x)K_s(y,y)}.
```
One can first prove the kernel inequality for the continuous operator kernel by approximating point evaluation by averages on small neighborhoods. Compactness and probability Haar ensure these have positive mass.

Take two slabs of equal width $w$ with empty gaps $d_1,d_2$, so $2w+d_1+d_2=P$, all positive mesh lengths. In each slab use the ordinary positive path measure $\sigma$ obtained by leaving the two boundary slices free, with half their spatial weights, normalizing by $\lambda_1$ per step. Its boundary density is $K_w(x^-,x^+)$. On the two slabs the periodic density relative to $\sigma\otimes\sigma$ is
```math
            Z_P(P)^{-1} K_{d_1}(x^+,y^-)K_{d_2}(y^+,x^-).
```
It is dominated by a product of functions of the individual slabs divided by $Z_P(P)$. The first function is $\sqrt{K_{d_1}(x^+,x^+)K_{d_2}(x^-,x^-)}$, and the other has the reversed gaps. Each integral is at most $\sqrt{Z_P(d_1)Z_P(d_2)}$ by the norm bound $\|K_w\|=1$. Normalize the dominating factors separately to probabilities. Relative entropy to any product probability is mutual information plus the two marginal relative entropies. Thus for any observations $A,B$ obtained from the individual slabs using separate randomness,
```math
 I(A;B)\le \log\frac{Z_P(d_1)Z_P(d_2)}{Z_P(P)}
                \le 2\log Z_P(t) \qquad(0<t\le\min(d_1,d_2)).                \tag{5}
```
The last inequality uses only monotonicity of spectral sums. It allows fractional $t/a_N$. Passing to observations follows by Jensen on the likelihood ratio under a probability kernel.

## 3. The weak intermediate field

We state explicitly which inputs are being used so the estimates do not rely on interpreting a final existential theorem as data about an arbitrary trajectory. See [the source audit and notation](pressure.md#2-which-trajectories-are-covered) for the October and November runs. The relevant definitions include the [pointwise history identities](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/History.lean#L165-L247), [path action](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/PathActions.lean#L139-L243), [stage bounds](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Therm/Request.lean#L12-L27), [local kernels](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Block.lean#L22-L85) and [curvature map](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Gauge/Colors.lean#L104-L184). The paired November files have the same relevant definitions. These source claims are inputs to the paper argument. The present proof uses neither an assumption of mixing nor the existence of any common hierarchy at a new aspect ratio.

Two further schedule facts used later follow from the actual declarations in both packages. In [Schedule.side_four](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Lattice/Scale.lean) the number of sites along a parent axis is divisible by four. This is $P/a_k$, since the side is the period times the integer denominator. Also [Stage.columns_ge and Calendar.Fits.logCost](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean) imply
```math
  \log(a_{i-1}/a_i)\ \ge J_i^2\log 2
```
for $i\ge1$ at large depth. The cost numerator is at least $\log 2$, the denominator is positive, and the right-hand side of the cost constraint is $J_i^{-2}$. Since $J_i\to\infty$ by the field deep, the ratio $(J_i+1)a_i/a_{i-1}$ tends to zero. The corresponding [October scale](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Lattice/Scale.lean) and [October history](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/History.lean) use the same bounds. Neither statement uses the ratio upper bound alone.

At level $i\le N$ abbreviate
```math
 a'=a_i,\quad n'=P/a',\quad V=(n')^4,\quad b=b_*+s_0\log(1/a'),\quad
 \omega=\log b,\quad H=\exp((\log\omega)^2),\quad t_b=H/\sqrt b .
```
Here $s_0>0$. The actual coefficient $\beta'$ lies between $b/2$ and $2b$. The mesh ratios $a_i/a_{i+1}$ lie in $[3,\omega]$ at large $b$. Thus all fixed powers of $\omega$ are $o(H)$ and all fixed powers of $H$ are $b^{o(1)}$. In this section and the next three, distances on this intermediate lattice are in steps of $a'$. Each intermediate link can be generated from the finest regulator using its links and independent auxiliary draws in a neighborhood of physical radius $C\omega a'$. Indeed the next finer patch producing a link has radius at most $C(J_{i+1}+1)a'$ and subsequent radii are summed using the geometric mesh decrease, $J_{k+1}\le J_k+1$ and $J_i\le\omega$. Site tags shared by neighboring bonds count only once. Disjoint neighborhoods use disjoint random variables. At $i=N$ no auxiliary draws are used.

The probability density relative to product Haar on this level has the form $\mathcal Z^{-1} e^{-S} g$ with a constant volume term removed. Write $d_p=|U_p-I|$ in the normalized Hilbert–Schmidt norm, $d=\dim G$, and call a face healthy if $d_p\le t_b$.

* The direct face action is $\beta' c_2 d_p^2/2$ on healthy faces and $\beta' c_1 t_b d_p$ otherwise, with $1\ge c_2>16c_1>0$ and $c_1^{-1}\le C\omega$. There are also nonnegative squares of rows of transported curvature, with prefactor $\beta'/2$ and averaging over signed coordinate permutations. The rows have selectors equal to one when all faces within $C\omega^2$ are healthy. The row coefficients at each anchor have absolute sum at most $C\omega$ with weight $\exp(c\,l/\omega)$ for total path length $l$. In particular the first absolute moment is $O(\omega^2)$. The curvature is the orthogonal projection of the skew part of the matrix onto the Lie algebra in an orthonormal basis. It is bounded by $d_p$ and has identity derivative there at the identity element.
* The other terms of $S$ have absolute sum at most $V b^{-1/2+o(1)}$. In fact the masked products per anchor are bounded by $H^{o(1)}[t_b^2+b(t_b^3+t_b^4)]$ and the regular activity budget is $b^{-11/10}$. Positive density and the absolute budget on the signed covers give $0<g\le1$ and $g=1$ if every face is healthy. For the upper bound on $g$, select the first uncovered flag, sum over labels containing it by their budget at that site, and induct on the number of flags. No lower estimate for $g$ on bad fields is used here.
* At $i=N$ use the bare law with $c_2=1$, no row squares, $g=1$ and the quadratic direct term on every face. All estimates below still apply.

Truncate the rows at length $r_0=\lceil\omega^4\rceil$. The change in the action is at most $V b^{-M}$ for every fixed $M$ and sufficiently large $b$, by the coefficient bound, unitarity and the uniform chord bound two. This keeps the truncated squares nonnegative.

For later use the mean number of unhealthy plaquettes per site is $O(\omega^2/H^2)$. Indeed restricting all links to a ball of radius $c/\sqrt b$ shows $\log\mathcal Z\ge-C V\omega^2$ (the row-square bound suffices here). Nonnegativity of entropy relative to product Haar gives $\mathbb E S\le-\log\mathcal Z$ since $\log g\le0$. Each unhealthy face costs at least $c H^2/\omega$. This argument gives $O(\omega^3/H^2)$ immediately. To get the stated $O(\omega^2/H^2)$ instead take a ball of radius $c/(\omega\sqrt b)$, reducing the row cost per anchor to a constant with negative log Haar volume still $O(\omega)$ per link. In particular this bound applies to all parent periods uniformly. A chessboard estimate for the intermediate kernel is unnecessary.

## 4. Gaussian comparison in many boxes at the same time

Let $R=\lceil\omega^{100}\rceil$. Partition each coordinate circle into intervals of lengths between $R$ and $2R$, with each vertex belonging to exactly one. Such intervals exist since $n'$ grows at least exponentially in $b$. Their products are boxes $D$. Write $v_D$ for the number of sites in $D$ and call $D$ good if every internal face is healthy. The expected fraction of sites in boxes that fail this test is at most
```math
                          C R^4\omega^2/H^2.                               \tag{6}
```
An edge is internal if both its endpoints belong to the box. All other edges are crossing edges.

### Coordinates on an open box

In each $D$ fix the tree of coordinate paths from its lower corner with a fixed axis order. Set tree links to identity by vertex gauges fixed to identity at that corner. Under product Haar the other internal links in this gauge and the gauge variables at nonroot vertices have independent Haar law. To check this, parameterize tree links by successive multiplication away from the root and condition on the tree when transforming nontree links. Leave crossing links in their original coordinates. A good box has every transformed internal link within $C R^2 t_b$ of identity. Indeed a coordinate path followed by one edge differs from the path to the new endpoint by at most $C R^2$ elementary plaquette interchanges and cancellations. Write the transformed link as $\exp(x_e/\sqrt{\beta'})$ on this chart, with $x_e=0$ on the tree. Then $\max |x_e|\le C R^2H$.

Write $\partial$ for the real oriented cubical coboundary (on edges it takes the circulation around each face) and write $F=\partial x$. Include the Lie algebra color coordinates, with the normalized real Hilbert–Schmidt metric. In this chart the scaled plaquette deviation $\sqrt{\beta'}(U_p-I)$ and the scaled curvature differ from $F_p$ by at most $C R^4 H^2/\sqrt b$, identifying Lie coordinates with matrices for the first comparison. Parallel transport over at most $l$ edges changes a color vector by at most $C l R^2 H/\sqrt b$ times its norm. These estimates follow by product expansion and unitarity. They do not use a chart through a nonidentity component.

Retain the direct quadratic term on internal faces. For the truncated rows, retain anchors at distance at least $3r_0$ from the boundary of $D$ in the physical coordinates after the signed permutation. Their paths and all tests are then internal, including one-step changes of base point for inversions. Linearize the retained rows by replacing scaled transported curvatures by the corresponding signed values of $F$. This gives a Gaussian energy
```math
      Q_D(x)=\tfrac12\langle F,\mathcal M_D F\rangle,\qquad
      \mathcal M_D=c_2 I+\operatorname{average}_s B_s^* I_{\rm int} B_s.
                                                                            \tag{7}
```
Here $s$ ranges over signed coordinate permutations, $B_s$ is the translated row matrix with signed slots, and $I_{\rm int}$ retains the indicated anchors. Only internal faces occur in (7). In the bare case $\mathcal M_D=I$. Direct and retained row errors in a good box are at most $C v_D b^{-1/3}$. For example each scaled row has size at most $C\omega H$ and its error is at most $C\omega(1+r_0)R^4H^2/\sqrt b$. In particular
```math
                         S\ge \sum_{D\ {\rm good}} Q_D-CV b^{-1/3}.          \tag{8}
```

Two properties of (7) will be useful. First $\mathcal M_D\ge(c/\omega) I$. Second, for a field $f$ of face values supported at distance at least $10 r_0$ from the box boundary, with $\nabla f$ the four unit translation differences, we have
```math
      \|(\mathcal M_D-I)f\|_2
               \le C\omega^3\|\nabla f\|_2+C_M b^{-M}\|f\|_2 .                \tag{9}
```
Use zero extension. For this support the whole-lattice convolution formula applies without any boundary changes. At frequency zero the untruncated matrix is identity by the metric clause on the paths. Explicitly the unsymmetrized row matrix at zero sums the coefficients in each output row for each input orientation. Its transpose times itself plus $c_2 I$ is identity. Reordering signed components preserves that relation. Truncating changes this by $O_M(b^{-M})$. The convolution coefficients of $B_s^* B_s$ have first absolute moment $O(\omega^3)$ by the two row bounds in §3. Subtract the zero-frequency action, telescope translations one step at a time and use the triangle inequality to get (9).

There are $k_D$ nontree internal links. The map $x\mapsto\partial x$ is injective on these coordinates by the tree path argument in its linear version. Define
```math
 z_D=\left(\frac{(\beta')^{-d/2}}{\operatorname{vol}G}\right)^{k_D}
                  \int e^{-Q_D(x)}\,dx .
```
The volume uses the metric above on all components and $dx$ is ordinary Euclidean volume in the chosen basis. We have $|\log z_D|\le C v_D\omega$. The upper spectral bound for the precision matrix is polynomial in $\omega$ since $\|\partial\|\le C$ and $\|B_s\|\le C\omega$. A polynomial lower bound follows from $\max |x_e|\le C R^2\max|(\partial x)_p|$ and (7). This also shows that under the normalized Gaussian, denoted by $\Gamma_D$, individual coordinates of $F$ have variance at most $C\omega$, and individual coordinates of $x$ have variance at most $C R^4\omega$. Indeed for any functional of the coordinates its Gaussian variance is the supremum of its squared value on $2Q_D\le1$.

### The needed direction of the partition comparison

We claim
```math
                     \log\mathcal Z\ge\sum_D\log z_D-CV\omega^{-90}.         \tag{10}
```
All powers of $\omega$ here are deliberately generous. To prove this, impose on each box the conditions $|F_p|\le\omega^2$ everywhere and $|x_e|\le 1$ on links lying in its boundary. Their Gaussian probability is at least $\exp(-C R^3\omega)$. In independent standard normal coordinates for $\Gamma_D$, the linear functionals giving the boundary coordinates span dimension at most $C R^3$. Restrict the projection onto that span to a ball of radius $b^{-1}$. This costs at most $C R^3\omega$ in negative log probability by an inscribed cube. The variance estimates bound the resulting deterministic shifts of all relevant coordinates by $o(1)$. The orthogonal complement stays independent Gaussian with no larger variances, so a Gaussian tail estimate and a union bound over $O(R^4)$ coordinates ensure the face restriction with conditional probability at least $1/2$. This proves the claimed probability after increasing the constant.

Restrict boundary vertex gauges and the original crossing links to balls of radius $c/\sqrt b$ about identity. This costs at most $C V\omega/R$ in negative log probability. In the original variables, internal boundary links are then within $C/\sqrt b$ of identity. Every face crossing a cut uses only such boundary links and crossing links, as can be checked by fixing its two active coordinate directions. All faces are healthy, since internal ones have scaled deviation at most $C\omega^2$ by the chart calculation and linear tree bound. Thus $g=1$. All omitted row anchors cost at most $C\omega^6$ each, using absolute coefficient sums and unitarity of transport, and there are at most $C V r_0/R$ of them. The crossing face cost is $O(V/R)$. The change from Haar to scaled coordinates costs the constant in $z_D$ and a Jacobian whose log per link is $O(R^2 H/\sqrt b)$ by smoothness. Summing the displayed errors and those from (8), now used in both directions for the retained terms, gives (10).

### An entropy estimate that includes the bad configurations

Construct a reference probability $\mathsf R$ on all the variables. Independently draw $Y_D$ with law $\Gamma_D$ in each box, independent Haar gauge variables and crossing links, and fresh random draws for the following rule. With probability $1-b^{-2}$ and provided $\max |(Y_D)_e|\le C_1 R^2H$, use the chart with $x=Y_D$. Otherwise use product Haar on the transformed nontree links conditioned to be outside the good event. This latter set has positive measure, since one can assign a nontrivial plaquette. Choose $C_1$ fixed large enough to contain every good box in the chart. For large $b$ this chart is injective. Undo the tree gauge to obtain the physical link variables. On a good box the latent Gaussian coordinates are therefore the unique chart values, including when we later change the law of the physical links.

Write $q_D$ for the resulting marginal density on the transformed nontree links relative to Haar. On a good box,
```math
               -\log q_D\le Q_D+\log z_D+C v_D b^{-1/3}.
```
This is the Gaussian change of variables with Jacobian as in (10), including the branch probability. On a bad box $q_D\ge b^{-2}$ by the conditional Haar component. Denote the true intermediate link law by $\mathsf P$. On the extended space take the lift $\mathsf P^+$ by multiplying $\mathsf R$ by the marginal density ratio for the physical links. This preserves the conditional law of the latent variables given those links. Equations (6), (8), (10), and $\log g\le0$ give
```math
 \begin{split}
 D(\mathsf P^+\|\mathsf R)
   &=\mathbb E_{\mathsf P}[-\log\mathcal Z-S+\log g-\textstyle\sum_D\log q_D]\\
   &\le C V\left(\omega^{-90}+\omega R^4\omega^2/H^2\right)
           \le C' V\omega^{-90}.                                              \tag{11}
 \end{split}
```
In particular the law of the $Y_D$ under $\mathsf P^+$ has relative entropy at most this much with respect to the independent Gaussians. No assertion of small total variation on the whole parent volume is made.

## 5. Local Gaussian measurements with an operator norm guarantee

Take a nonnegative smooth real function $\psi$ supported in $(-1,1)^4$, of positive integral. Give the six independent components of two-forms their ordinary Euclidean metric. In $\mathbb R^4$ let $\mathcal P$ be the orthogonal projection in $L^2$ onto exact two-forms, with closure understood. With $\mathrm d$ the exterior derivative, $\mathrm d^*$ its adjoint and $\Delta=-\sum\partial_j^2$, it has Fourier expression $\mathrm d\Delta^{-1}\mathrm d^*$. Indeed wedge and contraction by a unit vector have anticommutator identity, giving the orthogonal projections frequency by frequency. Write $v_0=\psi\,dx_1\wedge dx_2$ and $v_1$ for its translate by $10 e_4$. Then
```math
      (\langle v_j,\mathcal P v_l\rangle)_{j,l=0,1}
                    = \begin{pmatrix}v&w\\w&v\end{pmatrix},
                    \qquad 0<w<v .                                            \tag{12}
```
The multiplier on the $12$ component is $(p_1^2+p_2^2)/|p|^2$. Off the origin its kernel is
```math
 -(\partial_1^2+\partial_2^2)\frac1{4\pi^2|z|^2}
       =\frac{1-2(z_1^2+z_2^2)/|z|^2}{\pi^2 |z|^4}.
```
It is positive between these supports. The normalization of the fundamental solution follows by flux across a sphere of area $2\pi^2 r^3$. Strict $w<v$ follows from the nonconstant Fourier phase of the translation on a set where the multiplier and $|\widehat\psi|$ are positive.

Take an integer $A$ such that
```math
 \omega^{10}\le A\le 2\omega^{12}\quad(i<N),\qquad
         A_{\min}\le A\le 2\omega^{12}\quad(i=N).                               \tag{13}
```
The constant $A_{\min}$ will be fixed. At each chosen lattice center $z$ make a pair of Gaussian measurements of $F=\partial Y_D$. Each measurement is a $d$-vector. The first is
```math
                 A^{-2}\sum_x \psi((x-z)/A)\,F_{12}(x),                         \tag{14}
```
and the second uses center $z+10A e_4$. Let $B>30$ be a fixed integer. Pack centers at spacing $6BA$ in each coordinate, inside the boxes with a margin $3BA$. Use a product of choices on the four axes, so the spatial array is the same at every chosen time. The total number $m_0$ of pairs and the number $m_3$ in a single time layer satisfy
```math
             m_0\asymp_B V/A^4,\qquad m_3\asymp_B(n'/A)^3.                     \tag{15}
```
These comparisons follow by placing the one-dimensional centers in each interval separately. There is no divisibility requirement.

**Lemma.** For any $\zeta>0$, choose $B$ and $A_{\min}$ sufficiently large, in that order. For sufficiently large $b$, the covariance of all the measurements (14) under the reference law differs in operator norm by at most $\zeta$ from the direct sum of the two-by-two matrices (12) for the pairs, once for each color. The bound is independent of the number of centers.

**Proof.** Consider a real linear combination in one color of the two continuum templates, denoted by $v_*$. The coefficient vector is denoted by $\alpha$. Put
```math
        a_*=\chi_B\,\mathrm d^*\Delta^{-1} v_*,
         \qquad b_*'=\chi_B\,\mathrm d\Delta^{-1} v_*,
```
with a smooth cutoff equal to one inside radius $B$ and zero outside $2B$, of derivative $O(B^{-1})$. The uncut potentials are $O(|\alpha|\,|x|^{-3})$ at infinity, with first derivatives $O(|\alpha|\,|x|^{-4})$, by differentiating the fundamental solution there. They are smooth everywhere since derivatives can be put on the compactly supported templates. Consequently
```math
 \|\mathrm d a_*-\mathcal P v_*\|_2+
 \|\mathrm d^* b_*'-(I-\mathcal P)v_*\|_2 \le C B^{-2}|\alpha| .               \tag{16}
```
Indeed the tail of the squared first derivative is $O(B^{-4})$, as is the cost of the cutoff derivative.

Sample these one- and three-forms at the integer base vertices of their cells relative to $z$, evaluating at $(x-z)/A$ and multiplying by $A^{-1}$. Denote the resulting cochains by $a_{\rm lat},b_{\rm lat}$. The two-form template $f$ in (14) has multiplier $A^{-2}$. Forward and backward unit differences on the sampled potentials give $\partial a_{\rm lat}$ and $\partial^* b_{\rm lat}$ within $C_B|\alpha|/A$ in $\ell^2$ of the corresponding continuum derivatives sampled with multiplier $A^{-2}$. This follows by Taylor's formula, with $O_B(A^4)$ sites and pointwise error $O_B(|\alpha| A^{-3})$. Scalar products of the scaled samples are within $O_B(|\alpha|^2/A)$ of the integrals by the same estimate on Riemann sums. Their unit translation differences have $\ell^2$ norm $O_B(|\alpha|/A)$. Supports for distinct pairs are disjoint even after the one-step changes. For $i<N$ their distance to the edge of each box exceeds $10 r_0$. For the bare case (9) is unnecessary.

By (7) the variance for any template $f$ on one box equals
```math
         \sup_{F=\partial x}\big(2\langle f,F\rangle
                                   -\langle F,\mathcal M_D F\rangle\big).     \tag{17}
```
Taking $x$ zero on the tree does not restrict the image of $\partial$, since adding a vertex gradient sets the tree values to zero. A lower bound follows with $F=\partial a_{\rm lat}$. By $\partial^2=0$ on cochains, one may subtract $\partial^* b_{\rm lat}$ from $f$ and take the supremum over all two-forms, giving the upper bound
$\langle f-\partial^* b_{\rm lat},\mathcal M_D^{-1}(f-\partial^* b_{\rm lat})\rangle$.
For these test fields (9) allows replacement of $\mathcal M_D$ by $I$, and also $\mathcal M_D^{-1}$ by $I$, with cost $O_B(\omega^4/A+b^{-1})|\alpha|^2$. Use $\|\mathcal M_D^{-1}\|\le C\omega$ and $\mathcal M_D^{-1}-I=\mathcal M_D^{-1}(I-\mathcal M_D)$. Both replacement costs are zero in the bare case.

By (16) the two bounds thus differ from $\|\mathcal P v_*\|_2^2$ by at most $C B^{-2}|\alpha|^2$ plus the indicated sampling and replacement errors. This comparison works for any superposition across centers and colors. The unweighted inner products and squared norms of the test cochains add over disjoint supports, and the gradient norm bound in (9) uses the sum of squared coefficients for the same reason. Apply (9) once to the whole superposition. This proves the lemma by first increasing $B$, then $A_{\min}$ for the bare case, and taking $b$ large for (13). In particular no summability of the absolute values of a four-dimensional $|z|^{-4}$ tail is needed.

## 6. Transferring information to physical observations

Let $\Sigma$ be (12) repeated for $d$ independent colors, and let $\Pi$ denote the product over pairs of this centered Gaussian law. Write $\Gamma$ for the joint centered Gaussian law of the measurements under $\mathsf R$, and $\mathsf Q$ for their joint law under $\mathsf P^+$. By taking $\zeta<(v-w)/2$, the eigenvalues $\lambda$ of the covariance of $\Gamma$ whitened by that of $\Pi$ are within $\zeta/(v-w)$ of one. Gaussian integration in an eigenbasis gives
```math
  \log\int (d\Gamma/d\Pi)^2\,d\Pi
     =-\tfrac12\sum_\lambda\log(\lambda(2-\lambda))
       \le C_\Sigma \zeta^2 m_0 .
```
For any law $\mathsf Q$ of finite relative entropy to $\Gamma$ we have
```math
 D(\mathsf Q\|\Pi)\le
    2D(\mathsf Q\|\Gamma)+\log\int(d\Gamma/d\Pi)^2\,d\Pi .
```
Indeed apply Jensen to $d\Gamma/d\Pi$ times $d\Gamma/d\mathsf Q$ on the support of $\mathsf Q$, interpreting the latter derivative as the reciprocal of $d\mathsf Q/d\Gamma$. Equivalently use the exponential entropy inequality on $\log(d\Gamma/d\Pi)$ under $\Gamma$. The first term is bounded using (11) by $C V\omega^{-90}$. By (13) and (15) this is $o_B(m_0)$. Thus, for any fixed $\delta>0$, one can choose constants and then $b$ large so
```math
                         D(\mathsf Q\|\Pi)\le\delta m_0 .                    \tag{18}
```

### Why binary observations suffice

Turn each $d$-vector into the bit that it lies in the ball of radius $\sqrt v$. Under $\Sigma$ the two bits have some law $\pi$ of strictly positive mutual information $I_0$. To check this, conditional on first vector $x$, the second is Gaussian of mean $(w/v)x$ with covariance $(v-w^2/v)I$. Its probability of lying in the ball decreases strictly with $|x|>0$. Rotate to the first axis, condition on the transverse coordinates and integrate the centered one-dimensional Gaussian over the translated interval. A positive measure of transverse coordinates gives a nonempty interval. The two ball indicators therefore have strictly positive covariance.

For clarity, if a joint law of $m_0$ pairs of bits has entropy distance at most $\delta m_0$ from $\pi^{\otimes m_0}$, the sum of the distances of the individual pair laws to $\pi$ plus the relative entropy to the product of the actual pair laws is at most $\delta m_0$. This follows by factoring likelihoods. Pinsker's inequality, averaging and continuity of entropy on four letters imply that the sum of the individual mutual informations is at least $(I_0-o_{\delta\to0}(1))m_0$. The sum of relative entropies to the products of the pair marginals within each time layer is also at most $\delta m_0$, by the same factorization separating the layers. For one layer write $C$ for that last entropy, and $C_A,C_B$ for the corresponding entropies of the two marginal arrays. The mutual information of the arrays equals the sum of the individual informations plus $C-C_A-C_B$. Each of $C_A,C_B$ is at most $C$ by marginalization. Hence summing the array informations over layers loses at most $\delta m_0$. This proves a lower bound $(I_0-o_{\delta\to0}(1))m_0$ for the latent bits by (18).

### Removing the auxiliary chart from the measurements

On the actual intermediate links use the vector
```math
 A^{-2}\sum_x\psi((x-z)/A)\sqrt{\beta'}\
              \operatorname{Ad}(U_{z,x})\operatorname{curv}(U_{12}(x))           \tag{19}
```
with coordinate paths from $z$ to $x$ inside the local patch, and take the same ball indicator. This bit is gauge invariant. Use the translated center for the second bit. In good boxes the latent variables are the scaled logarithms of the actual tree-fixed links. In this gauge the vector (19) differs from (14) by at most
```math
                 C A^2(R^4+A R^2)H^2/\sqrt b=o(1)
```
using the chart estimates of §4. The gauge change at the center preserves the norm. Thus (19) requires no long tree as a physical input.

By (6) the expected fraction of pairs in bad boxes is $o(1)$, since the number in each box is comparable to its volume divided by $(BA)^4$. The average chance of a latent norm being within the indicated $o(1)$ of the threshold is $o(1)+O(\sqrt\delta)$ by (18) applied to the individual continuous pair laws and Pinsker's inequality. The reference Gaussian has no atom on the sphere. Hence the expected fraction of bits changed on replacing (14) by (19) is $o(1)+O(\sqrt\delta)$. For coupled binary arrays of length $m$ with mean error fraction $e$, the absolute change of entropy is at most $m h_2(e)$, where $h_2$ denotes binary entropy. Indeed either array is determined by the other and the vector of errors, whose entropy obeys this bound by subadditivity and concavity. Apply this to each array and each joint array and sum by concavity. With $\delta$ sufficiently small, the sum of the actual layer informations is at least $I_0 m_0/2$. Consequently at least one pair of time slabs has
```math
                              I(A_{\rm obs};B_{\rm obs})\ge c m_3.            \tag{20}
```
This is an estimate in the unconditioned interacting law. It covers all rare configurations via (6) and (11).

## 7. Physical times and the thermal rank

For $t\ge a_N$ small choose the largest $i\le N$ with $t\le a_i\omega_i^{12}$, where $\omega_i=\log b_i$. This choice tends to infinity as $t$ tends to zero since $N$ does. If $i<N$, maximality and the mesh ratio bound give
```math
                t/a_i>\omega_{i+1}^{12}/(a_i/a_{i+1})
                         \ge\omega_i^{11}.
```
Set $A=\lceil t/a_i\rceil$, increasing it to $A_{\min}$ if necessary at $i=N$. Then (13) holds and $t\le A a_i\le C t$.

The two arrays in (20) can be measured using two finest-lattice slabs of widths $4A a_i$ centered $10A a_i$ apart. The nearest edge of a slab leaves room for all the local paths in (19) and the additional blocking radius $C\omega_i a_i$ when $i<N$. When $i=N$ only the paths and plaquettes are needed. Conditional on the finest links the auxiliary random variables in the two slabs are independent. The two gaps are $6A a_i$ and $P-14A a_i$, both at least $t$ for $t$ small. These lengths are integral in finest steps. Equations (5), (15) and (20) prove (1).

For the auxiliary box denote by $p(r_1,r_2,r_3,r_4)$ the logarithm of the unnormalized bare Wilson partition function divided by physical four-volume. A single argument denotes equal lengths. The pressure decreases in each integral length by transfer positivity, since the norm $(\sum\lambda_j^k)^{1/k}$ decreases with $k$. The transfer in each direction uses the same isotropic action. For $t/a_N$ integral we therefore have
```math
\begin{split}
 \log Z_L(t)&=t L^3[p(t,L,L,L)-p(L)]+(t/L)\log Z_L(L)\\
 &\ge (L/P)^3\log Z_P(t)
         -t L^3\left(\log Z_P(P)/P^4+p(L)-p(P)\right).                        \tag{21}
\end{split}
```
For $L\ge L_0$ the bracket is bounded by a constant depending on $L_0$ by [the upper pressure comparison](pressure.md#10-an-extensive-bound-by-controlling-changes-locally). Specifically take a fixed-side comparison $4a_k<\min(1,L_0)$ there, with $k$ large enough for the recursion. This bounds $p(L)-p(P)$ by $C b_k^{128}(4a_k)^{-4}$. Monotonicity and the bound at time one there bound $\log Z_P(P)/P^4$. The argument with the earlier volume-dependent starting level works equally at fixed $P$. Rounding fractional times up to a mesh step multiplies $t$ by at most two. Using (1) gives (2) for small $t$. Equation (3) follows as stated from the positive Poisson approximation in [the wall test](../paper/walls.tex).

If the upper pressure comparison is set aside, equation (1) remains valid. More generally (21) transfers it whenever the bracket is $o(t^{-4})$. This specifies the only use of that comparison in Theorem 1.

## 8. A direct calculation for unequal Wilson couplings

Here we start afresh from the finite Wilson integral, without any input about renormalized fields. The positive link labels in the wall argument do not enter. The comparison to a Gaussian integral in a tree gauge is related to [Chatterjee, arXiv:1602.01222v6, Theorems 2.1 and 2.3](https://arxiv.org/pdf/1602.01222v6#page=4). The error required below is smaller than the bulk order in that free-box result. We retain the short periodic direction and control its residual holonomy.

Take any positive-dimensional compact matrix group with fixed faithful unitary representation. In this part write $n$ for the side in spatial lattice steps, $u\ge2$ for time steps, $Z^{\rm bare}(u,n)$ for the unnormalized partition function and
```math
      F(u,n)=\log Z_{na}(ua)
             =\log Z^{\rm bare}(u,n)-u\log\lambda_1 .
```
Use the cost $|U_p-I|^2/2$ with coefficient $\beta_s$ on spatial faces and $\beta_t$ on faces involving time. Define
```math
 \beta=\min(\beta_s,\beta_t),\quad
 \lambda=\sqrt{\beta_s/\beta_t},\quad
 J=\max(\lambda,\lambda^{-1}),\quad
 \Omega=\log(2+\beta J^2 R u),
```
where $R$ is an integer with $2\le R\le n$. Here $\lambda$ is a coupling ratio, distinct from the eigenvalue $\lambda_1$. Assume $\beta\to\infty$ and that along the sequence some choice of $R$ satisfies
```math
 \eta=\frac{\Omega}{R}
         +J R^4(R+u)u\sqrt{\Omega/\beta},
       \qquad u(1+u\lambda)^3\eta\ \longrightarrow\ 0 .                          \tag{22}
```
For example $\lambda=1$, $R=\lceil\beta^{1/16}\rceil$ and $2\le u\ll\beta^{1/80}$ suffice. Put
```math
 \begin{split}
 \gamma_\lambda(k)&=2\operatorname{arsinh}\left(
             \lambda\sqrt{\sum_{j=1}^3\sin^2(k_j/2)}\right),\\
 \Phi(u,\lambda)&=\int_{[0,\pi]^3}
         -\log(1-e^{-u\gamma_\lambda(k)})\,\frac{d^3 k}{\pi^3}.
 \end{split}
```
We will prove
```math
                  F(u,n)=(1+o(1))\,2d n^3\Phi(u,\lambda).                    \tag{23}
```
The factor two counts the transverse polarizations. No assumption of a trivial Wilson line around time is made. In particular the assertion does not change for a central quotient of a compact simple group, provided its own faithful representation and couplings are used.

### Cutting only the spatial directions

Divide each spatial vertex circle into intervals of lengths in $[R,2R]$, using one interval if necessary. Always delete the seam edge between the last and first vertices of each interval when that edge wraps a one-interval circle. This gives spatial boxes $D$ of side lengths $r_j$. Keep time periodic in each. Write $v_D=r_1r_2r_3$ for spatial vertices, $e_D$ for internal positive spatial edges, and $V_D=v_Du$ for spacetime vertices. Discarding all plaquettes crossing cuts gives an upper bound by a product of free-spatial, periodic-time box integrals. The corresponding lower bound will restrict boundary data.

In one box fix a spatial root $x_0$ and a coordinate tree in the initial slice. Complete this to a spanning tree by taking all forward time links except the seams from time $u-1$ to zero. Set its links to identity by vertex gauges. Write $h$ for the remaining time link at $x_0$ and $h_x$ for those at other spatial vertices. These are the products around time after gauge fixing. There are $e_D u$ nontree links in addition to $h$. Haar integration leaves all these variables independent before applying the action. In a neighborhood of the configuration with spatial links identity and $h_x=h$, write the spatial links as $\exp A_{t,e}$ and $h_x=\exp B_x\,h$, where $B_{x_0}=0$. The initial tree components of $A_0$ vanish.

Let $X$ be the sum of squared chords of the retained plaquettes of the box and let $S_D$ be their action. Before taking any logarithmic chart the following chord estimates hold.
```math
   \max_{t,e}|U_{t,e}-I|+\max_x |h_x-h|
                   \le C\sqrt{R(R+u)}\,X^{1/2}.                             \tag{24}
```
Indeed each initial spatial link is compared with identity by exchanging a step along the coordinate paths. The swept plaquettes are in coordinate rectangles of total area at most $C R^2$ with bounded multiplicity. One may take the paths from the corner in coordinate order, commuting the appended step through the later segments. All later spatial links compare to their initial values by the temporal plaquette stack along that edge. Along a tree edge the temporal stack including the seam bounds $|h_x-h_y|$ by the sum of chords in that stack, since the initial spatial link is identity. The tree path to any $x$ uses at most $C R$ different such stacks. Cauchy–Schwarz on these lists gives (24).

With $D_0$ the spatial vertex gradient and $C_1$ the spatial curl, the quadratic energy in these coordinates is
```math
\begin{split}
 2Q_h={}&\beta_s\sum_{j=0}^{u-1}\|C_1 A_j\|^2
       +\beta_t\sum_{j=0}^{u-2}\|A_j-A_{j+1}\|^2\\
       &+\beta_t\|A_{u-1}-(\operatorname{Ad}h)A_0+D_0 B\|^2 .                  \tag{25}
\end{split}
```
The gradient at an edge is head minus tail. For example the seam plaquette is $\exp A_{u-1,e}\exp B_y\,h\exp(-A_{0,e})h^{-1}\exp(-B_x)$ for $e=(x,y)$. Orthogonality of the adjoint action is sufficient here. We write $Q_1$ when $h=1$.

For $S_D\le C_0 V_D\Omega$ with $C_0$ a large fixed constant, (24) puts all required links in the charts at large $\beta$. The absolute difference between the weighted Euclidean norms of the arrays of true deviations and their linearizations is at most
```math
            C\sqrt{\beta}\,J \sqrt{V_D}\, R(R+u) X .
```
Indeed every plaquette has second-order error bounded by the square of the maximum in (24) times a fixed constant. Divide by $\sqrt{2S_D}\ge\sqrt{\beta X}$ and use $X\le 2C_0V_D\Omega/\beta$. Thus the relative error is at most $C\eta$, including the zero case by direct substitution. The chart Jacobian relative to ordinary Lebesgue measure divided by $\operatorname{vol}G$ has log bounded by $C V_D\eta$ in total. This proves an upper comparison with the Gaussian integral for $Q_h$ using a scalar change of precision $1-O(\eta)$. The latter change contributes $O(V_D\eta)$ to its log. Outside the action cutoff the integral is at most $e^{-C_0 V_D\Omega}$. This will be negligible compared to the integral for $Q_1$, whose log with Haar chart constants is at least $-C V_D\Omega$ by the uniform upper bound $C\beta J^2$ on its precision eigenvalues. Increase $C_0$ accordingly.

### The holonomy and the exact determinant

Let $\mathcal I_h$ denote the integral of $\exp(-Q_h)$ in these coordinates over the full linear space, including the factor $(\operatorname{vol}G)^{-e_Du}$. For $k_j=\pi l_j/r_j$, $0\le l_j<r_j$, write
```math
     m(k)=\max(0,\#\{j:l_j\ne0\}-1).
```
Then
```math
 \begin{split}
 \mathcal I_h&\le\mathcal I_1,\\
 \mathcal I_1&=\left(\frac{(2\pi/\beta_t)^{d/2}}{\operatorname{vol}G}\right)^{e_Du}
       \prod_{k:\,m(k)>0}
          \big[2\sinh(u\gamma_\lambda(k)/2)\big]^{-d\,m(k)}.                  \tag{26}
 \end{split}
```
In particular all Gaussian matrices are positive definite in the indicated coordinates.

To verify this decompose $A_j=Z_j+D_0\phi_j$, where $D_0^* Z_j=0$ and $\phi_j(x_0)=0$. Write $D_{00}$ for the one-color gradient with root coordinate deleted. In Euclidean volumes the Jacobian is $\det(D_{00}^*D_{00})^{d/2}$ per slice. At the initial slice the tree equations set $\phi_0$ as a linear function of $Z_0$. The same Jacobian remains since the restricted gradient on the tree has determinant $\pm1$, as is seen in parent-before-child order. Equivalently change from the full edge vector to its tree and nontree components before fixing the tree component to zero.

The longitudinal differences $\phi_j-\phi_{j+1}$, $j<u-1$, and $\phi_{u-1}-\operatorname{Ad}(h)\phi_0+B$ replace $\phi_1,\ldots,\phi_{u-1},B$ by a triangular transformation of determinant of modulus one with $Z_0$ held fixed. Their Gaussian integrations cancel the gradient Jacobians, leaving $(2\pi/\beta_t)^{d(v_D-1)u/2}$. The remaining spatial operator on the transverse edge space is $C_1^* C_1$. On one path of $r$ vertices the gradient has singular values $2\sin(\pi l/(2r))$, $1\le l<r$, plus a constant in the vertex kernel. This follows by inserting $\cos((x+1/2)\pi l/r)$ into the path Laplacian and normalizing the images on edges. Tensoring these bases along the three axes gives on the frequency triple $k$ one edge component for each nonzero index. The gradient and curl are exterior multiplication by the vector of singular values. Its perpendicular space has dimension $m(k)$ and the curl square there is $4\sum_j\sin^2(k_j/2)$. There is no transverse constant mode on this open box.

Diagonalize the orthogonal adjoint twist over the complex numbers, with eigenvalues $e^{i\theta}$. At one spatial transverse frequency and one color eigenvalue the remaining time determinant, after extracting $\beta_t^u$, is
```math
 \prod_{j=0}^{u-1}
 \left(2\cosh\gamma_\lambda(k)-2\cos((2\pi j+\theta)/u)\right)
        =2\big(\cosh(u\gamma_\lambda(k))-\cos\theta\big).
```
The identity follows by factoring over the roots of $z^u=e^{i\theta}$. This determinant is minimized for the trivial twist. All real dimensions are counted once by the complexification. At $\theta=0$ the square root is $2\sinh(u\gamma_\lambda(k)/2)$. Together the factors give (26).

### Restoring the spatial cuts for the lower bound

Use $Q_1$ in each box and restrict $h$ within $(2+\beta J^2 R u)^{-10}$ of identity. Its Haar cost is $O(\Omega)$ in negative log. The linear version of (24) for $Q_1$ gives
```math
        \max(|A_{j,e}|,|B_x|)\le
                    C\sqrt{R(R+u)} (2Q_1/\beta)^{1/2}.                        \tag{27}
```
Use the same path lists in the additive Lie algebra. Thus on $Q_1\le C_0 V_D\Omega$ the preceding second-order comparison works in the reverse direction as well. The additional difference from $\operatorname{Ad}(h)-I$ in the seam term has relative norm cost at most $C J\sqrt{V_D R(R+u)}\,|h-I|\le C\eta$ by (27) and the small radius. The chart Jacobian bound still holds.

Restrict all internal boundary spatial links and the seam coordinates $B_x$ at boundary sites to norm at most $(2+\beta J^2 R u)^{-2}$ in these charts. The number of constrained real coordinates is $O(R^2u)$. By (27) their standard deviations in the Gaussian are at most $C\sqrt{R(R+u)/\beta}$. In whitened coordinates project onto their span and restrict the norm of the projection to $(2+\beta J^2 R u)^{-10}$. This suffices at large $\beta$ and costs $O(R^2 u\Omega)$ by the inscribed cube as in (10). On the independent orthogonal complement, the restriction $Q_1\le C_0 V_D\Omega$ still holds with probability at least $1/2$ by the mean of the squared standard normal norm.

Finally constrain the boundary vertex gauges and all crossing links within $(2+\beta J^2 R u)^{-2}$ of identity. This costs at most $C n^3 u\Omega/R$ over the whole lattice. In the original variables all omitted plaquettes then cost at most a constant each, including time plaquettes on the cut. Their number is $O(n^3u/R)$. Every restriction has been on genuine Haar variables or on a specified change of coordinates. Since $R^3\le v_D\le 8R^3$, the two comparisons now yield
```math
        \left|\log Z^{\rm bare}(u,n)-\sum_D \log\mathcal I_1(D,u)\right|
                         \le C n^3 u\,\eta .                                  \tag{28}
```
For the upper comparison the integration over $h$ has mass one. The exponentially small complement per box can be absorbed in (28), since $\eta\ge\Omega/R$. The estimates did not require a saddle point formula on a torus with four noncontractible cycles.

## 9. The change in thermal pressure

At $u$ and $2u$ use exactly the same spatial cuts. The difference
```math
      H_2(u)=2F(u,n)-F(2u,n)=-\log\sum_j p_j^2
```
cancels both the norm of the transfer and the prefactor of (26). Writing $2\sinh(z/2)=e^{z/2}(1-e^{-z})$ also cancels every zero-temperature determinant term linear in $u$. We obtain
```math
 H_2(u)=d\sum_D\sum_{k:m(k)>0}m(k)
            \log\coth\big(u\gamma_\lambda(k)/2\big)+O(n^3u\eta).
```
The error at $2u$ obeys this same bound up to a constant. For the Riemann sums of $\log\coth(u\gamma_\lambda(k)/2)$ the error per spatial site is $O(\Omega/R)$. In detail, away from zero the gradient of the integrand is at most $C/|k|$ since $z/\sinh z\le1$ and $|\nabla\gamma_\lambda|/\gamma_\lambda\le C/|k|$. Its value is bounded by $C+\log^+(C/(u\lambda |k|))$. Thus the mesh cells touching zero contribute $O(\Omega/R^3)$ in the integral, and integrating the gradient bound on the other cells costs $O(1/R)$. The missing or singly counted transverse modes on coordinate planes cost at most $C\Omega/R$. It follows that
```math
 H_2(u)=2dn^3\big(2\Phi(u,\lambda)-\Phi(2u,\lambda)\big)
                       +O(n^3 u\eta).                                         \tag{29}
```

For any fixed integer $h>0$ we have the exact identity
```math
      F(u,n)=\sum_{j=0}^{h-1}2^{-j-1}H_2(2^j u)+2^{-h}F(2^h u,n).
```
As $0\le F(2^h u,n)\le F(u,n)\le H_2(u)$, its last term is at most $2^{-h}H_2(u)$. Condition (22) holds at each of these finitely many times up to fixed factors depending on $h$. Also $\Phi(u,\lambda)\ge c(1+u\lambda)^{-3}$ by restricting to a ball of radius $c/(1+u\lambda)$. Substitute (29), telescope and divide by $2dn^3\Phi(u,\lambda)$. The limiting error is at most $C2^{-h}$ by monotonicity of $\Phi$, so $h\to\infty$ proves (23). In particular one does not have to compare a separate variational ground-state energy to an extensive free energy to small absolute precision.

Three regimes illustrate the comparison under (22).

* If $u\to\infty$ and $u\lambda\to\infty$, then
```math
       \Phi(u,\lambda)\sim\frac{\pi^2}{90(u\lambda)^3},
       \qquad F(u,n)\sim\frac{d\pi^2}{45}\left(\frac n{u\lambda}\right)^3 .
                                                                                \tag{30}
```
Indeed put $z=u\lambda k$. For fixed $z$ the argument $u\gamma_\lambda(z/(u\lambda))$ tends to $|z|$. It is at least $2u\operatorname{arsinh}(|z|/(\pi u))$, which increases with $u$ and at $u=2$ already gives an integrable majorant after applying $-\log(1-e^{-x})$. The large-$|z|$ tail of this majorant is $O(|z|^{-4})$. Expanding the limiting logarithm gives $(2\pi^2)^{-1}\int_0^\infty r^2[-\log(1-e^{-r})]\,dr=\zeta(4)/\pi^2=\pi^2/90$. This proves (4) on the stated range. Similarly (29) yields $H_2(u)\sim (d\pi^2/24)(n/(u\lambda))^3$.
* If $u\to\infty$ and $\lambda u\to c_0\in(0,\infty)$, the argument tends to $2c_0\sqrt{\sum_j\sin^2(k_j/2)}$. The limit of $\Phi$ is the integral with that argument, strictly positive. The logarithmic singularity at zero remains integrable uniformly. The full lattice dispersion matters at this scale.
* If $u\lambda\to0$, then $\Phi=\log(1/(u\lambda))+O(1)$. Indeed $u\gamma_\lambda(k)$ is comparable to $u\lambda |k|$ throughout the integration cube and $1-e^{-x}$ is comparable to $x$ at small $x$. A large temporal coupling alone can increase the entropy even while every plaquette coefficient diverges.

The unequal-coupling regimes occur for example with $R=\lceil\beta^{1/16}\rceil$, $u$ of order $\beta^{1/120}$ and $\lambda$ equal to $1$, $1/u$ or $1/u^2$, respectively. Substitution in (22) shows that its limit is zero in all three cases. Physical time in the specified isotropic problem is $ua$. In an anisotropic family the low-momentum dispersion scale here is $u\lambda$ in spatial steps. A change of the two couplings at fixed $u$ need not preserve that scale.

### A sharp threshold for the number of thermal levels

Under (30), write $\mathcal V=(n/(u\lambda))^3\to\infty$, $C=d\pi^2/45$. Draw the eigenvalue index $j$ with law $p_j$ at time $u$ and put $Y=-u\log(\lambda_j/\lambda_1)$, ignoring any zero eigenvalues. Then
```math
              \frac{Y}{\mathcal V}\longrightarrow 3C,\qquad
                \frac{-\log p_j}{\mathcal V}\longrightarrow 4C               \tag{31}
```
in probability, with exponentially small deviation probabilities for each fixed positive tolerance. Indeed the scaled log moment generating function at $\theta$ near zero equals
```math
        \frac{F((1-\theta)u,n)-F(u,n)}{\mathcal V}
                  \ \longrightarrow\ C\big((1-\theta)^{-3}-1\big).
```
For nonintegral times sandwich the powers between the adjacent integer powers. Apply the exponential Markov bound with small fixed $\theta$ of either sign and use the derivative at zero. The second conclusion follows by (30). Hence
```math
    \limsup \frac{\log g}{\mathcal V}<4C\ \Longrightarrow\ S_g\longrightarrow1,
    \qquad
    \liminf \frac{\log g}{\mathcal V}>4C\ \Longrightarrow\ S_g\longrightarrow0.  \tag{32}
```
For the first assertion the total mass of any $g$ typical levels is bounded by $g e^{-(4C-\epsilon)\mathcal V}$. For the second, at most $e^{(4C+\epsilon)\mathcal V}$ indices have probability at least $e^{-(4C+\epsilon)\mathcal V}$. All typical levels fit in the latter count, and ordering can only improve their total. The statement concerns normalized thermal weights at the selected high temperature. In particular it does not limit how many of the levels are below a fixed physical energy.

The isotropic window $u\ll\beta^{1/80}$ lies very far from any fixed positive physical $t$ at logarithmic bare tuning. There the number of steps is of order $1/a_N$, which grows exponentially in the inverse-coupling reference parameter. Theorem 1 reaches all shrinking physical times using the actual family of weak intermediate fields, with a lower bound in place of the sharp constant.

## 10. A stronger lower bound using repeated local measurements

One can obtain the *full free coefficient as a lower bound* beyond (22), on the actual history when the physical time tends to zero and the number of steps tends to infinity. This requires more than the mutual information comparison, which can lose a constant factor even for Gaussian observations. The key is to estimate a rare agreement in two slabs. A small relative entropy per measured patch by itself does not bound that probability from below. We will use reflection positivity for the lower bound and a uniform estimate over all the selected measurement records for the upper bound.

**Theorem 3.** In the setting of Theorem 1, take $t\to0$ and $t/a_N\to\infty$. At each fixed parent $P$ and for every choice $L_0\le L\le P$ compatible with the given mesh,
```math
                    \liminf (t/L)^3\log Z_L(t)\ \ge\ d\pi^2/45.               \tag{33}
```
In this formula $L$ is a physical side with $L/a_N$ integral. The same conclusion holds with $P$ varying using the uniform fixed-positive-time upper pressure comparison in [Short physical periods, §10](pressure.md#10-an-extensive-bound-by-controlling-changes-locally). For the parent alone it suffices that $\log Z_P(P/4)=O(P^3)$, or a uniform upper bound at any shorter fixed positive time. A matched upper coefficient is not used.

### A bound for a rare agreement

All transfer kernels in this argument are normalized on the parent as in §2. An observation in a slab of width $w$ has a finite list of designated outcomes $\xi$. Other outcomes are allowed. Write $L_\xi$ for the kernel of the slab with the probability of that outcome inserted. These kernels are nonnegative and sum pointwise to at most $K_w$. The reflected measurement uses the adjoint. For positive reference numbers $b_\xi$ consider
```math
 \mathcal A=\sum_\xi b_\xi^{-1}
       \operatorname{Tr}(L_\xi K_q L_\xi^* K_l)/Z_P(P),\qquad
                      2w+q+l=P .                                             \tag{34}
```
Thus $\mathcal A$ is the expected score which is zero on unequal or undesignated outcomes and $1/b_\xi$ on a designated match. Define
```math
        p_\xi^{\rm opp}=
        \operatorname{Tr}(L_\xi K_{P/2-w} L_\xi^* K_{P/2-w})/Z_P(P).
```
Use positive mesh lengths, $l$ even in steps, and take $h$ in mesh steps with $0<2h\le l-(P/2-w)$. Then
```math
      \mathcal A\le
       Z_P(q)\,\frac{Z_P(2h)}{\sqrt{Z_P(P)}}
                    \max_\xi\frac{\sqrt{p_\xi^{\rm opp}}}{b_\xi}.            \tag{35}
```

For the proof put $u_z=K_{l/2}(\cdot,z)$, $v_z=K_w u_z$, which are strictly positive. For $f$ on the final boundary of the slab, Cauchy–Schwarz gives
```math
 |\langle u_z,L_\xi f\rangle|^2
   \le\langle u_z,L_\xi v_z\rangle
        \int |f(y)|^2\frac{(L_\xi^*u_z)(y)}{v_z(y)}\,dy .
```
After dividing by $b_\xi$ and summing, the remaining integral is at most $\|f\|^2$ once the maximum of the first factors is taken. Furthermore
```math
 \langle u_z,L_\xi v_z\rangle
    \le \sqrt{K_{2h}(z,z)K_{2w+2h}(z,z)}
          \,\|K_{l/2-h}L_\xi K_{l/2-h}\|_{\rm HS}.
```
The squared Hilbert–Schmidt norm is at most $Z_P(P)p_\xi^{\rm opp}$, by taking the eigenbasis and comparing the powers $l-2h\ge P/2-w$. The integral of the square root on the right is at most $Z_P(2h)$. Integrating in $z$ therefore bounds the operator norm of $\sum_\xi b_\xi^{-1}L_\xi^* K_l L_\xi$. Pair it with $K_q$ and divide by $Z_P(P)$ to obtain (35). In particular this bound accepts an observation of a short interval with internal randomness, with no inverse bound on the individual kernels.

### Repeating a measurement without an arithmetic restriction on the period

We give a useful elementary form of reflection positivity. Work along any axis on an even periodic Wilson lattice. Reflection through a vertex plane and its opposite gives
```math
                 |\mathbb E[f\,\theta g]|^2
                    \le \mathbb E[f\,\theta f]\mathbb E[g\,\theta g]
```
for real functions on one half. Indeed given the two boundary slices the interior integrals factor into identical reflected copies, since no plaquette straddles the two open halves. This proof allows the tangential weights on each boundary to be split equally. Independent local observation randomness is integrated out first.

Let $f\ge0$ be supported strictly inside an axial interval of width $D$ in mesh steps, with arbitrary transverse extent. On consecutive translates of that interval take $f$ and its reflection alternately. Let $m_{2j}^{\pm}$ be the expectations of the products in $2j$ consecutive intervals starting with either orientation. When $2jD$ fits within the period,
```math
                         m_{2j}^{\pm}\ge(\mathbb E f)^{2j}.                   \tag{36}
```
There is no need to tile the whole circle. For $j=1$ use reflection with the constant function. For $j+1$ still fitting, split the chain of $2j$ intervals between the $(j-1)$st and $j$th. The two lists fit into the two halves, so
```math
         (m_{2j}^\pm)^2\le m_{2j-2}^{\pm}m_{2j+2}^{\pm}.
```
Both new lists start with the original orientation. The shorter keeps the original first cell when nonempty, and the longer starts with the reflection of the original last cell. Translation invariance permits shifting both lists. Set $m_0^\pm=1$. The two sequences with fixed starting orientations are log convex, proving (36). One can first add a positive constant to $f$ and then let it decrease to zero. This proof also gives $m_2^\pm\le(m_{2j}^{\pm})^{1/j}$ for either starting orientation.

In particular for a slab event $\xi$, the probability $p_\xi^{\rm opp}$ is bounded by the larger of the two probabilities of a close reflected pair whose centers are $D>w$ apart, assuming $D\le P/2$ in physical units. This follows by log convexity of
$\operatorname{Tr}(L_\xi K_x L_\xi^* K_{P-2w-x})$ in the gap $x$, using its nonnegative spectral coefficients, between $D-w$ and $P-w-D$. Each close probability is an $m_2^\pm$, using a centered interval of width $D$ with vertex seams. We always take an even number of steps in $D,w$. It can now be bounded by repeating along time and taking the corresponding root in (36). This uses the two reflections differently. Across space we lower bound the expected score of a large array by a power of a one-block expectation. Across time we upper bound the opposite-event probability in (35).

## 11. Measuring both transverse polarizations

In this section coordinates in continuum templates are in units of the intended short gap. We construct one spatial cube of measurement functions. Only finitely many are used for each choice of accuracy, before sending the mesh to zero. All constants in local approximation estimates may depend on that finite choice.

### The Gaussian covariance on a thin slab

Use the continuum Gaussian two-form tested by $\mathcal P$ as in (12), independently for each color. Its magnetic components are the ordered triple $23,31,12$. At spatial momentum $p\ne0$ their covariance at time separation $s$ is
```math
            \frac{|p|}{2}e^{-|p||s|}\,
                         P_\perp(p),\qquad P_\perp(p)=I-\frac{pp^T}{|p|^2}.    \tag{37}
```
Indeed the magnetic block in four-dimensional Fourier variables is $(|p|^2 I-pp^T)/(|p|^2+p_4^2)$, and the one-dimensional inverse transform gives (37). Fourier integrals use $d^3p/(2\pi)^3$. Choose a nonnegative smooth even profile $\chi$ of integral one supported in $(-\sigma/2,\sigma/2)$ with $0<\sigma<1/4$. Take two copies centered $1+2\sigma$ apart. Write $V(p)$ for the scalar coefficient in (37) after averaging both times in the same profile, and $V(p)\rho(p)$ for the average in distinct profiles. On any fixed annulus $0<c_1\le|p|\le c_2<\infty$, $V>0$, $0<\rho<1$ and the functions are smooth. As $\sigma\to0$, $\rho(p)\to e^{-|p|}$ uniformly there.

Take a smooth even real cutoff $0\le\varphi\le1$ inside that annulus. Let $\mathcal T$ be the scalar spatial Fourier multiplier $\varphi/\sqrt V$. A three-component spatial test $f$, extended by zero, gives the magnetic template $\chi(s)\mathcal T f$. On each of the two slabs, restriction to tests supported in an interior spatial cube $\Omega_H$ gives covariance the compression of the multiplier $\varphi^2 P_\perp$ to that cube. Add independent mean-zero Gaussian noise of covariance the complement to identity on the finite-dimensional test space used below. This is permitted since the compressed operator is at most identity. Use separate noise on different slabs and patches and for different colors. The resulting within-slab covariance is identity. The between-slab covariance is the compression of the positive multiplier
```math
                        \mathcal C(p)=\varphi^2\rho P_\perp(p).              \tag{38}
```

Let the outer spatial cube have side $H$ and the concentric interior cube $\Omega_H$ have side $(1-2\alpha)H$, with $0<\alpha<1/4$. This $H$ is only a continuum template size, distinct from the scale monitor of §3. On $\Omega_H$ choose real, orthonormal, piecewise constant vector tests on cells of side at most $\epsilon$. Use a regular subdivision with side at least $\epsilon/2$ for large $H$. Diagonalize the compression of (38) to their span, obtaining $m_H\le C_\epsilon H^3$ modes and numbers $\mu_j\in[0,\rho_{\max}]$, $\rho_{\max}<1$. These are now independent color-vector pairs with identity marginal covariances and cross covariance $\mu_j I$. We can achieve
```math
      \frac{1}{H^3}\sum_{j=1}^{m_H}-\log(1-\mu_j)
              \ \ge\  \frac{\pi^2}{45}-\varepsilon                          \tag{39}
```
for any prescribed $\varepsilon>0$, before accounting for colors.

Here are details of this approximation. The integral of
$2[-\log(1-e^{-|p|})]$ over $\mathbb R^3$ with the stated measure is $\pi^2/45$ by §9. First restrict to a sufficiently wide compact annulus, then choose $\varphi$ equal to one on that annulus with support inside a slightly larger one, take $\sigma,\alpha$ small, and use a finite partial sum of $\sum_{r\ge1}x^r/r$. For each fixed power $r$ the trace of the $r$th power of the spatial compression of $\mathcal C$ divided by $|\Omega_H|$ tends to $\int\operatorname{tr}\mathcal C(p)^r\,d^3p/(2\pi)^3$. Indeed the kernel is smooth and rapidly decreasing. For $r=1$ use its diagonal, and for $r>1$ integrate the cyclic product, holding fixed the differences of the spatial arguments. The fraction of allowed base points tends to one for every finite list of differences and is dominated by one, with an integrable envelope for the product. The compression is trace class by factoring the multiplier with its square root, which has square-integrable kernel when restricted at one end to the finite cube. Replacing the cube by its piecewise constant projection costs at most $C_r\epsilon |\Omega_H|$ in each such trace. The projected kernel is the cell-pair average, with pointwise error bounded by $C_M\epsilon(1+|x-y|)^{-M}$ by the first derivative estimate. Telescope in the cyclic product, including the diagonal when $r=1$. This proves (39) by taking $\epsilon$ small and $H$ large. These limits only choose finitely many templates for each tolerance.

### Cutting off the kernels with a uniform cost

The multiplier $\mathcal T$ and the potentials $\mathrm d^*\Delta^{-1}$, $\mathrm d\Delta^{-1}$ applied to the resulting spacetime templates have rapidly decreasing spatial kernels, uniformly in the sense needed here. More precisely the map from spatial $f$ to any one of these potentials has a spacetime convolution kernel in the spatial variable with all derivatives bounded by $C_M(1+|x|+|s|)^{-M}$. This follows by writing $\Delta^{-1}$ at spatial frequency $p$ as convolution with $e^{-|p||s|}/(2|p|)$ in time, using the compact momentum band bounded away from zero. Put time derivatives on the smooth profile, and integrate by parts in spatial frequency. The same assertion holds for the templates themselves.

Cut off the spatial kernel of $\mathcal T$ smoothly outside distance $\alpha H/4$, equal to the original for distances below $\alpha H/8$. This gives the actual templates, supported strictly inside the outer cube. Keep the noise and modes chosen using the original uncut kernel. The change of template in $L^2$ is at most $C_M H^{-M}\|f\|_2$ for every fixed $M$ by the convolution bound. Similarly truncate the two potential kernels outside spatial radius $\alpha H/2$ and time radius $H/4$, equal to the original on half those radii. Their first derivative error has the same estimate. To verify it, integrate the absolute spatial kernel tail at each fixed time and take the $L^2$ norm in time. Derivatives of the cutoffs cost bounded constants. The adjoint potential and the potential for the complementary projection give exactly the approximations used in (16) for arbitrary superpositions, now with errors $C_M H^{-M}\|f\|_2$. All constants here are for the chosen momentum band, profile and $\alpha$, independent of $H$. Disjoint spatial cells and time spacing $H$ give disjoint supports of the truncated potentials. Reflections permute or change signs of the form components and leave these estimates unchanged.

For the measurements on the intermediate lattice, scale templates by $A^{-2}$ and sample as in §5, including the three spatial orientations with their signs. All curvature components in a given patch are transported to the same center using coordinate paths inside the patch. In addition to the independent noise, apply a common random adjoint rotation with Haar law to the color vectors of that entire patch, independently for each patch and slab. This is an ordinary stochastic observation. It removes the unknown orientation of the tree gauge at the patch center. An independent isotropic Gaussian in color coordinates can be added on either side of this rotation. Spatial reflections of an observation mean pullbacks of the entire rule. A time reflection of the template has the same continuum magnetic limit by evenness and the use of spatial faces.

For clarity, the scale selection here takes $A$ equal to the smallest **even** integer at least $t/a_i$ in §7. Since $t/a_N\to\infty$, we have $A\to\infty$, $q=A a_i=(1+o(1))t$. The upper end of (13) remains valid. Center the measurements on two slabs of widths $w=2\lceil\sigma A\rceil a_i$ with empty gap $q$. Every fine input to the stochastic observations fits inside the slab, by the patch radius in §3. The spatial repeat distance is $D=2\lceil H A/2\rceil a_i$. For the upper bound on simultaneous records below take this same distance $D$ between consecutive time centers. Rounding the dimensions changes each fixed continuum template by $o(1)$ in the sampling argument. The alignments are at intermediate lattice sites, with seams also at such sites. Forward kernels commute with these translations and signed permutations at each step by the construction's block control. Their independent auxiliary variables on disjoint patches may thus be integrated out before reflecting or repeating the tests on the fine lattice.

## 12. Proof of the sharp lower bound

Partition a bounded cube $[-U,U]^d$ into finitely many small equal cubes. Use these cubes as designated bins for each color vector and write $b(C)$ for the probability of a bin $C$ under the standard $d$-dimensional normal. The reference weight of a patch record is the product of its bin weights over the $m_H$ modes. For an array of patch records multiply the patch weights, giving $b_\xi$ in (34). There is no bin for the exterior. In particular $b_{\min}=\min_C b(C)>0$ for this fixed choice.

### The numerator on one spatial cube

At one cube, compare two designated patch records, giving score zero on disagreement and the reciprocal of the common reference weight on agreement. Call its expectation $M_H$. We claim that for each small $\varepsilon>0$ and the choices in §11 one can choose $U$, the bins and then $H$ large so that
```math
                \liminf \frac{\log M_H}{H^3}
                             \ge d\,\frac{\pi^2}{45}-C_d\varepsilon .        \tag{40}
```

First consider two standard normal vectors of dimension $d$ with cross covariance $\mu I$, $0\le\mu\le\rho_{\max}<1$. If $f_\mu$ is their joint density and $\phi_d$ the standard normal density, the expectation of the bin score tends, as bins shrink and then $U$ increases, to
```math
           \int_{\mathbb R^d}\frac{f_\mu(x,x)}{\phi_d(x)}\,dx=(1-\mu)^{-d}.
```
On a fixed cube this is convergence of Riemann sums with strictly positive denominator. The tails are uniform by the Gaussian exponent $-(1-\mu)|x|^2/(2(1+\mu))$. This convergence is uniform in the given range of $\mu$. For a relative rotation of the two color frames sufficiently close to identity, the finite-bin expectations remain uniformly close by continuity. Choose the bin approximation and the rotation neighborhood so the lower bound for each mode is $e^{-\varepsilon/C_\epsilon}(1-\mu)^{-d}$ with $C_\epsilon$ from the mode count in §11, increased to at least one. The probability of the relative rotation neighborhood is a fixed positive number, independent of $H$ and of all cutoffs. Conditional on that rotation, the modes in the uncut Gaussian calculation are independent. Thus this restriction loses a bounded amount in the logarithm for the whole patch.

For the spatially truncated templates the covariance in this two-slab calculation differs from the uncut covariance by $O_M(H^{-M})$ in operator norm. This follows directly from the template estimate in §11 and $\|\mathcal P\|=1$. The least eigenvalue before truncation is at least $1-\rho_{\max}$. On the designated cubes in both records the Gaussian density ratio is thus at least $e^{-C_M(1+U^2)m_H H^{-M}}$ for $H$ large, by the determinant and inverse matrix bounds. All estimates remain valid after the independent adjoint rotations.

To justify the local Gaussian limit at the chosen fixed $H$, pack separated copies of this pair of templates at spacing $6B A$ with $B$ arbitrarily large compared to $H$. The covariance proof of §5 works for the finite list of smooth compact templates and their linear combinations. Its constants may now depend on the fixed list. Use the uncut continuum potentials of those **spatially truncated templates** with the cutoff at $B$ as in (16). Add the independent noise by direct sum followed by a linear map. This proves convergence of the covariance in operator norm to within arbitrary tolerance of the direct sum of the actual continuum pair covariances. Their least eigenvalues are uniformly positive for the fixed $H$ chosen above. Equations (11) and (18) apply to this packing as well, with $m_0$ now the number of whole copies. First increase $B$, then take $b$ large. The average distance in total variation of the single-copy latent laws to the specified continuum law tends to zero in this order by entropy subadditivity and Pinsker. On good boxes the scaled transported measurements agree with the latent linear ones up to $o(1)$ for each fixed template as in (19), after absorbing the center gauge rotation into the independent Haar rotation. The Gaussian bin boundaries have zero mass. Bad boxes affect a vanishing expected fraction by (6).

All actual single-copy probabilities are identical by translation invariance of the gauge law and the local kernels. Hence this average comparison proves convergence of the actual single-patch distribution of the two records, with the second rule reflected in time. The score is bounded for fixed $H$ and bins. We use this convergence only after making those choices. Together with (39) this proves (40).

### Uniform upper estimate on designated records

We need a bound for an entire four-dimensional array, including very unlikely assignments of bins. Use the spatial centers just described with spacing $D$, and alternate reflections along each axis. In each spatial direction take the maximum even count fitting in the parent length. Write $m_s$ for the total number of spatial patches, so $m_s\sim (P/D)^3$. Repeat the records in time at spacing $D$ in either alternating orientation, using the maximum even count $m_t$ fitting in $P$. For a joint assignment $\mathcal B$ of designated records let $b(\mathcal B)$ be the product of their reference weights. For any $\varepsilon>0$ as above, for large $H$ and then sufficiently small $t$,
```math
                   \Pr_P(\mathcal B)\le
                  b(\mathcal B)\exp(C\varepsilon H^3 m_s m_t).               \tag{41}
```
The bound holds for every assignment simultaneously. Here $C$ can be taken numerical by making the approximation errors small enough after fixing the previous constants.

To see this, retain first the records in boxes of §4 whose centers have distance at least $3HA$ from that box's boundary. The fraction discarded is $O_H(A/R)=o(1)$ by volume and the grid spacing. The cost of removing them relative to $b(\mathcal B)$ is bounded using $b_{\min}^{-m_H}$ per discarded record.

For the retained records in a good box use the chart and the Gaussian with energy (7). Under this Gaussian with added noises, the full array of linear observations before the Haar rotations has covariance within $C_M H^{-M}+o(1)$ in operator norm of identity. This follows from the two bounds in (17), with the potentials and template cutoffs of §11, for **one slab per record**. In more detail, for the uncut continuum template of a given record the target squared norm is its projected quadratic form, to which the noise adds exactly the complement to identity. Use the truncated potentials as trial fields for that record and the truncated template for its observation. Their errors cost $C_M H^{-M}$ times the squared norm of the spatial test. The supports of these trials are disjoint across the repeated records by the spatial margins and time spacing. The prelimit errors in (9) and discrete sampling are $o(1)$ times the sum of squared coefficients with $H$ and the finite mode space fixed. Thus the estimate has no extra factor equal to the number of records. This reasoning also works for any sublist inside a single box.

On the designated bins the Gaussian density relative to a product of standard normals is bounded above by $\exp(C_d(1+U^2)\zeta m_H k)$ for $k$ records and $\zeta=C_M H^{-M}+o(1)$ sufficiently small. Use the eigenvalue bound $[1-\zeta,1+\zeta]$ in the Gaussian density formula. Orthogonal rotations of individual records preserve that bound. On the good chart the true measurements differ from the linear ones by $o(1)$ per component as before, uniformly with $H$ fixed. In applying the upper bound we enlarge the bins by that amount. Their single-bin probabilities increase by factors $1+o(1)$ uniformly over the finite list. For the random rotations one may condition on the links first, absorb the center rotation by Haar invariance, then integrate using independent rotations. The resulting upper cost beyond the product reference is at most $\exp(\varepsilon H^3 k)$ by first increasing $H$ and then $b$.

Finally this Gaussian estimate on good boxes controls the full probability even at the exponential precision required here. To make that point explicit write $H_b=\exp((\log\omega)^2)$ for the monitor of §3, and keep $H$ for the fixed template size. Each bad box has an internal unhealthy face, giving an additional $c H_b^2/\omega$ on the right of (8) per such box from the discarded positive terms. Separate the integral according to the good and bad boxes. Drop the retained measurement restrictions in the bad boxes, bound $g$ by one and use the Haar chart comparison on the good ones. Divide by (10). Apart from the Gaussian probability costs just estimated, the excess factor over the reference weights is at most
```math
 \exp(CV\omega^{-90})
 \prod_D\left(1+
  \exp\left[-c H_b^2/\omega+C v_D\omega+
                           k_D' m_H\log(1/b_{\min})\right]\right),
```
where $k_D'$ is the number of retained records in box $D$. The $C v_D\omega$ bounds $-\log z_D$. Since $v_D\le C\omega^{400}$ and $k_D'\le C v_D$, the product has log $o(V\omega^{-90})$. The first factor itself has log $o(m_s m_t)$ by (13). This gives (41), including the initially discarded border records. In contrast, merely subtracting the unconditioned probability that some box is bad would not give (41).

### Returning to the exact transfer

Use the joint score in (34) for the full spatial array with alternating spatial reflections. Conditional on the finest links the observations in the spatial cubes use disjoint random inputs. Integrate them out. The score is a product of reflected copies of one nonnegative function because its bin weight factors. Apply (36) successively in the three spatial directions, with no need for reflections in the gap between the two slabs. The numerator satisfies
```math
                               \mathcal A\ge M_H^{m_s}.
```
For any designated spatial record $\xi$, apply the last assertion of §10 along time. Each of the two possible repeated patterns has $m_t$ copies of that record, with product reference weight $b_\xi^{m_t}$. Equations (36) and (41) give
```math
                         p_\xi^{\rm opp}\le b_\xi^2
                                 \exp(2C\varepsilon H^3 m_s).
```
Use (35) with $h=P/4-\lceil (q+w)/(2a_N)\rceil a_N$, decreasing it by another mesh step if necessary. This is positive, $2h\le l-(P/2-w)$ and $2h\to P/2$ relative to $P$. Alternatively one may take $h$ near $P/8$. In either case the fixed-time upper comparison bounds $\log Z_P(2h)$ by $O(P^3)$, negligible compared with $(P/t)^3$. If using only a bound at $P/2$, log convexity alone does not control a shorter time. In that case one needs an upper estimate at a strictly shorter time, or control of the nearby periods $2h$.

Combining (35), (40) and (41) yields
```math
   \log Z_P(t)\ge\log Z_P(q)\ge
          m_s H^3\left(d\pi^2/45-C'_d\varepsilon\right)-O(P^3)
```
in the lower limit, with the constants and template chosen first. Since $m_s H^3\sim (P/t)^3$, sending $\varepsilon$ to zero proves the parent version of (33). Equation (21) then proves the auxiliary version. This argument obtains a lower bound for the high-temperature trace by forming gauge-invariant information inside the original law, including the effects of unresolved color orientations and of all discarded assignments.

## 13. A route to the matching upper bound

The rest of this note gives a separate upper comparison for review. The new issue is to put the local block rules on an auxiliary circumference that need not divide the period of the parent. A bound for an exactly repeating configuration on the parent would only compare special lengths, which need not be asymptotically dense. We use a change of the connections between *segments* of time on the auxiliary lattice. We keep the sums over discarded variables. This argument is at the paper level and needs particular scrutiny in §§14–16.

**Theorem 4.** On the Wilson histories in Theorem 1, for $t\to0$, $t/a_N\to\infty$ and $0<L_0\le L\le P$,
```math
               \limsup (t/L)^3 \log Z_L(t)\le d\pi^2/45 .                      \tag{42}
```
Here $L/a_N$ is integral. The argument allows $P$ to vary. To see the version at fixed $P$ alone, the simpler finite-volume estimates identified below suffice. The comparison uses no input on the pressure at a different bare coupling. In combination with (33) it locates both the thermal pressure and the exponential rate of the number of occupied levels on this ultraviolet range. This result, if used, needs the same represented histories as Theorem 1. It is independent of the calculation at the unequal couplings in §8.

For the rest of the proof use the following conventions.

* At fixed $P$, a level with parameter $b$ and box side $P/a_i$ has at most $\exp(C b)$ sites for all sufficiently large $i$, by §3. For varying $P$ apply this site count only to the auxiliary boxes of §17 whose physical sides are bounded independently of $P$. On the larger tori we use per-site estimates throughout.
* At a transition $i\to i-1$ use fine steps $a_i$ as units and $L_b=a_{i-1}/a_i\le\omega$. Write $X$ for the finer links, $Y$ for the coarser ones. As in [Short physical periods, §4](pressure.md#4-reading-one-step-in-a-fixed-gauge) use a separate tree gauge in every $L_b$-block, with its center fixed. Internal tree links are identity. Background fine links $h_e(Y)$ are identity inside each block and the corresponding coarse link on crossings. All densities in the conditional comparison are invariant under the removed gauges, by covariance and the restriction to gauges fixing the centers. All points on the cut surfaces below are between blocks in this decomposition. We may work with nontree links throughout a single conditional integral. Their Haar volume in the original measure is product Haar.
* A coarse face is exceptional if its chord is at least $u_Y=H^{1/8}/\sqrt b$, using the fine parameter. Mark its embedded base site. Also mark initial sites of nontree links failing the following test in the tree gauge:
```math
       X_e=\exp(A_e) h_e(Y),\qquad |A_e^\alpha|<u_X=H^{4/5}/\sqrt b
                              \text{ in every color coordinate}.             \tag{43}
```
Links outside the given chart fail. A marked site counts just once. We designate the union of the two sorts of sites by $J$. Thresholds changing $b$ to the neighboring $b_i$ with $b_{i+1}/b_i\to1$ may be tightened by a fixed factor if necessary. We always specify the thresholds in the transition's own units.
* A walk has length the sum of periodic maximum distances between successive sites. On a large side length, a permitted pair has at most $C b^8$ distinct sites of $J$ on every walk of length at most $b^{82}$. The constant may be enlarged a fixed number of times in comparisons. The imposed condition on $Y$ alone is stronger. Connect its marked sites at distances at most $b^{105}$. Every such component must have at most $C b^{5/4}$ sites. We always use the latter condition for parent conditional probabilities.
* In the **large period** case each side in fine units is at least $b^{130}$. Additive terms are truncated at path length or reading radius $b^{40}$, and the gas of exact covers keeps supports with cover number at most $b^{40}$. We use $b_j^{40}$ at level $j$ when forming its own density. The coordinates of an incident face needed in flag tests change a radius by at most one. In the **smaller period** case the sides are at least $\omega^{D_0}$ with $D_0$ a sufficiently large fixed integer, and we only integrate where $J$ is empty. The additive truncation is at $\omega^4$ and the gas is one. The scale of the smallest side determines which comparison is used throughout a transition, even on its parent.

We recall the following local estimates from [Short physical periods, §4](pressure.md#4-reading-one-step-in-a-fixed-gauge). In neighborhoods free of marks the fine chords are at most $C u_X$, and prediction and frame choices are unique on their smooth minimizing branches. Derivatives through order two of the predictions cost a fixed power of $\omega$. Conversely a failed link test in (43) forces a fine face of chord greater than $H^{3/5}/\sqrt b$ or an observation error greater than this value in a neighborhood of radius a fixed power of $\omega$. This statement holds for **each** allowed choice of the primitive site and edge tags, since the proof uses the contrapositive with the same choices. These facts follow by local path interchanges to put the data in a chart, then differentiating the constrained frame and prediction minima. The tighter $Y$ test here implies the coarse regularity needed in that argument.

In a regular neighborhood there is also the pointwise estimate
```math
 b|A_e|^2\ \le\ \omega^{C}
    \left(\sum_{p\ {\rm near}\ e} \beta' d_p^2+
                 \sum_{f\ {\rm near}\ e}\beta'|Y_f Q_f(X)^{-1}-I|^2\right) .    \tag{44}
```
The neighborhoods have radius at most $\omega^C$ for a fixed $C$. Indeed if all the indicated chords and errors are at most $z$, an axial frame makes the fine patch links $O(\omega^C z)$ from identity by interchanging steps. The frame score compared to the identity trial bounds each minimizing frame by another polynomial factor. The same holds for the predicted and observed bonds. Putting the rooted trees back gives the coordinate bound $O(\omega^C z)$, with the chart Lipschitz constant. Here all needed chords and errors in a regular neighborhood are $O(\omega^C u_X)$, within the range of this argument. The square of the maximum is bounded by the sum of squares. The identical argument in the forward direction bounds a prediction error by a power of $\omega$ times the maximum of the local $|A_e|$ and the coarse chords. We use both estimates on regular annuli.

### The local densities

On the parent write the normalized density at level $j$ as
```math
                     W_j(Z)=\exp(c_j V_j-S_j(Z))g_j(Z)
```
where $V_j$ is the number of vertices. The constant includes all the volume normalization. In particular $c_N=-\log Z^{\rm bare}(P)/V_N$ with $Z^{\rm bare}(P)$ the original equal-sided partition function. Form $\widehat W_j$ on any compatible rectangle using the same constant per vertex, the indicated truncation of the additive terms and the short exact covers. At level $N$ keep the original bare terms. These definitions transport only local functions, as follows.

Paths and regular sets have specified anchors. Truncate the rows before squaring. The selectors can read no farther than $O(\omega^2)$ because every chord is at most two. For the signed terms one may split an activity equally over anchors in its inventory and combine identical translated supports with the same inventory. The split cannot create another compatible term from that same support since the supports must be disjoint. The support bound and the translation permutations of the labels in [RG/Activities, lines 83–122](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Activities.lean#L83-L122) justify these absolute regroupings. A retained set of cover number $l$ lifts about its anchor inside radius $C\omega^2 l$ by the connected cover. Replace each lifted term by its translate on the new period. The internal reads, including flag tests, can be evaluated by any extension of the local data to the parent. The support and derivative budgets remain valid. In particular the sum over terms at a site with weight $\exp(100l)$ times the sup norm is at most one for the gas. The gas on the new period uses exactly its own set of flags. Only the retained finite-range functions enter this prescription.

The two additive truncations have absolute errors per site bounded respectively by $e^{-b^{38}}$ and $b^{-M}$ for every fixed $M$, at large $b$. This follows by the weighted path and support bounds as in [Short physical periods, §3](pressure.md#3-why-a-mild-volume-dependence-helps). The latter bound also holds per *changed link* for differences of the discarded additive terms in the original density, by summing the exponential tail from that link. At the adjacent coarser level the same bounds with slightly lower exponents hold. In using the smaller-period convention, the coarser level may have side only $\omega^{D_0}/L_b$ in its own units. Choose $D_0$ larger than all fixed powers needed for local supports, with room for this factor.

The object whose integral is needed is the positive density on its permitted domain
```math
             \widehat\mu(X\mid Y)=
                   \frac{\widehat W_i(X)\,K_i^\Lambda(X,Y)}
                        {\widehat W_{i-1}(Y)} .                               \tag{45}
```
Here $\Lambda$ denotes the new shape. The kernel uses the same local tag choices and final noise densities as on the parent. Positivity of the individual factors and the meaning of the error on the gas are checked next. Outside the permitted domain in the integral we set the integrand to zero.

## 14. Signed covers in a local comparison

We give the estimates explicitly because the cut-and-rejoin argument uses a different geometry from a full repetition. The rectangle construction and the absolute exact-cover induction are those of [Short physical periods, §§2 and 5](pressure.md#5-a-direct-relative-estimate-for-the-signed-factor). The facts needed from the construction are the following.

At threshold $t_b$ use cells of lengths in $[q,2q]$ on each axis with $q=\lceil C_*/\sqrt{t_b}\rceil$. Call a cell bad if it contains a plaquette of chord above $t_b/C_{**}$. Merge touching closed cells into bounding rectangles, repeating until the rectangles are disjoint. A resulting rectangle with $h$ original cells has side lengths at most $2qh$. Its enclosing boundary plaquettes are all small. Such a rectangle can be filled with all chords at most $t_b$, preserving its boundary and exterior. The same statement holds with a different small threshold in place of $t_b$, changing $q$ accordingly. To recall why global form matters, a small-plaquette boundary on a four-dimensional rectangle admits a component gauge and then simultaneous lifts of its face holonomies to the compact simply connected cover of the identity component. This uses flatness in the component group, simple connectivity of the boundary $S^3$ and $H^2(S^3;Z)=0$ for the finite central kernel $Z$. One extends across successive two-, three- and four-cells of the coarse grid with bound $C/q^2$, by the controlled cubical extension in the cited proof. The only homotopy groups of the cover needed in those extensions are $\pi_1,\pi_2$. Choose $C_*$ large, then $C_{**}$ large. The same filling works for the exterior of a grid rectangle in a larger torus if all exterior links are free to choose. Lift the boundary, set the other unassigned coarse edges to identity, fill cells in increasing dimension, project and undo the gauge. There is no lifting requirement on an entire preassigned torus.

For a permitted field each bad cell is within $\omega^C$ of a site of $J$ by the local regularity estimate. One marked site can serve only boundedly many cells. For $Y$ on the adjacent scale use its own marked face sites. In both cases any walk of length $b^{80}$ visits only $O(b^8)$ different bad cells, counting cells by their corners. Indeed detour by $O(q)$ per cell to a nearby mark until a fixed larger multiple of $b^8$ cells has been visited. This would contradict the walk bound, or for $Y$ its stronger component bound. The conversion between the two mesh units costs at most a factor $\omega$. The constants in this paragraph can absorb any fixed number of relaxations of the walk threshold.

No list in the rectangle merging exceeds $C b^8$ bad cells. The first crossing would contain at most twice that many and would have all corners in a box of diameter $O(q b^8)$, visitable in order at cost $O(q b^{16})$. This also ensures a consistent nonwrapping lift in every merge. Next join the final rectangles at distances at most $b^{44}$. Each cluster again contains at most $C b^8$ original bad cells, as a connected subcluster just reaching the threshold could be visited by doubling a tree between rectangles and visiting the corners, at cost $O(b^{44} b^8+q b^{16})$. Its diameter is $O(b^{52})$ and it occupies, counting only its rectangles, at most $C q^4 b^{32}\le C b^{33}$ sites.

Each retained short gas term reads within diameter $O(\omega^2 b^{40})$. A nonzero term reads a flag, so the short sum factors over the separated clusters. Call the factors $g_C$. For each,
```math
                            g_C\ge e^{-b^{35}} .                               \tag{46}
```
On the parent, keep this cluster and repair the others. The full gas is at least $\exp(-b^{34+o(1)})$ on the resulting field since repairing the last cluster makes it one. Indeed changing $k$ links costs at most $C b k$ in $\log W_i$ by the last independent noise likelihood, or by the bare action. It costs at most $k b^{1+o(1)}$ in the additive action by the weighted support bounds. Thus the same bound applies to the change of $\log g_i$. The contribution from covers with any long term after repairing the other clusters is bounded by $C b^{33} e^{-100 b^{40}}$ by selecting one such term at one of the remaining flags and summing possible completions absolutely. Only sites of the retained rectangles can be flagged. This proves (46).

On a different large period, first embed the local cluster data in the parent. A box of radius $2b^{56}$ contains only $O(b^8)$ bad cells since any larger list up to the first violation could be visited at cost $O(b^{64})$. Choose a grid rectangle around the cluster at radius between $b^{55}$ and $b^{56}$ whose boundary is clear of bad cells and has room for all clusters meeting the smaller radius. For instance exclude shells of width $O(q)$ near each bad cell from the possible radii and round the faces to grid planes. Retain the interior, transplant to an unwrapped parent box and fill the exterior as above, respecting the first and last intervals and subdividing the remaining long directions with lengths in $[q,2q]$. All flags near the chosen cluster and all of its short reads are unchanged. Retained neighboring rectangles may be repaired separately. The resulting parent short factor is exactly the one on the auxiliary lattice, proving (46) there as well. When using $b_{i-1}$ all these scale comparisons have slack, since $b_{i-1}/b_i\to1$.

For the full gas on the parent, a long term of cover length $l>b^{40}$ can interfere with short supports in at most $C(1+\omega^2 l/b^{44})$ clusters. Traverse its connected covering balls by a doubled tree. Distinct potential contacts are separated by at least $b^{44}/2$. In affected clusters the total absolute sum for any remaining subset of flags with extra excluded sites is at most one, by the induction at the first uncovered flag. Compared with the short product, (46) costs at most $\exp(l)$ per long term. Summing arbitrary sets of long terms gives a relative error at most $\exp(V_i e^{-99 b^{40}})-1$. At fixed $P$ this is enough for a log error at most $e^{-b^{36}}$ for large $b$. In all volumes it gives the upper log error $V_i e^{-99 b^{40}}$. The uniform lower estimate follows next.

For arbitrary $P$ we give the details of the lower estimate, following [the deletion proof in Short physical periods, §10](pressure.md#a-deletion-bound). Thicken each cluster by $b^{44}/10$ to a set $N_C$. For each long label $\alpha$ of cover length $l_\alpha>b^{40}$ and support $A_\alpha$ let $F_\alpha$ be its one-step enlargement, and set
```math
           S_\alpha=F_\alpha\cup
                 \bigcup_{C:N_C\cap F_\alpha\ne\varnothing}N_C .
```
All the short terms of a cluster lie inside $N_C$. Decompose a collection of long terms into connected sets $D$ for intersection of $S_\alpha$. For each such $D$ assign weight $z_D$ equal to the product of its long terms times one factor for each $N_C$ it touches. That factor is the short sum covering the remaining flags and avoiding the occupied supports, divided by $g_C$. A zero term or a collision of original supports gives weight zero. Summing first over the short terms proves that the full gas divided by the short product is the partition sum $\Xi$ of disjoint sets $S(D)=\bigcup_{\alpha\in D} S_\alpha$ with weights $z_D$. Combining equal supports and inventories first gives finite sums, by the absolute budget.

For $l(D)=\sum_{\alpha\in D}l_\alpha$ the preceding contact count gives $|z_D|\le\prod_{\alpha\in D}e^{l_\alpha}\|u_\alpha\|_\infty$, where $u_\alpha$ is the long weight function. We have $|S_\alpha|\le C b^{220}l_\alpha$ since $N_C$ has diameter $O(b^{52})$. Put $\epsilon=e^{-b^{37}}$. The support budget gives
```math
       \sup_x\sum_{\alpha:x\in S_\alpha}
                       e^{3l_\alpha}\|u_\alpha\|_\infty\le\epsilon .
```
Indeed the actual long support must come within one step of $x$ or of the unique $N_C$ containing it, costing only a polynomial number of possible sites. Summing the same weights over neighbors of $\alpha$ costs at most $C b^{220}l_\alpha\epsilon\le l_\alpha$. The rooted tree bound thus gives $\sup_x\sum_{D:x\in S(D)} |z_D|e^{l(D)}\le\epsilon$. Explicitly bound a connected set by rooted spanning trees with distinct labels, giving each label weight $e^{2l_\alpha}\|u_\alpha\|_\infty$. Induct on height, bounding child branches by the exponential series for unordered children. Ordering distinct children contributes a factorial before the disjointness constraint is relaxed. The bound at a root is its weight times $e^{l_\alpha}$, by the neighbor estimate. Sum over eligible roots.

For a site set $U$ restrict $\Xi(U)$ to $S(D)\subset U$. Separating the possible member containing $x\in U$ gives
```math
       \Xi(U)=\Xi(U\setminus\{x\})
          +\sum_{D:x\in S(D)\subset U} z_D\Xi(U\setminus S(D)).
```
Here subset permits equality. Inductively the ratio to the first term differs from one by at most $\epsilon$. Indeed deleting the other sites costs at most $(1-\epsilon)^{-C b^{220} l(D)}\le e^{l(D)}$, starting with $\Xi(\varnothing)=1$. All sums are positive and the absolute log error for the full volume is at most $2V_i\epsilon$. This proves the required uniform lower estimate.

We will also use this **one-sided variant**. Suppose a field has an arbitrary additional set of flags in a region far from all the sparse clusters retained above, separated by more than $b^{60}$. A second field removes those additional flags and keeps the sparse flags and all their short reads fixed, with no new flags. Then on the parent the gas of the first field is at most $\exp(V_i e^{-b^{35}})$ times the gas of the second field. In fact the short sum covering the extra flags has absolute value at most one with any long terms fixed. The argument charging long terms to the unaffected sparse clusters works verbatim, using (46) only there. This does not require a lower bound on a signed sum in the dense region.

For cutting and rejoining on a permitted domain, only the short sum itself is used. It is positive by (46) and independent of regular coordinates varied at distance at least $b^{60}/2$ from the marks. To see that its product is preserved when exchanging separated groups of frozen data, one may group flags directly by joining them at distances $\le b^{43}$. Short terms near different groups have disjoint supports. Every group and all its reads have diameter $O(b^{52})$ by the walk bound. Thus the short exact-cover factors are carried with the group when its field data are exchanged. No logarithm of an individual factor for this alternative grouping is required.

## 15. A conditional estimate on the original parent

Here the posterior is the *original* normalized law
$\mu_i(X\mid Y)=W_i(X)K_i^P(X,Y)/W_{i-1}(Y)$,
with the gauge from §13. This identity holds for each fixed $Y$ by the pointwise push identity. We will use both a lower and an upper bound on the integral of (45) on the parent.

**Lemma.** If every marked component of $Y$ at connection distance $b^{105}$ has size at most $C b^{5/4}$, the posterior probability of at most $2b^8$ marks on every walk of length at most $b^{82}$ is at least $\exp(-V_i e^{-b^5})$ for large $b$. Also, if $Y$ has no marked site, the posterior probability of $J=\varnothing$ is at least $\exp(-V_i b^{-M})$ for every fixed $M$ and large $b$.

**Proof.** In the first assertion select the union $U$ of **all** components at distance $b^{82}$ of size at least $b^8$. In the second select all marks. Write $h_0=|U|$ and consider a nonempty selection. All remaining marks are at distance greater than $b^{82}$ from $U$. For the first assertion the number $k$ of selected sites due to $Y$ is bounded by
```math
                           k\le C h_0 b^{-27/4}.                             \tag{47}
```
Indeed a component of size $h$ is visited along a doubled spanning tree of length $O(b^{82}h)$. Divide the walk into pieces of length at most $b^{105}/2$, at most $C(1+b^{-23}h)$ pieces. Each meets at most $C b^{5/4}$ sites due to $Y$. Sum using $h\ge b^8$. For the second assertion take $k=0$.

We shall replace $X$ near $U$ by small random perturbations of a background. There is no requirement to change $Y$ in the conditioning. A temporary comparison field $\bar Y$ is needed because planting $h_e(Y)$ at an exceptional coarse face could leave a fine flag. Construct it as follows. Use the rectangle repair of §14 at threshold $C_{**} u_Y$ in the coarse lattice, starting with cells containing a face of chord strictly above $u_Y$ and marked in $U$. Cells have side $O(b^{1/4})$. Touching lists meeting the selected marks have size at most $C b^{5/4}$, since a first violation would have diameter $O(b^{1/4}b^{5/4})$ in coarse steps and the corresponding marks would be in a single component of $Y$. Unselected exceptional faces cannot touch any of these rectangles. Repair them, keeping the rest of $Y$ fixed. The number of coarse links changed is at most
```math
              C b\, (b^{5/4})^3 k \ \le\ C h_0 b^{-2}.                       \tag{48}
```
In fact the total number of original bad cells is $O(k)$ and the fourth powers of the list sizes sum to at most the cube of the maximum size times that total. The comparison field has chords at most $C_{**}u_Y$ near the selected sites and throughout the repairs. All changes lie within $b^3$ fine steps of $U$. At equality $u_Y$ there is no need to repair a face. Use the rectangles for the strict exceedances. The construction uses fixed $Y$ and fixed $U$, so one can make a single choice of the repairs in this comparison.

Let $D$ contain $U$ and all fine blocks meeting these repair rectangles, including the endpoint blocks of changed links. It has at most $C h_0$ sites by (48) and the analogous site count, since conversion costs at most $C\omega^4$. In particular it remains far from unselected marks. We replace nontree links in a neighborhood of $D$ by arbitrary values
```math
                X'_e=\exp(A'_e)h_e(\bar Y),\qquad |A'_e|<b^{-1/2}.           \tag{49}
```
Tree links remain identity. The replaced set will have size at most $h_0\omega^{C'}$ and its outer boundary will lie in a regular annulus. We explain its choice, including how to handle the boundary energy.

Remove the constant normalizers in the likelihood and write the remaining part as an average of $\exp[-\kappa\beta'\sum_f |Y_f Q_f^{-1}-I|^2/2]$ over the primitive tags. It lies in $(0,1]$. All factors outside fixed polynomial neighborhoods in $\omega$ of $J$ have deterministic predictions and can be pulled out. All remaining random factors near $U$ can be taken together in one expectation separate from those near the unselected marks, since they read disjoint primitive draws. Use their negative log as one nonnegative cost of the inner region. Equivalently include *all* factors within a sufficiently large polynomial distance of $U$ in that expectation. All further likelihood factors in the annuli below are deterministic. Use as the other nonnegative costs the direct clipped face terms, or the bare terms. We can ignore old nonnegative row squares when their anchors are replaced. The discarded tails and the other additive terms need only a local difference estimate. Truncating at $\omega^4$ costs $b^{-M}$ per changed link. The remaining nonsquare terms at affected anchors cost at most $b^{-1/2+o(1)}$ each as in §3.

Choose an annular width $w_0=\lceil\omega^{C_0}\rceil$ large compared with all local reads just described, including a second enlargement for (44). Let $E_j$ be the sum of the designated costs in the $j w_0$ neighborhood of $D$, including the entire inner expectation. Count a direct cost by its face base and a deterministic likelihood cost by its embedded bond base. For $j$ from one up to any fixed power of $\omega$,
```math
               c h_0 H^{6/5}/\omega^C \ \le E_1\le E_j
                       \le C b h_0\,\omega^{C'} .                             \tag{50}
```
For the lower bound use the failed tests in $U$ other than the $k$ sites charged to $Y$. Thin greedily to a subset of cardinality at least $c h_0/\omega^C$ with disjoint witness neighborhoods. Each requires a fine face or an observation error above $H^{3/5}/\sqrt b$. The cost per face is at least $c H^{6/5}/\omega$, including above the clipping threshold. For observation errors the alternative holds for every choice of tags. Charging the direct costs first, the same lower bound holds after averaging the exponential likelihood since the total cost was bounded below uniformly. For the upper bound each face and bond costs at most $C b$, including the log of a normalized likelihood average, and the neighborhood has at most $C h_0(1+jw_0)^4$ sites. The upper exponent $C'$ can depend on the chosen range of $j$.

For a tentative replacement through radius $(j+1/2)w_0$, all old costs of $E_j$ are included in the region inspected anew. Include all direct and likelihood costs through that radius even if an individual term happens to be unchanged. Also include all such terms and row anchors whose reads meet the replaced links, extending the boundary by the maximum reading radius. At the new field their total is bounded by
```math
     h_0\omega^{C'} H^{1/4}+C b\,\#\{f:Y_f\ne\bar Y_f\}
                   +\omega^{C_1}(E_{j+1}-E_j) .                             \tag{51}
```
Here $C_1$ is independent of how many annuli are tried. Indeed deeper inside use the forward chart estimate with background $\bar Y$ and (49). The direct and row costs are bounded by a fixed power of $\omega$ times $1+b u_Y^2$, including at changed coarse faces. The prediction is deterministic there because the new fine patches are regular in the background $\bar Y$. Substituting the actual output $Y$ for $\bar Y$ in the likelihood costs at most $C b$ per changed coarse bond. No tag distribution is changed by this substitution. Near the outer boundary $Y=\bar Y$ and any old link still used is regular. Direct, row and likelihood costs there are bounded by a polynomial in $\omega$ times $1+b u_Y^2$ and the sum over nearby old $b|A_e|^2$. The latter sum is controlled by (44), the lower clipped quadratic coefficient and the deterministic likelihood penalty on that annulus. Summing uses local multiplicity at most a fixed power of $\omega$, independent of $j$. With $w_0$ chosen large enough, the inputs for this last bound lie strictly between the two radii of $E_j$ and $E_{j+1}$. This proves (51). Changes of selectors are included in the anchor radius. In the new interior and across the outer boundary every new fine chord is $O(\omega^C u_X)<t_b$, so no new flag is created. All old flags in the selected region disappear.

Take $1\le j\le\lceil\omega^{C_1+3}\rceil$. Some such $j$ satisfies
```math
              \omega^{C_1}(E_{j+1}-E_j)\le E_j/4.
```
Otherwise growth over these annuli would exceed $\exp(c\omega^3)$, inconsistent with (50). The constants $C'$ in the preceding bounds are now fixed. The first two terms of (51) are $o(E_j)$ by (48), (50). The same holds for the nonsquare and truncation errors. Outside the replaced region the sparse flags, their clusters and all their short reads remain unchanged. This uses the separation $b^{82}$ and the fact that a walk of length at most $b^{82}$ through unselected marks lies in just one original component. The one-sided comparison of §14 bounds the old gas by the stated negligible factor times the new gas. In the second assertion the new gas is one. We have proved, for every replacement in (49) at this choice of radius,
```math
                     \mu_i(X\mid Y)\le \exp[-c h_0 H+V_i e^{-b^{35}}]\mu_i(X'\mid Y) .          \tag{52}
```
The term $H$ in this display is the monitor. Omit the volume term for the second assertion, where the new gas is one. No Jacobian for an optimal replacement map is needed.

For fixed $U,j$ integrate in the original nontree product Haar measure. For each unchanged exterior, average (52) over the product set (49). Its Haar mass is at least $e^{-h_0\omega^{C''}}$ by local volume and the cardinality bound. Integrating the old variables in the selected event costs at most one in Haar mass. In the first assertion the image field satisfies the desired walk bound. Unselected marks contribute at most $b^8$, since a walk of length $b^{82}$ through them visits only one unselected component. The new links pass (43) except possibly at blocks meeting changed coarse links, and the marked sites of $Y$ may also remain. On one such walk these exceptional sites can be traced to at most $C b^{5/4}$ original marks of $Y$, all within $b^{82}+O(b^3)$ of the walk's start, hence in one component of $Y$. The cell-count bound in (48) costs at most $C b^{19/4}\omega^4$ fine sites per such mark. Their total is $O(b^6\omega^4)=o(b^8)$. This accounts also for the coarse marks themselves.

Thus the integral of the new density over the selected images is bounded by the probability of this walk event. Bound the old mass by summing over collections of separated components of size at least $b^8$. Indeed the number of connected sets of size $k'$ containing a prescribed site is at most $(C b^{328})^{2k'}$ by encoding a doubled tree in the distance-$b^{82}$ graph. Thus the sum of weights $e^{-c h_0 H/2}$ over nonempty collections is bounded by
```math
       \exp\left(V_i\sum_{k'\ge b^8}
                    (C b^{328})^{2k'}e^{-c k'H/2}\right)-1.
```
Absorb the number of possible $j$ into the cost per selected site before this count. The exponent of the exponential displayed above is at most $V_i e^{-b^6}$. For the empty selection the walk bound already holds. Including the volume term in (52) once, the whole posterior mass is at most $\exp(V_i(e^{-b^{35}}+e^{-b^6}))$ times the probability of the walk event. This proves the first assertion, including components winding round a cycle.

For the second assertion, after the replacement the event $J=\varnothing$ holds, since all marks were selected, $\bar Y=Y$ and (49) passes (43). Thus each bound includes the mass of this event as a factor. Absorb the number of $j$ into the cost per selected site. Summing over all subsets, including the empty case, gives $1\le(1+e^{-cH/3})^{V_i}\Pr_{\mu_i}(J=\varnothing)$, which proves the claim.

**Consequence.** On the parent with the stated conditions on $Y$, the integral of (45) over the permitted domain has absolute logarithm at most $V_i e^{-b^4}$ in the large-period case and $V_i b^{-M}$ in the smaller-period case, for arbitrary fixed $M$ at large $b$. For the lower bound include the walk event in the first assertion, respectively all fields with no marks. For the upper bound use the normalized parent conditional integral. The errors follow from §14 and the additive tails. In the smaller-period case $Y$ is everywhere mild, and both gas factors on the domain equal one.

## 16. Changing the period of a conditional integral

Write $I_\Lambda(Y)$ for the integral of (45) with the permitted restriction of §13. The restrictions on the sites of $J$ may be relaxed by fixed factors in the large-period case. We shall prove the upper bound
```math
 \log I_\Lambda(Y)\le
   \begin{cases}
      C|\Lambda|\, e^{-b^3} &\text{large period},\\
      C_M|\Lambda|\, b^{-M} &\text{smaller period}.
    \end{cases}                                                              \tag{53}
```
Here $|\Lambda|$ counts vertices at level $i$. The three spatial sides divide $P$ in mesh units, and the temporal side $T$ can be arbitrary subject to $T\le P/4$ and integrality in coarse steps. For the large-period statement assume that the coarse face sites marked at the tighter threshold $u_Y/(10 C_{**})$ satisfy the size condition $C b^{5/4}$ at connection distance $b^{110}$ in fine units. For the smaller-period statement take every coarse chord less than $u_Y$. In this proof all side lengths are at most the parent length. The size of $D_0$ required in the smaller-period case depends only on fixed polynomial powers in the one-step regularity estimates.

### The elementary change at two cuts

Suppose two cuts perpendicular to the same axis have disjoint wide neighborhoods in which the prescribed coarse fields are identical after translation. Work with products of (45) over disjoint tori if needed. Slice between $L_b$-blocks. At the two cuts transpose the outgoing segments, keeping their orientations. We only use this operation on complete cross sections, with the same transverse directions. After transposition the outer ends of the neighborhoods and all marked data beyond them stay attached to their own segments. We also allow the equivalent operation of exchanging two prescribed interior intervals bounded by pairs of such cuts. The coarse data inside the two exchanged intervals may differ. The total integral before these operations is at most the total afterward times
```math
         \exp(C V_{\rm tot}\epsilon_b),\qquad
         \epsilon_b=e^{-b^4}\ \text{or}\ b^{-M}                              \tag{54}
```
in the respective cases. On the right enlarge the walk threshold by a fixed factor in the large-period case. The same bound applies to any number of disjoint transpositions performed at once if the neighborhoods have the stated separations. Here $V_{\rm tot}$ is the number of fine vertices on all the rings in the operation. The claim involves an inequality of integrals over permitted fields, without assuming that one of the two restrictions has probability one.

Here are the details of the comparison. In the large-period case take a band of half-width $b^{74}$ at each cut, rounded within a block, with agreement in the corresponding bands and an extra margin of the same width. Require separation of distinct cuts at least $b^{115}$ along the rings. In the two bands being compared use common relative coordinates. Include the union of their marked sites inside the bands and the two outer ends, taking for the ends all sites in the outer quarters of the bands. Join at distances at most $5 b^{60}$ and freeze all nontree links based within $b^{60}$ of these sets and all exterior coordinates. No component meets both ends. Indeed a simple chain of more than $C b^8$ intermediate marks would visit the first $C b^8$ within length $O(b^{68})<b^{82}$, contrary to the two walk restrictions if $C$ is chosen large enough. Thus near the last site of one end a chain of marks can penetrate only $O(b^{68})$. Distinct enlarged components are separated by at least $3b^{60}$. Outside the bands no common coordinate system is needed.

In the new pairing use the old left data and the other right data. In relative coordinates this transposes the frozen variables in the two right-end components and leaves the left-end components in place. Components touching neither end may stay with the left. Use the same pairing on the appropriate end data where the bands join their segments. A site passing (43) ranges over its own coordinate cube if it is unfrozen. This is independent of all other link values in tree coordinates. The union of marked sites is preserved by the frozen permutation and by the integration over all the regular cubes. Indeed the common $Y$ fixes all the chart centers there and the coarse marks. The cube domains in the two bands agree. A short walk after the exchange can meet at most one cut neighborhood and sees there only the union of the two old sets of marks. More explicitly project its list of visited sites onto the coordinate interval across this cut and restrict it to the sublists lying in each old ring. Each sublist on the side from which its fields came, with the available part of the common band, embeds isometrically along that coordinate for these distances. Its ordered length does not increase by deleting other visits, using the triangle inequality. A fixed multiple of the old walk threshold therefore suffices. Away from all bands the old bound holds. No count grows with the number of disjoint cuts. The same construction in reverse recovers the union and the frozen permutation uniquely in each pair.

The density comparison first uses the common free origin $A_e=0$. The truncated additive terms, the Haar Jacobians at the origin and the coarse terms in the denominators give the same product before and after. Every summand either stays with one segment, or inside the common bands sees at most one of the two separated frozen choices. Volume constants have the same total. Short gas products are unchanged by §14. Nontrivial primitive tag averages are confined to marked neighborhoods, and separate if their primitive variables are disjoint. Chains of overlapping primitive neighborhoods have diameter at most $b^{10}$ by the same walk argument. Therefore the nondeterministic likelihood factors also stay with one choice, and the remaining deterministic factors are local. All these claims persist for the nonadditive factors as the free links vary, since no such neighborhood touches a free link. A free link is far from every flag. In particular, there is no need for an estimate on derivatives of a signed cover sum.

For the free integrals one needs approximate independence of the two ends of a band. Use the potential $\Phi$ equal to the truncated additive action minus the log likelihood and the log Haar Jacobian on the free coordinates. Terms independent of the free variables are subtracted at the common origin. For each pair of bands the four potentials thus obtained have the form $\Psi,\Psi+f,\Psi+g,\Psi+f+g$, where $f$ and $g$ have gradient supports separated by at least $2b^{60}$. All four combinations are regular near every free coordinate, on the closed coordinate boxes as well. Here only bounded local reads are used for the mixed difference. In particular distinct bands do not interact in the free integral. The conditional convexity calculation of [Short physical periods, §4](pressure.md#conditional-convexity) applies unchanged. It gives
```math
  \nabla^2\Phi\ge c b\omega^{-p}I,\qquad
  \max_j\big(|\Phi_j|+\textstyle\sum_k|\Phi_{jk}|\big)\le C b\omega^p           \tag{55}
```
for a fixed $p$. To see the powers, the leading face and predictor derivatives in that calculation control the squared variation by a factor inverse polynomial in $\omega$ using the tree paths and prediction covariance. Their negative errors and those of the other derivatives are $b^{1/2+o(1)}$. Row sums of the leading derivative squares cost $b$ times a fixed power of $\omega$ by the path moments and patch derivative estimates. Thus the weaker bounds $b^{1/2},b^2$ there can be sharpened as in (55). The derivative range is at most $C b^{40}$ on the large bands, with a harmless extra power of $\omega$ if a support radius is used in a different convention.

Here are details on the uniformity of (55). Constants in this paragraph are independent of the band lengths and all frozen values satisfying the stated regularity. Throughout, $C\omega^C$ denotes a polynomial upper bound with fixed exponent. In a box about a free edge $f$ containing its two endpoint trees and any crossing prediction, there are at most $C\omega^C$ links. At the identity, integrate an infinitesimal variation $v$, extended by zero on frozen links and tree links, along coordinate paths from a corner. With the sign chosen for the left gauge action this gives a potential $\varphi$ with
$\|v-\partial\varphi\|_\infty\le C\omega^C\max |dv|$ in the box. Adjacent path interchanges contribute one curl each. Along the two trees joined by $f$ the integral of $v$ is just $v_f$. If the two centers differ, the derivative of the crossing prediction on $\partial\varphi$ is exactly their potential difference by covariance. Its derivative norm is polynomial by the pinned frame Hessian bound in [§4 of the pressure note](pressure.md#conditional-convexity). For the same center the potential difference vanishes. Thus $|v_f|$ is bounded by a polynomial times the maximum curl and the relevant prediction derivative in this box.

In the local blockwise gauge the differential errors of the face and prediction maps from these flat values are at most $b^{-1/2+o(1)}$ in operator norm, by the regular cube size and the second derivative estimate there. Squaring and summing counts any one box coordinate at most $C\omega^C$ times by the local radii. The resulting error $b^{-1+o(1)}\|v\|_2^2$ is absorbed. This gives the inverse-polynomial coercivity of the derivative squares in (9) of the pressure note. That equation has prefactor at least $c b/\omega$ and a negative error of at most $b^{1/2+o(1)}$, which proves the lower bound in (55). For the upper bound the residual terms of (9) obey the same absolute row bounds as there. The leading squares have derivative row and column sums at most $C\omega^C$ before multiplication by $b$. For the path rows use their length moment bounds after summing the polynomial numbers of anchor and derivative positions against half the exponential weight. For the predictor use the polynomial local multiplicity just proved. Their products have row sums at most $C b\omega^C$. For the first derivatives the residual factors are bounded by $b^{-1/2+o(1)}$ on regular slots, and the other terms have the same polynomial summation bound. All estimates hold with fewer free coordinates, since a variation is extended by zero and no deleted derivative is needed away from its read set. Taking one exponent larger than the finitely many polynomial exponents proves (55) for the two indicated truncations.

For completeness the bound used here on the log of the crossed ratio of free integrals is
```math
      C b^3 v_{\rm band}\,
           \exp[-\tau\,\operatorname{dist}(\operatorname{supp}\nabla f,
                                         \operatorname{supp}\nabla g)] ,      \tag{56}
```
where $v_{\rm band}$ counts band sites. Interpolate by $\Psi+s f+r g$ in the unit square, a convex combination of the four potentials. The mixed derivative of log integral is the covariance of $f,g$. For a potential with Hessian at least $\lambda_*>0$, absolute Hessian row bounds $K$ and range $r_*$, the weighted Neumann argument of [Short physical periods, §4](pressure.md#a-bound-after-integration) gives covariance at most $(2/\lambda_*)e^{-\tau D}\|\nabla f\|_2\|\nabla g\|_2$ for gradient separation $D$ provided $K(e^{\tau r_*}-1)\le\lambda_*/2$. That argument integrates by parts on the product of coordinate intervals. The weight on derivative index $j$ is $\exp(\tau\,d(j,\operatorname{supp}\nabla f))$. Here take $\tau=b^{-45}$, so (56) is smaller than $v_{\rm band}e^{-b^4}$. This proves (54) in the large-period case after integration on each stratum of the union of marked sites. The map on frozen Haar coordinates is a measure-preserving permutation. Preserving the unions ensures that different strata do not overcount the target integral.

In the smaller-period case no marks occur. Use $r_*\le C\omega^4$ after the indicated truncation and $\tau=\omega^{-2p-7}$, increasing $p$ to dominate all patch radii as needed. Take end bands separated in the common chart by at least $\omega^{2p+10}$, and take total half-width $\omega^{2p+12}$. Only the end portions and exteriors need be frozen. Then (56) is $O_M(v_{\rm band} b^{-M})$ for every fixed $M$. Take $D_0>2p+20$. All tests and restrictions are preserved without relaxation. This proves the second case of (54). The use of the short additive truncation before changing the cuts is important for these smaller bands.

### First dispose of the spatial repeats

For each spatial axis with length dividing the parent length, take the appropriate number of disjoint copies, then join them into one extended ring. The backgrounds at all the cuts agree by repetition. Any permutation of the continuations is a product of two involutions. On a cycle with indices modulo its size one may compose $j\mapsto-j$ and $j\mapsto1-j$. Thus two sets of disjoint transpositions suffice, with a constant number of walk relaxations. The seams are separated by the full original width of the ring. In each application the new rings are rectangular tori, since only the connections of whole equal cross sections are changed. Taking the root of order the repetition count converts (54) to an error at most $C\epsilon_b$ per site of the smaller period. Do this along the three axes successively. It remains to handle a field $Y$ on a circle of length $T$ with all transverse sides $P$.

The exceptional $Y$ component condition is preserved on lifting, with the minor radius slack in the hypotheses. Indeed a connected set up to the first violation of the size cap at radius $b^{105}$ has diameter $O(b^{107})$ much smaller than every short period. Its projection is injective there. This reasoning also applies with fixed factors in the size cap.

### Replacing the given background on a temporal interval

Suppose $Y,Y'$ on the time circle differ only in an interval of length at most $3T/4$, leaving a common arc of length at least $T/4$, up to adjustments of a bounded number of coarse steps. Assume the indicated sparse condition on both, with connection radius $b^{110}$ in the large case. Put $q_0=\lfloor P/T\rfloor$. Pack $q_0$ consecutive copies of $Y'$ in the parent ring, cutting at the center of their common arc. Fill the residual length, less than $T$, by an excursion along that common arc and back, repeated a bounded number of times. More precisely use half the residual length in coarse steps, rounded down, split into at most a fixed number of pieces of lengths at most $T/16$ in physical units, and for each go that many steps forward and retrace them. If necessary add one stationary step. In a retracing use reversed temporal links inverted, and in a stationary step copy the spatial slice and put the temporal links at identity. Every coarse face is thus copied up to orientation and conjugacy or has identity holonomy. In particular the filling makes no new large chords.

Use the identical filling for the packing of $Y$. The two parent backgrounds satisfy the hypotheses of §15. To verify the large case, project any component up to a first violation of a fixed enlarged cap back onto the original short circle by following its folds. Distances can increase by at most a bounded number of coarse steps from rebasing faces under reversal. A reversed time face moves its base by at most one such step. The projected marked sites therefore lie within a component at the original larger connection radius. Their multiplicity in this projection is bounded by a numerical constant, because the component diameter is $O(b^{107})$ and the number of folds is bounded. This proves the assertion including near the two joins. The smaller case retains the strict chord bound.

Compare $q_0$ independent short rings with background $Y$ together with the packed parent with background $Y'$. Exchange all the differing intervals of the short rings with their respective packed counterparts, using (54) at their two ends. Place those ends in the common arc with distance of order $T$ left on both sides for the identical neighborhoods. This is possible since the width of a band is a vanishing fraction of $T$ in fine steps, in both regimes. After the exchange the short rings carry $Y'$ and the parent carries the packing of $Y$. The lower and upper comparisons in §15 apply to these two parent factors, respectively. Taking the $q_0$th root gives
```math
                    I_T(Y)\le e^{C\epsilon_b |\Lambda_T|}\, I_T(Y')          \tag{57}
```
with the permitted relaxation on the right. We used $P/q_0\le2T$. This packing keeps the error proportional to the relevant volume even when almost all the parent fields have at least one mark in the smaller-period regime.

### A static background suffices

First in the large case make $Y$ everywhere mild. Use the rectangle repair of §14 in coarse coordinates at threshold $u_Y/2$, selecting all coarse faces above $u_Y/(2 C_{**})$. The assumed tighter cap bounds the number in each touching list by $O(b^{5/4})$ as in (48). The resulting repair rectangles are disjoint and have diameter less than $b^3$ in fine units. Select them by whether the time of their center is in the first or second half of the period and perform the two families successively. Each change stays inside an arc of length at most $3T/4$. At every step the set of sites with chords at least $u_Y$ is a subset of the original set, so the weaker cap sufficient for (57) holds. The smaller case already has this regularity.

Now a mild field can be made static in at most three further applications of (57), without choosing a spatial gauge. Let $s$ be the number of coarse time steps. Starting at zero go forward $\lfloor s/2\rfloor$ steps and retrace to zero, inserting a stationary step at the turning point for odd $s$. This preserves the first half and changes just the second up to rounding. Next replace the excursion beyond $\lfloor s/4\rfloor$ by a stationary portion at that slice. Finally hold that slice throughout. At each stage one interval of length at most $3T/4$ changes and all plaquettes remain mild by the same pullback calculation as in the filling above. The final field is a fixed spatial slice $\eta$ repeated in time with identity time links. This operation does not contract the original field through a path of topologically trivial connections.

### A normalization at every integer length

Let $s,p$ count the coarse steps of the short and parent times. Take $p$ copies of the static ring of length $s$ and reconnect them into $s$ rings of length $p$. This is possible using segments of length at least $s/4$ in both decompositions for large $s$. Here is an integer construction. On an interval of length $sp$ place the two subdivisions into rows of length $s$ and columns of length $p$. A row totally inside a column can be assigned to it. For each column boundary strictly inside a row, take that row and the two adjacent rows. These triples are disjoint since $p\ge4s$. If the portion of the middle row on the left has length $r$, distribute the total length $s+r$ among the three rows as equally as possible in integers. In each row assign that amount to the left column and the complement to the right one. Both pieces have length at least $s/4$ for large $s$. This redistributes the pieces preserving all row and column sums. The concatenations in the rows and columns now differ only by a permutation of the continuations of these segments.

The field is static, so all the cut neighborhoods agree. Apply (54) twice using the two-involution factorization. Take the $p$th root. The permuted rings at the end are parent rings with the prescribed static field, and their relaxed integral is bounded above by §15. This gives (53) for the static field. Combining with (57) and the spatial comparisons proves (53) as stated. The number of enlargements of the walk count is bounded by a fixed constant. Neither the number of copies nor divisibility of the temporal period enters the final bound.

## 17. Upper comparison down to a power of the logarithm

Return to the unnormalized pressure notation $p$ of (21), with physical lengths. Let $\Lambda$ have temporal side $s\le P/4$ and spatial sides $s_j$ in $[s,P]$ dividing $P$. At some level $m\le N$ assume that all four lengths are even multiples of $a_m$ and
```math
 \omega_m^{D_0}\le s/a_m,\qquad
 \max_j s_j/a_m\le\omega_m^{D_1},\quad
  v\le s/3,\qquad p(v)-p(P)\le a_m^{-4},                                    \tag{58}
```
where $D_1>D_0$ is any fixed constant and $v$ is a positive even multiple of $a_{m-1}$. For the use of the elementary chessboard argument below require that the sides of $\Lambda$ are even multiples of $a_{m-1}$ as well. This will be imposed in the choices of $s$ below. Let $V_\Lambda=s\prod_j s_j$, the physical volume. Write $\widehat W_m^\Lambda$ for the smaller-period truncation at level $m$ and integrate it only on fields with every face chord at most $H_m^{1/10}/\sqrt{b_m}$. Denote the resulting integral by $I_m^\Lambda$. We claim
```math
                 V_\Lambda[p(\Lambda)-p(P)]
                              \le \log I_m^\Lambda+o(1) .                    \tag{59}
```
All errors here tend to zero as $m\to\infty$ under (58), independently of $N\ge m$.

### The auxiliary good probability

Start with the actual bare Wilson law at shape $\Lambda$ and generate all intermediate fields down to level $m$ by the local forward kernels. These are defined because the patches fit. We record explicitly how the estimate on the parent controls the necessary exceptional events on the new torus. This part uses [Short physical periods, §6](pressure.md#6-regularity-on-an-auxiliary-shorter-torus), with the following parameters.

At each level $i\ge m$ put $\ell=a_{i-1}$. Tile each shape into cells of side $\ell$, using reflection at the seams. The four lengths of $\Lambda$, and $v,P$, are even multiples of $\ell$. For any single test $F\in[0,1]$ of the finest links strictly inside a cell, write $p(\Lambda;F)$ for pressure with the product of its reflected copies in every cell. Interpolating the four lengths between $v$ and $P$ gives
```math
 \ell^4[p(\Lambda;F)-p(\Lambda)]
   \le\Theta\ell^4[p(P;F)-p(P)]+(1-\Theta)\ell^4[p(v)-p(P)],
 \quad
 \Theta=\prod_{x\in(s,s_1,s_2,s_3)}
                    \frac{1-v/x}{1-v/P}\ge(2/3)^4.                         \tag{60}
```
The product includes repeated coordinates. Indeed on each axis the test-inserted integral is the trace of a power of a slab operator times its reflected adjoint. Its log is convex in the number of repetitions. Apply this on successive axes and use unmarked pressure monotonicity to bound each branch with some side equal to $v$ by $p(v)$. On the last term in (60), $\ell^4 a_m^{-4}\le\omega_m^4$ for all $i\ge m$.

Take $F$ to be the conditional probability of one level-$i$ face exceeding $H_i^{1/10}/\sqrt{b_i}$, given the finest links. The dependence margin in level-$i$ steps is $O(J_i+1)=o(L_b)$ by the schedule's logarithmic cost inequality, as in the cited argument. Different cells use disjoint auxiliary variables, and reflections about the level-$i$ grid preserve the laws. On the parent, every failed test in the full reflected pattern costs at least $c H_i^{1/5}/\omega_i$ in the direct term. There are at most $\omega_i^4$ level sites per cell. The bound $g_i\le1$, the other terms in §3 and $\log\mathcal Z\ge-C V_i\omega_i$ show that
$\ell^4[p(P;F)-p(P)]\le -H_i^{1/6}$ for sufficiently large $i$. This bound is unaffected by testing another orientation. Thus (60) gives a negative bound $-c H_i^{1/6}$ on the left.

For prescribed distinct sites on the new torus, the joint probability that each is a basepoint of one such exceptional face is bounded by $\exp(-c H_i^{1/8} h)$ for $h$ sites. Thin greedily to a fraction $\omega_i^{-C}$ separated by several cell widths, and choose the orientation at each retained site. Shift the cell grid by level-$i$ steps to fit at least half the retained tests strictly inside distinct cells, using the margin $o(L_b)$. Apply the chessboard estimate to the conditional probabilities. This follows by Schatten Hölder on the cyclic product of slabs, repeating each slab and its adjoint alternately, and iterating in all four directions. Divide by the same unmarked partition function. The full reflected bound in each selected cell enters with power the reciprocal count of cells, giving the stated joint estimate after summing over choices. For $i>m$ also include the initial sites of final draws with error above $H_i^{1/10}/\sqrt{b_i}$ at the step from $i$ to $i-1$. The analogous bound follows by conditioning on the predictions, using independence, the fixed positive penalty and the polynomial normalizer of the noise. For lists of both types retain the larger sublist and sum over the types. The embedded draw uses the initial site of its bond. Constant multiplicities of orientations are harmless.

Call the resulting sites exceptional at level $i$. Join them at distance $b_i^{115}$. With probability tending to one simultaneously over all levels, every component has at most $b_i^{5/4}$ sites. Indeed a larger component has a connected subset of size $\lceil b_i^{5/4}\rceil$, and one can count such sets by doubled trees as in §15. The starting site costs at most $e^{C b_i}$, and the powers of $b_i$ per step are absorbed by $H_i^{1/8}$. At levels where $s/a_i<b_i^{130}$ require **no** exceptional sites. There the total site count at level $i$ is at most $b_i^{525}$ for large $i$ by (58) and fixed $D_1$. A union bound suffices. The failure estimates are summable uniformly from $m$ onward because $b_{i+1}-b_i$ is bounded below by a positive constant.

These events imply the restrictions in §13 and (53) with the desired tightened thresholds for $Y$. In fact each failed link in (43) has a witness among the exceptional sites within a fixed polynomial distance in $\omega_i$. Each marked coarse face is exceptional at the adjacent level for large $b$. A walk of length $b_i^{82}$ can see exceptional sites of only one component in each of these two sets. The number of nearby marked sites is therefore bounded by $C\omega_i^C b_i^{5/4}<b_i^8$. The stronger coarse cap uses only the coarse set. At a smaller-period step the adjacent coarser level is also smaller-period, since $s/a_i$ grows by a factor at least three per step and successive $b_i$ ratios tend to one. In particular the terminal restriction in (59) holds.

### Integrating the conditional densities

Multiply all the factors in (45) from $m+1$ through $N$ by $\widehat W_m^\Lambda$. At all common levels the densities cancel. There can be just one change in truncation convention. At that level the smallest length in its own units is between $b_i^{128}$ and $b_i^{130}$ at large $i$. The additive difference of the two truncations costs $O_M(b_i^{-M})$ per site. Since all faces there are healthy both gas values are one. This contributes $o(1)$ in total even with $b_i^{525}$ sites. At the bare level the product is thus, up to this error, the exact joint density of the auxiliary law times $\exp(V_\Lambda[p(\Lambda)-p(P)])$. If $m=N$ this statement holds directly.

Integrate on the good intersection from the finest level downward. At each step it suffices to retain the permitted pair restrictions and the coarse cap since the good event implies them all. Dropping other restrictions only increases the integrals. In particular the requirements on final draws can first be integrated out with upper bound the full likelihood. Apply (53) pointwise for every permitted coarser field. Where a coarser field fails the cap the integrand under that restriction is zero. Summing the errors uses the bound $e^{C b_i}$ for volumes in the large-period case and $b_i^{525}$ in the smaller-period case, with $M$ chosen greater than 530. This gives an $o(1)$ total. The mass of the original good intersection tends to one, so (59) follows.

### A first recursion

Take $s_k=4a_k$, $R_k=s_k^4[p(s_k)-p(P)]$. For all sufficiently large $k\le N$ we have
```math
                         0\le R_k\le\omega_k^{Q},\qquad Q=4D_0+100 .         \tag{61}
```
We may take $D_0$ larger before fixing $Q$. For this recursion the terminal bound needed in (59) at equal sides $s=s_k$ is
```math
                       \log I_m^\Lambda\le C\omega_m^5(s/a_m)^3.             \tag{62}
```
Here $s$ divides $P$, so use full repetition on the parent. The smaller-period density on a repeated field is exactly the repeated product, as all its terms are local. Keep the original link coordinates and hold a strip of thickness $10\lceil\omega_m^4\rceil$ on both sides of each period cut at its repeated value. Integrals over the different interiors factor because the truncated additive action and the healthy-face restriction have range below the strip thickness. The gas is one on this restriction. Thus the conditional integral at fixed strip on the short torus is the repetition-count root of the integral on the parent with that strip fixed in every box. This assertion includes factors depending only on the strip. On the restricted fields the latter is bounded above by the original normalized marginal density of the strip times $\exp(V_m b_m^{-M})$.

For $m<N$ a marginal on $k'$ links is at most $\exp(C\omega_m k')$ since the last likelihood is a mixture of independent noise densities, each with maximum at most $C b_m^{d/2}$ by integrating a small ball in its normalizer. For $m=N$ a single-link conditional density with all other links fixed is at most $C b_m^d$. Indeed the log weight has Lipschitz constant $C b_m$ in the local metric, so a ball of radius $1/b_m$ about a maximum supplies the bound. Conditional averaging and the chain rule give the same product estimate for marginals. Taking roots and integrating the strip now gives (62); the resulting truncation cost is negligible by (58). For the bare law alone, the same argument with a fixed width strip and no restriction gives
```math
                       R_k\le C\omega_N(s_k/a_N)^3                           \tag{63}
```
without any auxiliary hypotheses. If the strip covers the whole short box the marginal bound on all the links suffices.

For backward induction start with $k=N$ in (63). Assuming (61) at $k+1$, take $v=s_{k+1}$ and the first $m\ge k+3$ in the numerical schedule such that
```math
       A_*=s_k/a_m\ge\omega_m^{D_0},\qquad A_*\ge L_k R_{k+1}^{1/4},
                        \quad L_k=a_k/a_{k+1}.
```
The second condition is exactly $p(v)-p(P)\le a_m^{-4}$. By minimality and $L_j\le\omega_j$ we have $A_*\le C\omega_m^{Q/4+3}$. Since $b_m=b_k+s_0\log(A_*/4)$, this implies $\omega_m/\omega_k\to1$ uniformly. When $m\le N$, (58) holds at equal lengths with a fixed $D_1$ large enough, including the extra integrality at $a_{m-1}$. Apply (59) and (62). When $m>N$ use (63), with no fields taken past the cutoff. Either way $R_k\le C\omega_m^5 A_*^3+o(1)\le\omega_k^Q$ at large $k$, since $3Q/4+14<Q$. This proves (61).

## 18. The remaining Gaussian determinant on the short cylinder

We need more precision than (62) at the final scale. Use $b=b_m$, $\omega=\log b_m$, $\beta'=\beta_m$ as before. Choose a fixed integer $D$ sufficiently large, to be specified below, and let
```math
            A=s/a_m\in[\omega^D/2,\,2\omega^{D+2}],\qquad
            B=s_j/a_m\in[A^6,A^7]\quad(j=1,2,3)
```
with common integer spatial side $B$. All constants in the following polynomial bounds are independent of $m,N$. The terminal estimate is
```math
             \frac{\log I_m^\Lambda}{A B^3}
                      \le \frac{2d}{A}\Phi(A,1)+o(A^{-4}).                   \tag{64}
```
We give the details of the cancellation of the row determinant. Discarding the row squares altogether would change the pressure at bulk order.

### The symbol on curls

On the full lattice take the Fourier matrix $\mathcal M(k)$ of the linearized form (7) with no interior cutoff. It acts on six face components and is scalar on color. We use the convention that each face value is stored on a positive orientation at its base vertex. Changing the base in a reflected slot gives a lattice translation in the symbol. For $k\in[-\pi,\pi]^4$,
```math
 c/\omega\le\mathcal M(k)\le C\omega^2,\qquad
        \|\partial^\alpha\mathcal M(k)\|\le C_\alpha\omega^{2+|\alpha|}.
```
Use the absolute path moments. At $k=0$ it differs from identity by at most $C_M b^{-M}$ for every fixed $M$. In the determinant estimate we can add $I-\mathcal M(0)$ as a constant matrix to make this equality exact, at cost $O_M(\omega b^{-M})$ per face in log determinant by the spectral lower bound. This convention will be used for the following scalar function.

Write $\Pi(k)$ for the orthogonal projector onto the image in two-forms of exterior multiplication on one-forms by the vector $(e^{ik_j}-1)_{j=1}^4$. For $k\ne0$ it is the exterior multiplication times its adjoint divided by $4\sum_j\sin^2(k_j/2)$. Set
```math
     f(k)=\tfrac12\log\det\big(I+\Pi(k)(\mathcal M(k)-I)\Pi(k)\big),
                             \qquad f(0)=0.
```
For $0\le|\alpha|\le6$ and $k\ne0$ there is a fixed $p_0$ with
```math
                       |\partial^\alpha f(k)|
                           \le C\omega^{p_0}|k|^{1-|\alpha|}.                \tag{65}
```
Indeed derivatives of the projector cost $C_\alpha |k|^{-|\alpha|}$. The middle factor vanishes to first order with the stated coefficient bounds. For degree zero compare the log along the line to the identity using the inverse matrix norm $O(\omega)$. Positive derivatives of log determinant are sums of traces of products of inverse matrices and derivatives of the perturbation. Each differentiated perturbation of order $j$ costs $C\omega^{C}|k|^{1-j}$. This proves (65) with a fixed finite $p_0$. In particular $f$ is Lipschitz.

For a temporal twist angle $\theta$ take the time frequencies $(2\pi l+\theta)/A$, $0\le l<A$. The average of $f$ over these frequencies, integrated in the three remaining continuous frequencies, differs from the full integral by at most $C\omega^{p_0}/A^5$, uniformly in $\theta$. Indeed the Fourier coefficient at nonzero time index $j$ of the spatial integral is $O(\omega^{p_0}|j|^{-5})$. Cut off smoothly at radius $1/|j|$ around zero. The small ball costs $O(\omega^{p_0}|j|^{-5})$ by (65) in four dimensions. On the complement integrate by parts six times in the temporal variable. The $L^1$ norm of the sixth derivative including the cutoff is $O(\omega^{p_0}|j|)$ by the same bound. The coefficients are absolutely summable, and the shifted time average retains only multiples of $A$. Replacing the continuous spatial frequencies by a regular periodic grid of spacing $2\pi/B$ costs another $O(\omega^{p_0}/B)$ by Lipschitz continuity. Choose $D>2Q+p_0+100$. Both errors are $o(A^{-4})$.

### Passing between open and periodic faces

Relative to the direct Gaussian with unit stiffness, the change in log integral on a fixed box is minus one half the log determinant of the face form restricted to the image of the linear curl. This follows by changing variables from tree coordinates to an orthonormal basis of that image. The Jacobian cancels in the ratio. In a time cylinder with a twist the same calculation applies using (25) for the unit-stiffness form. The image there is the full image of the twisted curl. To see this, subtract a vertex gradient to kill nonseam temporal links and the initial spatial tree. The spatially constant part of the remaining temporal seam at the root can be subtracted because adding a spatially constant vector to every temporal seam link has zero curl. This sets the root seam coordinate to zero as in (25). The vertex subtraction is possible successively on a tree. The twisted covariant gradient followed by the curl is zero since the background is flat.

On a box with some open directions use the rows with anchors at distance at least $3r_0$ from those cuts. Compare this restricted determinant to the one obtained by restoring periodic directions of the same lengths. Both log determinants per site differ by at most
```math
                    C r_0\log(2+\omega)/R_{\min},                            \tag{66}
```
where $R_{\min}$ is the smallest open side. Indeed extend open face arrays by zero on missing faces. The two curl images contain a common subspace of curls of edge arrays vanishing within $10r_0$ of the cuts. On this subspace the two quadratic forms agree, before the optional negligible constant adjustment of the symbol. Its codimension in each image is at most the number of excluded edge coordinates, bounded by $C r_0$ times volume divided by $R_{\min}$. This follows by spanning the whole image with the interior and omitted edge columns. The eigenvalues lie in $[c/\omega,C\omega^2]$. In an orthogonal decomposition with the common subspace first, factor the determinant by the Schur complement. Its eigenvalues stay in the same interval, by the minimizing formula for the lower bound and the diagonal compression for the upper bound. This proves (66). The common subspace argument also works with the temporal twist, which is left intact throughout.

For a spatially periodic cylinder diagonalize the fixed orthogonal twist $\operatorname{Ad} h$ over the complex numbers. In the tree gauge of §8 the background is spatial identity with one seam $h$ per time circle. Parallel transport of a curvature across this seam acts by the same adjoint twist. In an unwrapped chart a signed slot is therefore exactly a translated linear curl component with the corresponding twisted boundary condition. In particular the six-by-six symbol is the same as above at the shifted frequencies, as follows also by extending an edge array to the temporal cover with holonomy $\operatorname{Ad}h$. The ordinary real determinant is the determinant of this complexification, counting all color eigenvalues. For a zero frequency with no image the determinant contribution is one. Thus (65) and (66) give the row contribution per site
```math
                         -d \int f(k)\frac{d^4k}{(2\pi)^4}+o(A^{-4})          \tag{67}
```
uniformly in $h$. The integral is over the full frequency torus.

### The parent normalizer

Use the lower comparison (10) at scale $m$ with box sides between $R_*= \lceil A^{10}\rceil$ and $2R_*$. The proof applies with any such fixed power of $\omega$ in place of $R$. Tracking its errors gives $O(V_m(\omega^{10}/R_*+b^{-1/3}))=o(V_m A^{-4})$. In particular the Gaussian variance, tail and boundary-volume estimates in that proof only require polynomial powers of $\omega$. The row contribution on these open four-boxes again has value (67) by (66) and ordinary Riemann sums at spacing $O(1/R_*)$.

Here is the direct Gaussian contribution on a four-box. Let
```math
        A_0'=\frac{(2\pi/\beta')^{d/2}}{\operatorname{vol}G},
        \qquad
        J_0=\int\log\left(4\sum_{j=1}^4\sin^2(k_j/2)\right)
                                                \frac{d^4k}{(2\pi)^4}.
```
It is $3\log A_0'-dJ_0$ per site up to $o(A^{-4})$. The tree-fixed integral has $3+O(R_*^{-1})$ independent group coordinates per site. As in (26), use the path singular bases in four directions. For one color and a nonzero frequency tuple, with $r$ nonzero indices, the transverse curl-square eigenvalue $\lambda(k)=4\sum \sin^2(k_j/2)$ has multiplicity $r-1$. Converting tree coordinates to transverse volume gives also the factor $\det(D_{00}^*D_{00})^{1/2}$, with the rooted vertex gradient on this four-box. Its square is the product of nonzero vertex Laplacian eigenvalues divided by the number of vertices. This follows by the adjugate of the vertex Laplacian, whose zero vector is constant after normalization. Thus for the bulk modes $r=4$ the net exponent of $\lambda(k)$ is $-(4-1)/2+1/2=-1$. The missing planes and normalization of the constant vector cost $O((1+\log R_*)/R_*)$ per site. The log singularity in the Riemann sum costs at most this much as well, by the bound $C/|k|$ on its gradient away from zero. This proves the direct contribution. Combining with (67) and the lower comparison gives
```math
      -c_m\ \ge\ 3\log A_0'-d J_0
                 -d\int f(k)\frac{d^4k}{(2\pi)^4}-o(A^{-4}).                 \tag{68}
```
The convention for $c_m$ removes the constant volume term before normalizing, so $-c_m$ is the log integral per vertex of $e^{-S_m}g_m$.

### The terminal integral

On the restricted terminal field all faces are healthy, all selectors are one and the gas is one. Open just the three spatial cuts, dropping positive direct terms and row anchors that are not interior with respect to these cuts. Keep the temporal circle and its holonomy $h$. Terms other than the direct and row squares are negligible by §3. Equation (24) puts the remaining fields in the time-tree chart. Since all lengths are fixed powers of $\omega$, expanding every retained scaled curvature and transport in that chart costs at most $b^{-1/2+o(1)}$ per term after the coefficient sums. This estimate is uniform in $h$ by unitarity, using the flat background with that twist. The Haar Jacobian has the same small log error per link. The Gaussian integral obtained by extending the chart variables to the full linear space is an upper bound up to those errors. This argument uses the restriction to small chords and has no high-action remainder.

Its row part is (67). The Maxwell part is bounded above by (26) at trivial twist and equal couplings. Per site its value is
```math
                  3\log A_0'-dJ_0+\frac{2d}{A}\Phi(A,1)+o(A^{-4}).
```
To check the linear term use the identity
```math
 \int_{-\pi}^{\pi}\log(2\cosh y-2\cos z)\frac{dz}{2\pi}=y\quad(y>0),
```
obtained by the power series for $\log(1-e^{-y+iz})$. Thus the integral of the dispersion $\gamma_1$ over the spatial Brillouin zone is $J_0$. In (26) use $\log(2\sinh(A\gamma/2))=A\gamma/2+\log(1-e^{-A\gamma})$. The spatial multiplicity is two off the coordinate planes. The missing modes and Riemann errors cost $O((\omega+\log B)/B)=o(A^{-4})$ by the same gradient bounds as in §9. The root holonomy is integrated with probability Haar and costs nothing in the upper bound. Adding the normalizer (68) proves (64).

## 19. Choice of the terminal mesh

To prove (42), if $t/a_N<\omega_N^D$ use Theorem 2 directly in the isotropic case. Indeed the side $L/a_N$ is at least a constant times $1/a_N$, and every fixed power of $\omega_N$ is $o(\beta_N^{1/80})$. Rounding time to adjacent steps changes the leading asymptotic by a factor tending to one. Otherwise take the first $m$ with $t/a_m\ge\omega_m^D$ among the sufficiently large levels, so $m\le N$ and $m\to\infty$. Let $s$ be $t$ rounded **down** to an even multiple of $a_{m-1}$. Then
```math
          s/t\to1,\qquad A=s/a_m\in[\omega_m^D/2,\,2\omega_m^{D+2}]
```
by the mesh ratio bound. Choose the last $j$ with $4a_j/a_m\ge A^6$, setting $B=4a_j/a_m$. Then $B\le A^7$ eventually, $\ell_*=4a_j$ divides $P$ and $\ell_*=Ba_m\to0$. The spatial side $\ell_*$ is an even multiple of $a_{m-1}$ and eventually smaller than $L_0$. Choose $v=4a_k$ with $k$ the first index such that $4a_k\le s/4$. We have $k<m-1$ for large $m$, and $v>s/(4\omega_m)$. Thus (61) implies
```math
              a_m^4[p(v)-p(P)]\le 4^4 \omega_m^{Q+4}A^{-4}\to0 .
```
The hypotheses (58) and its extra integrality hold with $D_1$ fixed sufficiently large. Apply (59), (64) and (30) to the temporal side $s$ with spatial sides $\ell_*$. They give
```math
                p(s,\ell_*,\ell_*,\ell_*)-p(P)
                      \le \big(d\pi^2/45+o(1)\big)s^{-4}.                   \tag{69}
```
The additive $o(1)$ error in (59) is harmless because $(\ell_*/s)^3$ tends to infinity. By monotonicity of the normalized trace, then coordinate pressure monotonicity at the integral length $s$, we get
```math
 \log Z_L(t)\le\log Z_L(s)\le
       s L^3[p(s,\ell_*,\ell_*,\ell_*)-p(P)] +(s/L)\log Z_L(L).
```
The last term is negligible by the fixed-positive-time upper comparison. Alternatively compare at an equal-sided $4a_k<L_0/4$ in (61) held fixed and use the transfer absorption from [Short physical periods, §9](pressure.md#9-the-normalized-physical-trace). This proves (42).

If using the full comparison, (31) and (32) now hold also with $\mathcal V=(L/t)^3$ under the hypotheses of (33) and (42), including at fixed $P$. Indeed the same limit then applies at each time $(1-\theta)t$ in the exponential moment calculation. The log count threshold is $4d\pi^2/45$ in units of $\mathcal V$. The condition $t\to0$ remains essential throughout this calculation.
