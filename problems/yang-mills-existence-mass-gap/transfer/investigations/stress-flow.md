# Recovering the local stress from the Wilson trace anomaly

## What this gives

The trace of a conserved stress tensor misses every massive spin-two polarization in its **two-point** function. A product of two trace insertions can recover the physical stress. For the named November Wilson construction the coefficient of this product can be determined, including its logarithmic suppression. This resolves the short-distance activation issue in the [earlier graded-shear manuscript](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/graded-shear.tex). The resulting statements concern the continuum of that particular run. The arguments below are mathematical proofs on paper using the cited inputs. They have no accompanying proof in Lean.

Use $\hbar=c=1$ and fix the reference length $L_0$ of the tuning. Lengths and energies inside powers, logarithms and cutoff inequalities below are numerical values in units $L_0$ and $L_0^{-1}$ respectively. Write $H$ for the physical Hamiltonian, $\Omega$ for the vacuum in a single phase, $m=\inf\operatorname{spec}(H|_{\Omega^\perp})$, and $P_s=\mathbf1_{[0,s)}(H)$. The time axis of the source, placed last there, is called 0. Let $\Theta$ be the stress trace and $X=T^{\rm E}_{12}=-T^{\rm M}_{12}$ the spatial shear. The trace labels coincide under continuation. We keep the uncentered trace. Define the **difference** of two pairs by
```math
 \begin{split}
 n_\pm&=(e_1\pm e_2)/\sqrt2,\\
 Q_r(x)&=\Theta(x+rn_+/2)\Theta(x-rn_+/2)
          -\Theta(x+rn_-/2)\Theta(x-rn_-/2),\\
 q_r(h)&=e^{-hH}Q_r(0)\Omega,\qquad x(h)=e^{-hH}X(0)\Omega .
 \end{split}
\tag{1}
```
Here $r,h>0$. The vectors can first be defined by Euclidean reflection with center at time $h$. Section 3 justifies the spacelike products in real time. Both vectors have zero vacuum component by rotations. The physical dimension of $Q_r$ is eight, that of $X$ is four.

The main conclusions are as follows.

* The coefficient is asymptotic to $4/[\pi^2r^4\log^2(1/r)]$. It is common to all phases. After exact calibration the error at fixed heat padding is $O_\varepsilon(r^{2-\varepsilon})$ in Hilbert norm for each $\varepsilon>0$. The limit holds in energy-weighted operator norms as well. In particular **the von Neumann algebra of the trace equals that of the full stress in every open region**, with the local closures specified below. This does not assert equality with the full observable algebra.
* One scalar four-point reading averaged over any fixed interval of internal separations detects the gap. For almost every single fixed separation the same assertion holds concerning spectral support. A stronger quantitative test on a whole interval is obtained by propagating smallness in the internal separation. It forces a gap from certain stretched-exponential savings. A separate shrinking-pair test works at the dimension-eight power with a strict saving.
* The dynamical input still missing is a sufficiently small **large-time** reading of these trace products for the Wilson trajectory. A trace *two-point* estimate would not by itself supply it. The distinction is substantial even with local translation charges.

### Source and scope

Use the [November archive at c1bb5a5566b2bad9d593980d470439f815895317](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean), fixed compact matrix group with nonabelian simple real Lie algebra, its one tuning, arbitrary increasing sequence of periods, its returned refinement, and one character. The claims below apply separately for each such group. The actual fields, common unitary for all word extensions, heat semigroup, spectral measure, local projections and compact charge action are those in [the attachment argument](ward.md#1-one-map-for-every-left-extension). The input is the named witness of [matchedRun](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/Construction.lean#L25-L104). In particular the analytic proof of that attachment and the upstream mathematical inputs are dependencies of this note. Positivity of $m$ is never among them. All exact short-distance constants refer to the source's Euclidean Ward normalization.

## 1. Determining the interacting coefficient

### 1.1. The two invariant free coordinates

Write $d_G=\dim\mathfrak g$ and $L_{r,d}$ for the measured frame from the free comparison fields of degree at most $d$ to the physical fields through that degree. For $d=4$ write $L_r$. Three facts about the comparison must hold on the *same* hierarchy, as in [MatchedRefinement](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching.lean#L20-L39).

1. The [measured frame](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/Measurement.lean#L21-L50) intertwines signed permutations of the coordinate axes for small $r$. Use the physical rotation action in that very clause. The unit in the frame deletes its insertion in separated correlations.
2. The [all-radii Maxwell law](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ScalingLimits.lean#L94-L114) applies to the frame and separately fixes $L_r^{-1}(r^4 T^{\rm E}_{ab})\to T^{\rm free}_{ab}$. The same free fields and moments occur in both statements.
3. The [operator product expansion in measured coordinates](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/OperatorProducts.lean#L17-L62) has error bounded at order zero by a constant times the measured coupling times the product of the free coordinate norms of its inputs. This is uniform even for moving coordinates. The coupling tends to zero. The order-zero reference output is the free Wick output by the [exterior characterization and polynomial argument](ward.md#31-identifying-the-free-output-at-order-zero). In particular for two quadratic curvature polynomials it keeps the complete contraction and the single contraction with the two remaining legs Taylor expanded at order zero through degree four. Using this rule at the symmetric pair of positions $\pm n/2$ instead of $(n,0)$ changes none of these coefficients. The Taylor errors are still of positive order.

For $F_{ij}$ the free color-valued antisymmetric curvature, set
```math
 S=\sum_{a<b} F_{ab}\cdot F_{ab},
 \qquad T^{\rm free}_{ab}
 =-\sum_l F_{al}\cdot F_{bl}+\tfrac12\delta_{ab} S .
```
All these polynomials denote Wick fields. The normalization, degrees and covariances are in [FreeFields](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FreeFields.lean#L53-L110). There is no invariant linear color contraction, and the invariant bilinear form on the compact simple real Lie algebra is unique up to scale. For the latter, identify the form with an endomorphism commuting with the adjoint action via a positive invariant metric. Each eigenspace of its symmetric part is an ideal. For its skew part $K$, $\operatorname{ad}_{Kx}=K\operatorname{ad}_x$ is symmetric as a product of commuting skew operators and is skew by compactness, hence zero. The center vanishes. Complexifying gives the stated result for complex coefficients. The metric is invariant under any additional components of the specified compact gauge group.

Through degree four the signed-permutation invariants are therefore exactly $1,S$. Independent signs leave only squares and permutations equate their coefficients. With the trace $\Theta=\sum_a T_{aa}^{\rm E}$, one has **exactly**
```math
       L_r^{-1}(r^4\Theta)=a_r\,1+b_r S .
\tag{2}
```
There is no pseudoscalar here. The improper signed transformations matter. The [short-distance law for the centered trace](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L146-L197) gives
```math
 r^8 \log^2(1/r)\langle\Theta(re_0)\Theta(0)\rangle_c
      \longrightarrow \frac{3d_G}{\pi^4} .
```
It suffices to evaluate (2) in the selected phase. The coordinate vector is common to all phases. In the free comparison the electric and magnetic contractions at unit time separation are $-1/\pi^2$ and $1/\pi^2$ per color. The six squares with two possible Wick matchings give $\langle S(e_0)S(0)\rangle=12d_G/\pi^4$. The one-point function is zero. The frame therefore gives
```math
 b_r^2\log^2(1/r)\longrightarrow \tfrac14,\qquad
 a_r/b_r\longrightarrow0 .
\tag{3}
```
In detail the unit drops out of the connected pair, and the measured connected pair of $S$ tends to the nonzero free value. The one-point equation is $r^4\langle\Theta\rangle=a_r+b_r\langle L_r S\rangle$ with $\langle L_r S\rangle\to0$. The square in (3) is a complex bilinear square. No square-root sign for the moving frame is needed.

### 1.2. The coefficient of a shear

Let $\mathcal P$ project onto the character $\epsilon_1\epsilon_2$ of independent axis signs, even under the exchanges $1\leftrightarrow2$ and $0\leftrightarrow3$. Applied to the product at $n_+$, this character gives half the difference in (1). In the free fields through degree five this character has one occurrence. The allowed quadratic terms are $F_{10}\cdot F_{20}$ and $F_{13}\cdot F_{23}$, and the exchange of 0 and 3 retains their sum. Terms of degree five involve one derivative and are odd under simultaneous sign reversal. Thus the character line through degree five is generated by $T^{\rm free}_{12}$. The frame intertwining and the nonzero stress comparison give
```math
    L_r^{-1}(r^4 X)=c_r T^{\rm free}_{12},\qquad c_r\to1.
\tag{4}
```
The degree-four line embeds into the degree-five line. For this use the eventual frame compatibility on each vector of a finite basis, the common label inclusions and their injectivity. We will project the two physical truncations separately, without assuming that a particular complement in degree five is sign invariant.

For a real unit vector $n$ put $I_{ab}=\delta_{ab}-2n_a n_b$. The free connected curvature contraction at unit separation $n$ is
```math
  K_{ab,cd}(n)=\frac{I_{ac}I_{bd}-I_{ad}I_{bc}}{\pi^2}.
```
This follows directly by differentiating $1/(4\pi^2|x|^2)$. The one-contraction term of $S(n/2)S(-n/2)$ is
```math
 4\sum_{a<b,\,c<d} K_{ab,cd}(n) F_{ab}\cdot F_{cd}
  =\frac4{\pi^2}\left(S-2\sum_l |F_{nl}|^2\right)
  =\frac8{\pi^2} T^{\rm free}_{nn}.
```
Here $F_{nl}=\sum_a n_a F_{al}$. The middle equality follows by taking $n$ as one axis and observing that the reflection flips precisely the components containing it. The difference of the two orientations gives $16T^{\rm free}_{12}/\pi^2$. The complete contraction cancels.

Take the physical operator product through degree four at the fixed inputs $\Theta,\Theta$, with positions $\pm rn_+/2$. Project the output with $2\mathcal P$ and write the resulting field as $\lambda_4(r)X$. Multiply the measured expansion by $r^8$ and use the uniform order-zero error on the two coordinates $r^{-4}(a_r1+b_r S)$. Equations (2)–(4) give
```math
 r^4c_r\lambda_4(r)
      =\frac{16}{\pi^2} b_r^2+o(|b_r|^2),\qquad
 \lambda_4(r)\ \sim\ \lambda_0(r)
       :=\frac4{\pi^2 r^4\log^2(1/r)} .
\tag{5}
```
The coefficient comparison is a vector comparison in a fixed finite-dimensional free space. This is stronger than convergence of unscaled stress moments with a fixed shape. The error is $o(|b_r|^2)$ because the measured coupling tends to zero and the two moving coordinate norms after inclusion of $r^4$ are $O(|b_r|)$.

The degree-five truncation projected in the same manner is a multiple $\lambda_5(r)X$. The degree-five summands have size $O_\varepsilon(r^{-3-\varepsilon})$ in fixed physical coordinates by the coefficient bounds below. Even if their chosen complement has a component on the lower line after projection, $\lambda_5-\lambda_4$ has at most this size. Thus $\lambda_5\sim\lambda_0$. This computation supplies the missing nonvanishing lower bound for these interacting pairs.

## 2. The quantitative reflection estimate

We spell out the stronger moving-spectator input. Treating the other copy of a shrinking product as a fixed test would not justify the norm estimate.

The [local laws on the actual choice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/NativeSupport/CorrelationMatching/Construction/LocalLaws.lean#L16-L42) retain $F=V.\mathrm{pupil.last}$, $Q=V.\mathrm{pupil.P}$ and the services $V.\mathrm{pupil.pillar.toServices}$. The [hierarchy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/Hierarchy.lean#L13-L29) uses exactly this reader's coefficients and actors. The [tested discrepancy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Orbits/System.lean#L50-L75) is the product minus that truncation. For fixed words of engineering weights $w,v$, positions of the first word separated on scale $r$ near the origin, the second word at distance at least a fixed positive multiple of $r^b$ from the origin and its own points separated by at least a fixed positive multiple of $r^c$, the [rate theorems](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Orbits/Separated.lean#L11-L30) give
```math
 |p_{ja}(r)|\le C_\varepsilon r^{j-w-\varepsilon},\qquad
 |\langle (A_r-P_D(r)) V_r\rangle|
 \le C_\varepsilon r^{(D+1)(1-b)-w-vc-\varepsilon}.
\tag{6}
```
Here $P_D=\sum_{j\le D,a} p_{ja} B_{ja}$ denotes the finite expansion of the first word into single fields at its center. The letter $P$ with a cutoff in this formula denotes a truncation, distinguished by its argument $r$ from the energy projection $P_s$. The conditions on the exponents are $0\le b<1$ and $c\ge b$. Indeed take logarithmic time $\log(1/r)$, exponent $a=1$ in the source, and the indicated $b,c$ in [the separation conditions](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Shape.lean#L15-L25). A fixed positive multiplicative constant beats every strictly higher power. The definition of [RateLE](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Rate.lean#L20-L25) allows any positive loss. Arbitrary viewer paths in the estimates imply uniformity in phases by choosing a violating path if uniformity fails. The label lists, allowed finite rotations, scale exponents and truncation depth are fixed before the limit. No limit with growing grade is used.

For a word inserted around a center at positive time $h$, write $A_r[h]$ for its reflection vector. Following the [graded-shear proof, §3](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/graded-shear.tex), (6) implies
```math
 \|A_r[h]-P_D(r)[h]\|
 \le C_\varepsilon r^{(D+1)(1-\alpha)-w-\varepsilon},
 \qquad h=d r^\alpha,\quad d>0,\quad 0\le\alpha<1 .
\tag{7}
```
To check it, take $J=2D+1$ and expand the square of the error through $J$ against its first slot. For the reflected product in that slot use (6) with $b=\alpha,c=1,v=w$. For a reflected singleton in degree $j$ use $b=c=\alpha,v=j$ and multiply by its coefficient bound. Both estimates are $O_\varepsilon(r^{(J+1)(1-\alpha)-2w-2\varepsilon})$ or smaller. Take square roots and restore the omitted fields of degrees $D+1,\ldots,J$, using $\|B_{ja}[h]\|\le C_\varepsilon r^{-j\alpha-\varepsilon}$ from the two-point expansion with no spectators, or fixed-separation boundedness for $\alpha=0$. Arbitrarily small changes of the initial loss give (7).

The argument works after applying $2\mathcal P$ to both sides of the expansion at $n_+$. Indeed in each weak test rotate the spectator configuration and its labels back by the same group element and apply (6). This introduces only finitely many fixed spectator labels, preserves the clearances, and uses covariance of separated correlations. Even the transformations mixing time and space are performed **before** the norm estimate. They need not be unitaries acting on reflection vectors.

It follows for $h=d r^\alpha$ that
```math
 \|q_r(h)-\lambda_5(r)x(h)\|
 \le C_\varepsilon r^{-2-6\alpha-\varepsilon}.
\tag{8}
```
One can take $\lambda(r)=\operatorname{Re}\lambda_5(r)$. At fixed padding the overlap $\langle x(h),q_r(h)\rangle$ is real by reflection of the Euclidean time axis and conjugation. Both labels are Hermitian and spatial, and the pair is symmetric. Since $x(h)$ is nonzero by the positive spectral measure and its marked short-distance asymptotic, (8) gives $|\operatorname{Im}\lambda_5(r)|\le C_\varepsilon r^{-2-\varepsilon}$. Multiplication by $\|x(h)\|\le C h^{-4}$ at shrinking padding absorbs the replacement in (8). For the bound on the imaginary part one fixed phase and padding suffice, as the coefficient is common. The consequence for the **real** normalization is
```math
 \boxed{\ \lambda(r)\sim\lambda_0(r),\qquad
   \|\lambda(r)^{-1} q_r(d r^\alpha)-x(d r^\alpha)\|
       \le C_\varepsilon r^{\,2-6\alpha-\varepsilon}\ } .
\tag{9}
```
All powers here are in the stated units. Relative to the short-time shear norm of order $h^{-4}$, the error is $O_\varepsilon(r^{2(1-\alpha)-\varepsilon})$. Dividing only by $\lambda_0$ still gives relative convergence. The power error in (9) uses the exact calibration. In particular, at fixed $h$,
```math
 r^8\log^4(1/r)\|q_r(h)\|^2\ \longrightarrow\
 \frac{16}{\pi^4}\|x(h)\|^2>0.
\tag{10}
```
This is a lower bound on a scalar four-point measurement derived on the interacting hierarchy. No infrared rate of decay has been inserted into its proof.

## 3. Operator recovery and equality of the two local algebras

There is an important distinction between a scalar that produces a shear vector on the vacuum and one that generates the actual local charges on the entire physical Hilbert space. We prove the stronger result. Write
```math
 \mathcal D=\bigcap_{k\ge0}\operatorname{Dom}(1+H)^k,\qquad
 M_Z(s)=\|P_s Z(0)P_s\|,\qquad V_Z(s)=\|P_s Z(0)\Omega\|.
```
The point expressions are compatible bounded forms on finite energy windows. Define
```math
 R_r=\lambda(r)^{-1}Q_r-X .
```

**Theorem 1.** For all sufficiently small $r$ and any $\varepsilon>0$,
```math
 M_{R_r}(s)\le C_\varepsilon r^{2-\varepsilon}(1+s)^8
 \quad(s>0).
\tag{11}
```
For a Schwartz test $f$ of the common center and integer $k\ge0$ this gives
```math
 \|(1+H)^k R_r(f)\psi\|
 \le C_{\varepsilon,k,f} r^{2-\varepsilon}
      \|(1+H)^{k+8}\psi\|\qquad(\psi\in\mathcal D).
\tag{12}
```
For each open spacetime region $O$ take the von Neumann algebra generated by the polar parts and absolute-value spectral projections of the closures of the indicated fields on $\mathcal D$, smeared with smooth tests of compact support in $O$. Then
```math
 \mathcal A_{\Theta}(O)=\mathcal A_{T}(O).
\tag{13}
```
Here $T$ includes every component of the stress. The equality is in the physical representation, without restricting the Hilbert space to the trace-cyclic vectors.

### 3.1. A point product with a fixed spacelike displacement

The [attachment and energy estimates](ward.md#11-recovering-all-field-products-from-slabs) give a polynomial bound on the point norms of $\Theta,X$. The ultraviolet pairs give $V_\Theta(s)+V_X(s)\le C(1+s)^4$, using $e^{-E/s}\ge e^{-1}$ below $s$ and boundedness on $s\le1$. [Lemma 4 of the compact test](distant.md#3-paying-for-rare-configurations) applied to a single Hermitian component in units of energy $s$ improves this to $M_\Theta(s)+M_X(s)\le C'(1+s)^4$. The right side in that lemma is controlled because $\exp[-(\log x)^{3/2}/2](1+x)^4$ is bounded for $x\ge1$.

For $|\mathbf z|=r$ consider on $P_s$ the form
```math
 P_s \Theta(t,\mathbf z/2)\Theta(0,-\mathbf z/2)P_s .
```
It is holomorphic for $\operatorname{Im}t<0$ by inserting energy bands in the intermediate line. For $v=|\operatorname{Im}t|$ the norm is at most
```math
 C e^{sv}(1+s+v^{-1})^8 .
\tag{14}
```
Indeed the intermediate energies up to $1+s$ cost $C(1+s)^8$. Split higher energies at successive doublings of $1+s$ and sum $C b^8 e^{-vb}$ on the bands $[b,2b)$. The reverse product gives the other half-plane with the same bound. Boundary values are distributions in relative time, smooth in the spatial positions in this distributional sense. To see the smoothness, spatial derivatives cost only powers of the upper band by the forward cone. Smearing in time gains arbitrary inverse powers on bands above $2(1+s)$ by integration by parts for the energy difference. On a block with an upper and lower energy separated by $d>0$, the inverse of $Y\mapsto H_+Y-YH_-$ is $Z\mapsto\int_0^\infty e^{-uH_+}Ze^{uH_-}du$ of norm at most $1/d$. This justifies the gain in operator norm. The difference of boundary values vanishes on $|t|<r$ by locality of the underlying smeared fields, including at fixed spatial positions by the stated smoothness.

The two continuations therefore glue across that interval. For each matrix element this is the distributional edge-of-the-wedge theorem in one variable. At zero use the disc submean inequality for the absolute value raised to any $q\in(0,1/8)$. On a disc of radius $\min(r/2,1/(1+s))$, the factor $|\operatorname{Im}t|^{-8q}$ is integrable and $e^{sv}$ is bounded. Taking the supremum over pairs of unit vectors proves
```math
              M_{Q_r}(s)\le C(1+s+r^{-1})^8 .
\tag{15}
```
The same reasoning locally on the real spacelike region gives convergence of ordinary compact smooth approximations to the relative displacement, including derivatives on compact subsets with positive spacelike margin. For spatial derivatives use the higher power of the band bound, choosing a smaller $q$. For time derivatives use Cauchy estimates. These estimates apply also to the two placements at times $\pm t/2$, since the difference from the first placement is a common time shift bounded on the external energy windows.

Consequently smearing the common center gives a continuous map $\mathcal D\to\mathcal D$ for each fixed $r$. For clarity, unit-energy blocks $i,j$ of such a smear cost
```math
 C_{N,f}(1+i+j+r^{-1})^8(1+|i-j|)^{-N}.
```
The inverse energy-difference map used for (14) now acts on the two external bands. Summing rows and columns with a polynomial weight as in [the proof of (4)](ward.md#11-recovering-all-field-products-from-slabs) gives continuity, and compact smoothing of the relative displacement converges on each smooth vector. Tensor approximation of the two resulting tests gives finite sums of products of trace smears. They can use supports in any open region containing the two displaced compact sets by partition of unity on test rectangles. A real center smear of $Q_r$ is symmetric on $\mathcal D$ since the factors are Hermitian and commute at their spacelike separation. Its formal adjoint and the field commute with all other fields localized spacelike to both compact sets. For the absolute-value spectral projections of its closure one can use the same positive time averaging and graph proof as in [the local projections argument](ward.md#12-the-local-spectral-projections). That proof uses continuity on $\mathcal D$ with a fixed polynomial loss and commutation for small independent time translates. The constants can depend on $r$. Thus these projections are available for the rare-event estimate with any containing double cone.

The point vectors here coincide with (1). To see the heat factors directly, give the two positions a strictly positive Euclidean relative time $u$ at fixed center and outer padding $h>u/2$. On bounded external energies the compressed slab is the continued product with middle factor $e^{-uH}$ and outer factors $e^{-(h-u/2)H}$. This follows by splitting into the linked one-letter slabs on the fixed unitary of [the ordered product proof](ward.md#11-recovering-all-field-products-from-slabs). It is the continuation of the centered spacelike product at $t=-iu$ with $e^{-hH}$ on both sides. Let $u\downarrow0$. The glued function gives the product of this section. The chamber insertion is continuous at the two distinct points, by [the prescribed spread laws](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OS/Slabs.lean#L151-L158) on the [same almanac](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/EveryPhase/Pack.lean#L117-L132). One can also use separated Euclidean continuity on all planted matrix elements with strictly positive outer buffers. This identifies (1) against all finite energy cuts. No equal-time product at zero spatial separation is used.

### 3.2. From vacuum columns to whole blocks

Set $A_r=\sup_{s\ge1}s^{-8}M_{R_r}(s)$ and $B_r=\sup_{s\ge1}s^{-8}V_{R_r}(s)$. Both are finite by (15). First,
```math
 B_r\le C_\varepsilon r^{2-\varepsilon},
 \qquad
 \sup_{s\ge r^{-3/4}} s^{-8} M_{R_r}(s)\le C_\varepsilon r^{2-\varepsilon}.
\tag{16}
```
For the second estimate, (15) gives $C r^4\log^2(1/r)(1+r^{-1}/s)^8$ after dividing by $s^8$, and the shear gives $Cs^{-4}$. For the first on $1\le s\le r^{-3/4}$, choose $\alpha$ on a finite grid in $[0,3/4]$ with $\alpha\ge\log s/\log(1/r)$, and with the difference at most $\varepsilon/12$. Then $s r^\alpha\le1$. By (9) with half the loss,
```math
 V_{R_r}(s)\le e\,\|e^{-r^\alpha H}R_r(0)\Omega\|
             \le C_\varepsilon r^{2-\varepsilon}s^6 .
```
All constants can be chosen on that finite grid in advance.

If $A_r>0$, choose $s\ge1$ realizing at least half this supremum. The range $s\ge r^{-3/4}$ is already paid for in (16). Otherwise $rs\le r^{1/4}$. Fix $\varkappa=2^{-32}$ as in [the local probability bound, Lemma 3](distant.md#3-paying-for-rare-configurations) and take $r$ small enough that $rs\le\varkappa/2$. Smear $R_r$ near zero by a fixed smooth probability rescaled to support $|t|+|\mathbf x|<\varkappa/(4s)$, giving a real symmetric operator with closure $D$. Both displaced supports lie inside the radius $\varkappa/s$ cone. The forward cone and translation continuity on the cut give
```math
 \|P_s D P_s\|\ge\tfrac13 A_r s^8,\quad
 \|D P_s\|\le K A_r s^8,\quad
 \|D\Omega\|\le K B_r s^8 .
```
For the first estimate conjugation changes the compressed form by at most $\varkappa M_{R_r}(s)$. For the last two, split the output into bands $[js,(j+1)s)$. The norms before smoothing are bounded by $A_r((j+1)s)^8$ and $B_r((j+1)s)^8$ respectively. From $j=2$ onwards integration by parts gains $C_N(j-1)^{-N}$. Thus $K$ is independent of $s,r$.

A unit vector $\psi$ in the cut has $|\langle\psi,D\psi\rangle|\ge A_r s^8/4$. Let $\Xi$ be the spectral projection of $|D|$ above $A_r s^8/8$. The lower part of $D$ has norm at most this cutoff. Move the remaining $D$ to the left by symmetry and obtain $\|\Xi\psi\|\ge1/(8K)$. The local probability estimate then gives
```math
 \langle\Omega,\Xi\Omega\rangle
 >\exp\!\left[-(8\pi/\varkappa)\log^2\!\big(4(8K)^2\big)\right]=:p_0>0 .
```
Since $\|D\Omega\|\ge A_r s^8\sqrt{p_0}/8$, it follows that $A_r\le8K B_r/\sqrt{p_0}$ in this case. This proves (11) including $s<1$ by monotonicity. The unit-band estimate applied to the difference gives (12) by row and column summation. For example a directly bounded operator consequence is
```math
 \|(1+H)^{-9} R_r(0)(1+H)^{-9}\|\le C_\varepsilon r^{2-\varepsilon}
```
by summing dyadic blocks in $1+H$.

### 3.3. No independent stress sector invisible to all trace words

Fix $f$ with support compactly inside $O$. A bounded operator $B$ commuting with $\mathcal A_\Theta(O)$ need not preserve $\mathcal D$. Average its time translates by a smooth approximate identity supported in a sufficiently short interval. The average $B_\epsilon$ preserves $\mathcal D$ since its iterated commutators with $H$ are bounded by the $L^1$ norms of the differentiated averaging function times $\|B\|$. It commutes with the closed local trace fields on a slightly smaller open region containing the supports of every trace product used for $Q_r(f)$ for small $r$. This follows from commutation with the polar parts and spectral projections and translation of the supports. Hence on $\mathcal D$ it commutes with $Q_r(f)$ by the approximations in §3.1. Sending $r$ to zero in (12) shows that it commutes with $X(f)$ on $\mathcal D$. The averages tend strongly to $B$. The graph of the closed shear then gives commutation on the core and by graph closure on its full domain. Apply this argument to the unitaries of the commutant and their inverses. This proves affiliation of the shear.

For the other stress components use the same approximations after proper Poincaré transformations. The smooth domain is preserved because a fixed Lorentz transformation changes the energy on the forward cone by at most a constant factor. The displacements remain of order $r$, so for small $r$ the transformed products are still supported inside $O$ for any given compact target support. Spatial rotations give the other off-diagonal spatial shears. The difference of boosts of opposite rapidities along $i$ of $T_{ij}^{\rm M}$ gives a nonzero multiple of $T_{0j}^{\rm M}$. Boosting $T_{0i}^{\rm M}$ along $i$ and taking the difference gives a multiple of $T_{00}^{\rm M}+T_{ii}^{\rm M}$. These three sums and the trace determine every diagonal component. Use the same commutant argument on $\mathcal D$ for each finite linear combination before passing to closures. The reverse inclusion follows from the trace as a linear combination in precisely this way. This proves (13).

For instance any operator acting on an independent decoupled tensor factor whose algebra commutes with every trace smear must also commute with all stress charges. Thus it cannot describe a second sector on which translations act nontrivially with those charges. A scalar two-point spectral test would miss this distinction.

## 4. How fast must the internal separation shrink?

The error $O_\varepsilon(r^{2-\varepsilon})$ at fixed heat padding is absolute. Taken alone it would require $r$ a little smaller than $T^{-2}$ to compare a norm at scale $T^{-4}$ for large time $T$. The angular symmetry of the difference improves the required exponent to a little above $1/2$.

### 4.1. The small-energy power of a finite multiplet

We use an elementary consequence of Lorentz covariance. If $B(0)\Omega$ is a component of a finite-dimensional field multiplet with only **spatial rotation spins at least two in that component**, then
```math
       \|P_s B(0)\Omega\|\le C_B s^3
       \qquad (0<s<1).
\tag{17}
```
Here the field is pointlike, with finite norms on bounded energy windows. The condition means that its projection onto the spin-zero and spin-one isotypic subspaces for spatial rotations is zero. It makes no assumption on the rest spins of the particles it can create.

We give the proof because treating a boosted scalar polarization as a rest-frame shear would give an incorrect conclusion. The [actor laws](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Fields/System.lean#L123-L135) include [Spins.Descends](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Fields/Star.lean#L22-L35), which preserves every finite grade continuously in the same [public representation](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/PublicView.lean#L50-L58). Covariance of the point vectors follows by testing the smeared fields with Fourier transforms equal to one on each required compact momentum set. Factor the complex finite Lorentz multiplet into irreducibles $(a,b)$, the tensor products of two spinor symmetric powers of degrees $2a,2b$. Rotations there have spins $|a-b|,\ldots,a+b$, so the indicated component uses only $d=a+b\ge2$.

Disintegrate the covariant positive spectral matrix of one such irreducible on timelike and null orbits as in [the spectral argument](ward.md#21-exact-signs). On a timelike shell of mass $u$ its positive rest matrix commutes with rotations. The trace of that matrix transported to energy $E\ge u$ is comparable to $(E/u)^{2d}$ times the rest trace, with comparison constants depending only on the representation. Indeed a boost of rapidity $\theta$ has largest eigenvalue $e^{d|\theta|}$ in a rotation-invariant product norm, and its extreme weight vector has a nonzero projection on each rotation spin. To check the latter use the coupled highest polynomial
```math
 (z_1 w_2-z_2 w_1)^k z_1^{2a-k} w_1^{2b-k},
 \qquad 0\le k\le2\min(a,b).
```
Lowering $2b-k$ times by the simultaneous rotation ladder gives a nonzero coefficient of $z_1^{2a}w_2^{2b}$. These spins exhaust the product. Positivity then gives the comparison after summing the diagonal entries. The contragredient convention for a covariance matrix only changes the identification of the two factors.

The shell volume in $dE$ is proportional to $\sqrt{E^2-u^2}$. Its integral below $s$ with this boost weight is at most $C s^{2d+2} u^{-2d}$ on $u<s$. The same weighted volume on $2<E<3$ is at least $c u^{-2d}$ for $u<1$. The spectral mass on that fixed reference window is finite, proving the upper bound on the massive contribution. On a punctured null shell the range of the positive density admits an invariant positive inner product under the little group. Its unipotent null translations act trivially there. For the irreducible density representation the joint fixed space of these translations is the highest boost line. In spinor coordinates with the null momentum represented by $e_1 e_1^*$, upper triangular unipotents of complex parameter act on the two symmetric powers by that parameter and its conjugate. Their two real generators span the two independent raising operators after complexification. The fixed line therefore scales as $e^{d\theta}$ when the null momentum is scaled by $e^\theta$. This contribution has mass below $s$ proportional to $s^{2d+2}$. There is no vacuum component by the rotation condition. This proves (17).

### 4.2. A uniform estimate on a moving low-energy interval

For each fixed $h>0$, each integer $D\ge6$ and $\varepsilon>0$,
```math
 \big\|P_s\big(\lambda(r)^{-1}q_r(h)-x(h)\big)\big\|
 \le C_{\varepsilon,D,h}
 \left(r^{2-\varepsilon}s^3+r^{D-3-\varepsilon}\right)
 \qquad(0<s<1).
\tag{18}
```
Expand through $D$ with (7) at fixed padding. The projected terms through degree five are $\lambda_5 X$. The change to $\lambda$ after division costs $O_\varepsilon(r^{2-\varepsilon})$ times the shear, which obeys (17). The finitely many additional singleton coefficients after division are $O_\varepsilon(r^{j-4-\varepsilon})$ for $j\ge6$.

To use (17) on these last terms, apply the orthogonal projection onto rotation spins at least two to the whole comparison of vectors. It commutes with the energy. Both $q_r(h)$ and $x(h)$ are fixed by it. For $q_r(h)$ this follows from its real-time expression in §3 and the scalar nature of $\Theta$. Under the spatial half turns about axes 1, 2, 3 its signs are $-,-,+$. This eliminates spin zero and leaves only direction 3 in spin one. Interchanging axes 1 and 2 and reversing axis 3 is a proper rotation. It fixes $q_r(h)$ and negates direction 3. For a singleton the projection is another fixed finite-grade combination by the actor laws. In this step no equality of a chosen Euclidean frame action with an arbitrary Minkowski action is required. Apply (17) and retain the remainder of (7) to obtain (18).

For any $\alpha>1/2$ let $r=s^\alpha$. Taking the loss small and $D$ large gives a number $\zeta>0$ for which
```math
 \big\|P_s\big(\lambda(r)^{-1}q_r(h)-x(h)\big)\big\|
          =O(s^{4+\zeta}) .
\tag{19}
```
This is a quantitative estimate on physical excitations for the named Wilson hierarchy. The constants in (18) need not stay bounded as $D$ increases. Each use fixes $D$.

### 4.3. A lower bound on every small window in the gapless case

Let $J=T^{\rm M}_{01}$, $V_J(s)=\|P_s J(0)\Omega\|$ and $V_X(s)=\|P_s X(0)\Omega\|$. The massive spectral columns computed in [the orientation table](ward.md#41-complete-cancellation-of-a-strictly-positive-correctly-normalized-trace) give
```math
               V_J(s)^2\le \tfrac12 V_X(2s)^2 .
\tag{20}
```
In detail, omit the common shell radius factor, put $y=|\mathbf p|^2/u^2$ and $y'=3+4y$ at doubled energy. The two mixed entries are $y(1+y)/9,(5y+2y^2)/9$. The shear entries at doubled energy are $y'^2/45,1/2+y'/3+2y'^2/45$, each at least the corresponding mixed entry. The radius factor only increases. The null entries are proportional to $E^5/3,E^5/15$ before doubling and satisfy the same comparison after doubling. Integrate in $E$, changing variables in the second density. This proves (20).

Write
```math
 w(x)=\exp[-(\log x)^{3/2}/2],\qquad x\ge1 .
```
By [the charge and local probability lemmas](distant.md#3-paying-for-rare-configurations), in the gapless case there is a numerical $b_0>0$ such that
```math
          \sup_{x\ge1}w(x)V_J(x\sigma)\ge b_0\sigma^4
          \qquad(\sigma>0).
\tag{21}
```
One may take $b_0=2^{-108}/(L_* K)$ in that argument. It uses the actual local translation and rotation charges on **all** physical words. It follows that for every $\delta>0$ the gapless case requires
```math
                 V_X(s)\ \ge\ c_{\delta}s^{4+\delta}
                 \quad\text{for all sufficiently small }s>0 .
\tag{22}
```
Indeed take $\sigma=s^{1+\delta/4}/2$. The portion $x\ge s^{-\delta/4}$ in (21) is $o(\sigma^4)$ by $V_J(x\sigma)\le C(1+x)^4$ and superpolynomial decay of $w$. The remaining portion is at most $V_J(s/2)$. Apply (20). The onset of (22) may depend on the phase and group.

### 4.4. A scalar criterion with dyadic times

Let
```math
 \mathcal B_h(T,r)=\langle q_r(h),e^{-TH}q_r(h)\rangle,\qquad
 U_n=\frac{T_n^8}{\lambda_0(r_n)^2}\,\mathcal B_h(T_n,r_n),
 \quad T_n=2^n,\quad r_n=T_n^{-\alpha},\quad \alpha>1/2.
\tag{23}
```
Each reading is a linear combination of separated trace four-point values. The actual temporal distance of the pair centers is $T_n+2h$. No subtraction of a phase mean is needed.

**Theorem 2.** Put $B_*=\sup_{x\ge1} w(x)x^4<\infty$. There is a numerical threshold
```math
               \limsup_{n\to\infty} U_n
                <\frac{b_0^2}{4^8 e B_*^2}
               \quad\Longrightarrow\quad m>0 .
\tag{24}
```
A positive gap implies $U_n\to0$. A gapless phase also requires $U_n\ge c_\delta T_n^{-\delta}$ at **every** sufficiently large $n$, for any fixed $\delta>0$.

For the proof of the forward implication suppose the upper limit is finite, say $U$. At $s_n=T_n^{-1}$, (19) and spectral positivity give
```math
 V_X(s_n)\le e^{h s_n}\left(e^{1/2}
  \frac{\sqrt{\mathcal B_h(T_n,r_n)}}{|\lambda(r_n)|}
                 +O(s_n^{4+\zeta})\right) .
```
Use (5), (9) and (20), rounding $2s$ up to the next dyadic value, to bound $\limsup_{s\downarrow0}s^{-4}V_J(s)$ by $4^4\sqrt{eU}$. The global bound $V_J(s)\le C(1+s)^4$ then shows that $\limsup_{\sigma\downarrow0}\sigma^{-4}\sup_{x\ge1}w(x)V_J(x\sigma)$ is at most $4^4B_*\sqrt{eU}$. To justify the last step first bound $V_J(y)$ by a fixed multiple of $y^4$ on the entire positive axis, then discard the uniformly small large-$x$ tail. This contradicts (21) under (24). Conversely, a gap gives exponential damping of the centered vectors, whose norms after division by $\lambda_0$ stay bounded by (10). For the pointwise lower bound use (22) with exponent below both $\zeta$ and $\delta/2$ in (19), and the lower bound $e^{-1}$ for the heat multiplier on the cut $P_{s_n}$.

Thus a strict observation in the fourth moments of a **single scalar label** would suffice. The proof of (24) has supplied the short-distance side of the test. It has not established this strict inequality for the large-time values of the interacting four-point function.

## 5. Keeping the separation fixed

The short-distance estimate can be transferred to a whole interval of **ordinary fixed, positive** physical separations without ever taking coincident measurements in that interval. The loss is substantial. We give both the spectral result and a bound on the possible decay. No assumed convergence of the operator product expansion as the degree tends to infinity is involved.

**Theorem 3.** In the specified phase and for any fixed $h>0$, let $I=[a,b]\subset(0,\infty)$ with $a<b$. If $m=0$, then for every $\epsilon>0$ and all sufficiently large $T$,
```math
          \int_I\mathcal B_h(T,r)\,dr
               \ge \exp[-C_{\epsilon,I,h} T^{1/3+\epsilon}] .
\tag{25}
```
The same lower bound with the integral replaced by $\mathcal B_h(T,r)$ holds for every $r>0$ outside a set of Hausdorff dimension zero, allowing the constants and onset to depend on $r$. That set can be chosen independently of $h$. If $m>0$, the left sides are $O(e^{-mT})$. In particular, an upper estimate $C e^{-cT^\beta}$ for any $\beta>1/3$ on the interval average, even just along an unbounded sequence, would suffice for a physical gap.

### 5.1. Analyticity with the point of collision at the boundary

Given $0<\omega<\pi/2$ and $R>b$, one can choose a fixed $h_*>0$ such that
```math
 r\longmapsto q_r(h_*)\quad\text{extends holomorphically to}\quad
 \mathcal S_{\omega,R}=\{0<|z|<R,\ |\arg z|<\omega\},
 \qquad \|q_z(h_*)\|\le C_{\omega,R,h_*}|z|^{-8}.
\tag{26}
```
The large heat padding here is a fixed auxiliary device. At a positive energy cut $s$ the norms at any two fixed paddings are comparable within $e^{s|h_*-h|}$.

To prove (26), first keep only one orientation $n=n_+$ or $n_-$. Its Gram kernel is the Euclidean four-point function for two spacelike pairs centered at $\pm h_* e_0$. For real positive $r,r'$ evaluate it with the Euclidean time direction
```math
                 e'=n\cos\theta+e_0\sin\theta,
        \qquad 0<\theta<\pi/2-\omega .
```
The rotation is of the entire Euclidean configuration. The labels are scalars. The time order inside each pair is strict, and taking $h_*$ large compared with $R/\sin\theta$ separates the two pairs in this new time as well. The ordered product formula for the vacuum functions uses translation factors $e^{-uH+i\mathbf y\cdot\mathbf P}$ in the consecutive gaps, up to spatial sign. For complex variables this expression remains bounded by a heat factor with parameter $\operatorname{Re}u-|\operatorname{Im}\mathbf y|$ when the latter is positive, by the forward cone. With $r,r'$ continued independently to $z,z'\in\mathcal S_{\omega,R}$ the gaps inside the two pairs retain heat parameters at least
```math
 (\cos\theta\cos\omega-\sin\theta\sin\omega)|z|,\quad
 (\cos\theta\cos\omega-\sin\theta\sin\omega)|z'| ,
```
respectively. The middle gap retains a fixed positive parameter. The real ordered formula follows from the linked slabs. In the complex domain insert dyadic energy windows on all three internal lines. A point trace between windows of upper bounds $d_1,d_2$ costs at most $C(1+d_1)^4(1+d_2)^4$ by §3.1. The exponential factors thus give locally uniform convergence and a holomorphic Gram kernel bounded by $C |z|^{-8}|z'|^{-8}$.

For completeness a scalar analytic extension of this kernel supplies the vector extension. At any real point its mixed Taylor coefficients are inner products of the Taylor vectors. Obtain the vectors by real finite differences, whose convergence in norm follows by taking paired finite differences of the analytic kernel. Cauchy estimates for the kernel on a bidisc give convergence of the vector series in a smaller disc. Equality on the real interval follows by evaluating the squared remainder via the kernel. Continue by the same construction from each complex center using mixed derivatives at its conjugate and itself, with the first variable conjugated in the Gram convention. On any compact path the Cauchy radii are bounded below. The sector is simply connected so the extension is single-valued. Its norm squared is the kernel at $(\bar z,z)$. Taking the difference of the two extensions proves (26).

### 5.2. Propagation with a bound on the exceptional radii

Assume $m=0$. Choose $\alpha>1/2$ and $\kappa=\pi/(2\omega)>1$ as close to their lower endpoints as desired. By (19) and (22) with $\delta<\zeta$, at $r_s=s^\alpha$ we have for small $s$
```math
 \|P_s q_{r_s}(h_*)\|
   \ge c\,|\lambda(r_s)|\, s^{4+\delta}.
\tag{27}
```
Choose a unit vector $\psi_s$ attaining this norm by pairing. With a fixed sufficiently small $c_1>0$, the function
```math
 f_s(z)=c_1 z^8\langle\psi_s,P_s q_z(h_*)\rangle
```
is holomorphic and bounded in modulus by one on the sector. At $z=r_s$ its modulus is at least $s^N$ for some fixed finite $N$, by (5) and (27). Map $w=z^\kappa$ to the right half-disc of radius $R^\kappa$. Restrict to the open disc with center $d=R^\kappa/2$ and radius $d$, tangent to the origin. The coordinate $u=w/d-1$ maps this disc onto the unit disc. The interval $I$ maps to a compact interval $J\subset(-1,1)$, and $r_s$ maps to $u_s=-1+s^{\alpha\kappa}/d$. Write $F_s$ for $f_s$ in this coordinate.

We give the analytic estimate explicitly. Choose $0<\rho_1<\rho_0<1$ with $J\subset(-\rho_0,\rho_0)$. On the unit disc the number of zeros of $F_s$ in $|u|\le\rho_0$, counted with multiplicity, is at most
```math
         N_s=C s^{-\alpha\kappa}\log(1/s).
\tag{28}
```
Indeed divide out these zeros by their Blaschke factors $(u-v)/(1-\bar v u)$. The quotient is bounded by one by the maximum principle, first at radii tending to one. At $u_s$ each removed factor costs at least $c(1-|u_s|)$ in the negative logarithm since
```math
 1-\left|\frac{u_s-v}{1-\bar v u_s}\right|^2
     =\frac{(1-|u_s|^2)(1-|v|^2)}{|1-\bar v u_s|^2}.
```
This gives (28). Also, the maximum principle for $\log|F_s|$ in the annulus $\rho_1<|u|<1$, compared with the harmonic function linear in $\log|u|$, gives
```math
    -\log\max_{|u|=\rho_1}|F_s(u)|\le C' N_s .
```
The negative logarithm of the modulus of the quotient is nonnegative harmonic on $|u|<\rho_0$ and is at most this bound somewhere on $|u|=\rho_1$. Harnack's inequality bounds it by $C''N_s$ on $J$. Restoring the zeros, on $J$ we have
```math
      -\log|F_s(u)|\le C'' N_s+
            \sum_{|v|\le\rho_0}\log\frac{2}{|u-v|}.
\tag{29}
```
There is no assertion at a zero beyond the extended-real bound.

Fix $\eta>0$ and choose $\alpha,\kappa$ so that $\alpha\kappa<1/2+\eta/3$. Outside at most $N_s$ intervals of lengths at most $2\exp(-s^{-\eta/3})$ in $J$, (29) is bounded by $C_\eta s^{-1/2-\eta}$. The inverse change of variable has bounded derivative on $J$. Hence on $I$ except for intervals of total length tending to zero,
```math
          \|P_s q_r(h)\|^2\ge \exp[-C_{\eta,I,h}s^{-1/2-\eta}]
\tag{30}
```
for all sufficiently small $s$. In the case of an individual radius use $s=2^{-n}$. For any power $p>0$ the sum of the $p$th powers of the excluded lengths over all sufficiently large $n$ tends to zero as the starting $n$ increases. Thus the limsup exceptional set has Hausdorff dimension zero. Take the union of these sets over rational compact intervals exhausting the positive line and a sequence $\eta\downarrow0$. Only the auxiliary paddings enter the selection. Changing to any fixed $h$ costs at most a factor $e^{2s|h-h_*|}$ in the squared norms.

Finally $\mathcal B_h(T,r)\ge e^{-Ts}\|P_s q_r(h)\|^2$. Take a dyadic $s$ between $T^{-2/3}/2$ and $T^{-2/3}$. The exponents in the two factors are bounded by $T^{1/3}$ and $C T^{1/3+2\eta/3}$ respectively. This proves (25) and its individual version. For the gapped case the centered vectors have finite norm, bounded uniformly in $r\in I$ by separated continuity. Their heat transform has the asserted exponential upper bound.

### 5.3. A statement about entire spectral measure classes

There is a separate qualitative consequence. Let $\mu_r$ be the scalar spectral measure of $q_r(h)$ for the **joint** translations. For arbitrary fixed $h>0$ the map $r\mapsto q_r(h)$ is real analytic on $r>0$. Locally one can tilt the time direction by a sufficiently small amount toward $n$ to separate the two points in each pair while keeping the central gap, then apply the proof of (26) in a small complex disc. The positive heat factor is immaterial to measure classes. Let $\mu$ be a finite sum in the sense of a countable positive weighted mixture of the $\mu_r$ over a countable dense set of positive radii, with summable total masses. Then
```math
       \mu_{x(h)}\ll\mu,\qquad \mu_r\sim \mu
                   \quad\text{for Lebesgue almost every }r>0 .
\tag{31}
```
Moreover the measure obtained by averaging $\mu_r$ on **any** nondegenerate compact interval of positive radii is equivalent to $\mu$.

Indeed if a spectral projection kills the dense list it kills every $q_r(h)$ by continuity and $x(h)$ by (9). To check the simultaneous claim for all measurable sets, restrict to the separable joint spectral subspace generated by that countable list, and disintegrate it over $\mu$. On every complex disc of vector analyticity the Taylor series converges absolutely in the fiber norm on smaller discs for almost every momentum. This follows by integrating the sum of the coefficient norms times the smaller radius powers, using Cauchy–Schwarz with the finite measure and the Hilbert-space Cauchy bounds. Use countably many such discs and agreement on countably many common points to get a fiberwise real analytic curve on $(0,\infty)$. For $\mu$-almost every momentum at least one dense-list value is nonzero by construction. The zeros of that fiber curve are therefore isolated. Fubini's theorem proves (31) and the interval assertion. This is a measure-class inclusion. It does not supply a uniform lower bound on a Radon–Nikodym derivative.

## 6. A massless theory with gapped trace, generating all its own stress

A tensor product of a massless conformally improved scalar and a massive improved scalar has canonical charges and a gapped trace. In that elementary example the trace algebra acts on the massive factor alone. Equality (13) rules out this explanation of a hidden sector. There is a more serious test of the inference from the trace two-point function. The following example has the equality of local algebras, the physical Poincaré charges, and a trace gap, while its trace four-point measurement has a strictly positive power-law tail at **every** internal separation.

Let $U,V$ be independent free real scalars, respectively massless and of mass $b>0$ in four dimensions, in their ordinary product Fock vacuum. Wick ordering is understood. Use Minkowski signature $g=(+---)$, set $W=2V+\eta U$ with $\eta\ne0$ real, and add to the sum of the two conformally improved scalar stresses the improvement
```math
       \tfrac{\eta}{3}(\partial_\mu\partial_\nu-g_{\mu\nu}\Box):UV: .
```
The total is a symmetric conserved stress, with trace
```math
 \Theta=b^2:V^2:-\eta\Box:UV:
 =b^2:(V^2+\eta UV):-2\eta:\partial U\cdot\partial V: .
\tag{32}
```
The improvement preserves the local Poincaré commutators. In its time row the $00$ component is a spatial Laplacian, while $0i$ is a spatial derivative of a time derivative. Integration by parts with constants or the affine Killing velocities leaves zero in the bulk, and cutoff derivatives are spacelike to the word. In particular the boosts have only the spatial first moment of the Laplacian and a spatially constant coefficient of a mixed derivative. The canonical free charge action follows from the equal-time canonical relations and conservation. The joint vacuum is simple, and the full physical gap is zero. On the vacuum the trace creates only $VV$ and $UV$ pairs. On the latter its multiplier is $\eta(p_U+p_V)^2$ up to a sign convention, and its threshold is $b$. Thus the trace has a strictly positive vacuum spectral threshold, including on the stress-generated subspace.

### 6.1. Exact local reconstruction using timelike commutators

Here the special property of dimension four is propagation of the free massless commutator on the light cone. Work at strictly future-timelike displacements $z=x-y$. Let $[V(x),V(y)]=i\Delta_b(z)$ in the commutator convention used for this proof. Inside this cone $\Delta_0$ vanishes and
```math
       \Delta_b(z)=c_b(1-b^2z^2/8+O((z^2)^2)),\qquad c_b\ne0 .
\tag{33}
```
One can obtain (33) from the causal Cauchy solution directly. The massless kernel, up to overall sign, is $\operatorname{sgn}(t)\delta(z^2)/(2\pi)$, as follows by the spherical Fourier integral. Inside the forward cone add $\theta(z^2)f(z^2)$ to that kernel. Since $\Box f(u)=4u f''(u)+8f'(u)$, matching the coefficient of $\delta(z^2)$ gives $4f(0)=-b^2/(2\pi)$ with that sign. The interior Klein–Gordon equation gives $8f'(0)=-b^2 f(0)$ and the remaining power series recursively, converging for every finite $u$. Use odd continuation in time. The correction has zero initial data at the vertex because its spatial support at fixed small $t$ has volume $O(|t|^3)$. This verifies the formula by uniqueness.

In a commutator of two Wick quadratics below we remove the scalar vacuum expectation and divide by $i$. The remaining terms are the single commutator contractions with the unused fields normally ordered. This is the Wick formula with the two orders subtracted. The following identities are available in any open region containing the compact tests and all sufficiently small offsets.

* At $x=y+z$ and $y$, take the commutator of two copies of (32) and let $z$ tend to zero through future-timelike points. Only $V$ can contract there. The derivatives of $\Theta$ with respect to $V,\partial_\mu V$ as polynomial variables are $b^2 W,-2\eta\partial^\mu U$. The first derivatives of $\Delta_b$ vanish in the limit and $\partial_{x^\mu}\partial_{y^\nu}\Delta_b\to c_b b^2 g_{\mu\nu}/4$. Dividing by $c_b$ gives the local field
```math
             A=b^4:W^2:+\eta^2 b^2:(\partial U)^2: .
```
* Commuting $A(x)$ and $A(y)$ at such separation gives exactly $16 b^8\Delta_b(z):W(x)W(y):$, since $[W(x),W(y)]=4i\Delta_b(z)$ there. Thus the bilocal product of $W$ is available for nearby timelike points. Taking limits and derivatives gives $:W^2:$ and all its normally ordered derivatives with arbitrary derivatives on either leg.
* Commuting $\Theta(x)$ with $:W^2:(y)$ gives
```math
       4 b^2\Delta_b(z):W(x)W(y):
       -8\eta\,\partial_\mu\Delta_b(z):\partial^\mu U(x)W(y): .
```
The first term is known. Put $z=t v$ with $v$ fixed future timelike, divide the remainder by $t$ and take $t\downarrow0$. By (33) the result is a nonzero constant times $:v\cdot\partial U\,W:$. Four independent such $v$ give $:\partial_\mu U\,W:$ for each $\mu$.
* Commuting two of these last fields gives $4\Delta_b(z):\partial_\mu U(x)\partial_\nu U(y):$ and hence the coincident derivative products. The divergence of $:\partial^\mu U\,W:$ gives $:\partial U\cdot\partial W:$ since $\Box U=0$. Now (32) is
```math
 \Theta=\tfrac{b^2}{4}:(W^2-\eta^2 U^2):
                   -\eta:\partial U\cdot\partial W:
                   +\eta^2:(\partial U)^2: .
```
This determines $:U^2:$. Also $\Box W=-b^2 W+\eta b^2 U$ determines $:WU:$ from $:W\Box W:$ and $:W^2:$. We have all the undifferentiated scalar quadratics. To get the mixed derivative products use $:\partial_\mu U(x)W(y):$ contracted with the radial derivative of $\Delta_b$ above. Its first Taylor coefficient along $x=y+tv$ after division by $t$ gives $:v^\mu v^\nu\partial_\mu\partial_\nu U\, W:$ by (33). Polarization recovers $:\partial_\mu\partial_\nu U\,W:$. Differentiating $:\partial_\mu U\,W:$ now gives $:\partial_\mu U\,\partial_\nu W:$. Consequently both canonical kinetic tensors and all the improvements in the chosen total stress have been recovered.

Here are domain details for this example. They matter because the massless particle number is unbounded on every nonzero energy window. For a test amplitude $f(\mathbf p)$, use invariant mass-shell measure $d\gamma=d^3p/((2\pi)^3 2E)$. On finite-particle vectors the annihilation bound is
```math
     \|a(f)P_s\|\le\sqrt{s}\,\|f/\sqrt E\|_{L^2(d\gamma)} .
```
It follows by integrating with the energy weight and Cauchy–Schwarz. For creation add $\|f\|_{L^2(d\gamma)}$ by the canonical commutator. With bounded momentum cutoff, polynomial derivative amplitudes of point fields obey both estimates uniformly under real translations. At zero mass the worst integral near zero is a constant times $\int_0^1 dp$, which is finite. In a bounded external energy rectangle every momentum of a normally ordered quadratic is bounded by the larger end of the cuts, since annihilated quanta come from the input and created quanta go to the output. Thus these quadratics, including the bilocal normally ordered ones with all fixed derivatives, have compatible point forms of polynomial growth. Their translated central smears preserve the smooth-energy domain by the band summation in §3.1. Dependence on the relative displacement is smooth there, including zero, for normally ordered products. The same estimates with additional polynomial amplitudes justify differentiation.

For the commutators, start with smooth compact tests on a product neighborhood of strictly timelike pairs and use the Wick identity on the finite-particle core. The central-smeared identities extend on the smooth-energy domain by the above bounds, approximating each joint test by tensor tests. At each strictly timelike relative displacement use a smooth approximation to that displacement inside the timelike region. Subtract the scalar before shrinking the displacement further. On the right only normally ordered products and smooth coefficients remain. This justifies the indicated limits and derivatives. To see affiliation, use the time-smoothed commutant from §3.3 on a slightly smaller region. It commutes on the common domain with the trace smears, hence with each successive product, subtraction, derivative and limit just used. All statements allow an arbitrarily small enlargement of a given compact support inside the chosen open set. Strong convergence of the smoothed commutant and graph closure finish the argument. The reverse inclusion is linear. This proves (13) for the example too.

### 6.2. What the scalar four-point reading sees

Set $D(r)=\int_0^\infty (4\pi u)^{-2}\exp(-b^2u-r^2/(4u))\,du$, the massive scalar Euclidean pair. For spatial separation $z=rn$, projection of the two trace insertions onto two $U$ quanta contracts the two massive legs. In Euclidean notation, with $U_\pm$ at the two endpoints and colons understood on all remaining products, the result is
```math
 \eta^2\left[b^4 D\,U_+U_-+
 2b^2 D_\mu(\partial_\mu U_+\,U_--U_+\,\partial_\mu U_-)
 -4D_{\mu\nu}\partial_\mu U_+\partial_\nu U_-\right] .
\tag{34}
```
Here $D_\mu,D_{\mu\nu}$ differentiate the four-dimensional radial function in $z$. This follows by continuing $-\Box$ to the positive Euclidean sum of second derivatives, so that the cross term is $b^2 UV+2\partial U\cdot\partial V$. The term with two massive squares has no massless two-particle part. Any other centered component after the pair difference has a massive quantum. The orientation difference removes the vacuum.

For fixed $r>0$ expand the massless amplitudes at small momentum. The first term that survives the orientation difference is
```math
 2\eta^2\left[A(r):U\partial_1\partial_2 U:
      -(A(r)+4B(r)):\partial_1 U\,\partial_2 U:\right],
 \qquad
 A(r)=b^4 r^2 D(r)/4+2b^2rD'(r),\quad
 B(r)=D''(r)-D'(r)/r .
\tag{35}
```
Indeed the second-order term of $U_+U_-$ is $r^2(U\partial_n^2U-(\partial_n U)^2)/4$. The first-order term of the difference multiplied by $D'$ has the same bracket times $r$. The anisotropic second derivative of $D$ is $B(r)n_i n_j$. At long Euclidean lag, rescale both massless momenta by the inverse lag. The heat weights and polynomial amplitudes justify dominated convergence after this Taylor expansion. For example the remainder of each spatial exponential is bounded by a constant times the corresponding higher power of its real phase. All terms containing a massive quantum are exponentially damped with the fixed external padding. The two displayed massless quadratic fields have zero cross correlation on the time axis. Their axis coefficients from the massless propagator $1/(4\pi^2|x|^2)$ are $8/(16\pi^4)$ and $4/(16\pi^4)$ respectively. Therefore
```math
 \lim_{T\to\infty}T^8\mathcal B_h(T,r)
     =\frac{\eta^4}{\pi^4}
             \left(2A(r)^2+(A(r)+4B(r))^2\right)>0.
\tag{36}
```
Strict positivity follows from $B(r)>0$, by the positive heat integral with extra factor $r^2/(4u^2)$. Compact intervals in $r>0$ give uniform bounds in the Taylor proof.

This adversary also shows why an anomaly assumption needs its full normalization. At short distance $r^8\langle\Theta(r e_0)\Theta(0)\rangle_c\to12\eta^2/\pi^4$, from the derivative term of (32). The logarithmic Wilson suppression is absent. The leading normalized difference $r^4 Q_r$ gives $-16\eta^2/\pi^2$ times $:\partial_1 U\,\partial_2 U:+:\partial_1 V\,\partial_2 V:$ by single contractions. The undifferentiated terms have lower singularity. This is the Euclidean kinetic shear up to the stated normalization. Its difference from the improved shear consists of Hessians, invisible even to the curl $\partial_1 T_{23}-\partial_2 T_{13}$. Thus the charge action, trace gap, recovery of the local algebra and sensitivity of a trace-pair curl do not by themselves exclude this gapless example. The exact shear coefficient and the logarithmic trace law distinguish the Wilson case.

## 7. Why the free scalar example cannot be repaired by changing its improvement

Here is a rigidity check on the preceding counterexample. Take finitely many independent real scalar fields with arbitrary nonnegative masses and assume the symmetric local stress is a Lorentz-covariant Wick polynomial of engineering degree at most four, generating translations of the individual fields. Constants with dimensions, including masses, are fixed coefficients in this count. Assume that there is at least one massless scalar and that the vacuum trace has a positive threshold. Then **no** choice of this stress has the property that the leading $r^{-4}$ orientation difference of its trace pair is a nonzero multiple of its own shear. This statement uses the full shear and tests the phenomenon before imposing the stronger logarithmic Wilson normalization.

Here are details of the classification used in the proof. Modulo the free equations of motion every such stress is of the form
```math
 T_{\mu\nu}=T_{\mu\nu}^{\rm min}
   +(\partial_\mu\partial_\nu-g_{\mu\nu}\Box)
       \left(:\phi^t D\phi:+v^t\phi\right)+c\,g_{\mu\nu}\mathbf1
\tag{37}
```
with $D$ real symmetric. To check it, conservation separates by Wick degree. A linear term is a Hessian plus a metric multiple of a field, and conservation fixes the metric term to give the improvement in (37). Cubic and quartic terms can only be metric multiples without derivatives by the degree and index count. Conservation kills them. The general quadratic has terms
```math
  :\partial_\mu\phi^t A\partial_\nu\phi:
 +:\phi^t B\partial_\mu\partial_\nu\phi:
 +g_{\mu\nu}\big(:\partial_\alpha\phi^t C\partial^\alpha\phi:
                  +:\phi^t E\phi:\big),
```
with $A,C,E$ symmetric. The coefficient of independent first derivatives times trace-free second derivatives in its divergence is $A+B+2C$, so it vanishes and $B$ is symmetric. These polynomial jet comparisons can be made on free coherent-state expectations, which replace Wick products by the corresponding classical products. Values and first derivatives and the independent trace-free part of the Hessian are freely variable at a point by smooth compact Cauchy data. Subtract the improvement with $D=B/2$. The remaining kinetic coefficient is $A'=A-B$ and the remaining contracted derivative coefficient is $-A'/2$. Conservation now gives $2E'=\operatorname{diag}(m_i^2) A'$ for the adjusted metric term, so $A'$ commutes with the mass matrix. The equal-time spatial translation commutator on $\phi_i$ implements the gradient of $\sum_j A'_{ij}\phi_j$. Therefore $A'=1$, proving (37).

In Euclidean continuation the leading two-derivative part of the trace is
```math
              :\partial_a\phi^t B_0\partial_a\phi:,\qquad B_0=1+6D .
```
The massless-to-massless block $(B_0)_{LL}$ must vanish for a trace threshold. Indeed a nonzero entry creates a pair of those massless species with amplitude proportional to their Minkowski momentum inner product, nonzero on open sets at arbitrarily low energy. For this symmetric matrix the unordered species amplitudes cannot cancel one another. Conversely the other linear and quadratic terms in the trace involve a mass factor on at least one massive species. In particular $D_{LL}=-1/6$ times the identity on the massless block.

The leading single contraction at spatial separation $rn$ is obtained from
```math
 \langle\partial_a\phi(rn)\partial_b\phi(0)\rangle
     =\frac{\delta_{ab}-4n_a n_b+o(1)}{2\pi^2r^4} .
```
It follows by the same heat integral as in §6.2. Double contractions cancel between the two orientations. The other contractions have lower scaling powers because at least one leg is undifferentiated. With fixed heat padding the normally ordered remainders converge under the point limit by their shell amplitudes and exponential damping. Hence
```math
     r^4 Q_r[h]\ \longrightarrow\
          -\frac{16}{\pi^2}:\partial_1\phi^t B_0^2\partial_2\phi:[h].
\tag{38}
```
If $B_0=0$, this leading term is zero. If it is nonzero, the right side still cannot be a nonzero multiple of the shear in (37). In the two-particle massless block the latter contains the terms $:\phi_i\partial_1\partial_2\phi_i:$ with nonzero coefficients. Their amplitudes have the monomials $p_1p_2+q_1q_2$, linearly independent of $p_1 q_2+q_1p_2$ on the product of massless shells. The heat multiplier never vanishes. This proves the assertion. The same obstruction applies if a freely chosen normalization of $Q_r[h]$ is used when $B_0\ne0$, since (38) then fixes the only possible nonzero limiting direction.

For $B_0=0$ the trace contains only massive fields up to constants and cannot see the massless factor at any normalization. Linear improvements involving a massless scalar have zero trace and add no two-particle term that could change the argument. The finite free scalar class therefore fails either (13) or the direction of (9). This rigidity conclusion is specific to that class. It supplies no classification of the interacting infrared scaling limits in [the stress alternatives](ward.md#7-what-can-be-said-without-the-sign-hypothesis).

## 8. Periodic Wilson measurements and character selection

Every expression $\mathcal B_h(T,r)$ is a signed sum of four **raw** trace four-point functions at distinct points with center lag $T+2h$, including the two cross terms with a minus sign. Each of those four functions uses the one trace label and hence a preimage under the microscopic label map. Reflection gives a positive sum as a whole. The same-character expectation of $Q_r$ vanishes even in phases with a nonzero trace mean. There is no contribution from a random phase mean to the long-time signal of $Q_r$.

For a fixed set of parameters approximate separated points by small disjoint smooth test supports. Take the mesh limit at fixed physical period, then the prescribed increasing volume refinement, then the separated point limits. For an integral on a fixed nondegenerate interval of $r$ one can take compact quadrature in the limiting functions. These steps use the [Wilson convergence predicate](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean#L18-L39), the actual hierarchy, and the [field and phase rules](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L117-L135). In (23) take these limits at each fixed $n$ before letting $n$ grow. A joint diagonal limit at arbitrarily small mesh and growing physical lag has not been justified here.

The ordinary periodic reading is the phase average. The interval test (25) shows, by Fatou's lemma applied after multiplication by $e^{T^{1/3+2\epsilon}}$, that a periodic upper bound $C e^{-c T^\beta}$ along an unbounded sequence with $\beta>1/3$ would imply a gap for almost every phase. Here take $1/3+2\epsilon<\beta$. The set of phases without a gap is measurable. For example it can be read by the spectral lower edge of the shear via (20), (21) and the large-time limit of the logarithm of its positive heat pair.

There is a useful quantitative version for (23). If $\mathbf E$ denotes phase average and $\mathcal Z$ the set of gapless phases, then
```math
 b_0^2\,\Pr(\mathcal Z)
       \ \le\ e\left(\sum_{j\ge0} 2^{8(j+2)}w(2^j)^2\right)
                          \limsup_n \mathbf E U_n .
\tag{39}
```
All the estimates in (18) can be uniform over the phases of the fixed hierarchy. The finite-grade Lorentz matrices are the same by the [common spin assignment](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/EveryPhase/Pack.lean#L117-L132). The constants in (17) are bounded using the energy window $2<E<3$, or $E<3$ for the null shell, uniformly by the same slab estimates as in [the point bound](ward.md#11-recovering-all-field-products-from-slabs). Only finitely many grade and orbit components occur at the fixed depth. The form of (19) with $\lambda_0$ used on the observed signal and the common ratio $\lambda_0/\lambda\to1$ gives
```math
 \limsup_n s_n^{-8}\mathbf E V_X(s_n)^2
       \le e\limsup_n\mathbf E U_n .
```
Use Minkowski's inequality in the phase norm for the uniform error. By monotonicity of $V_J$ and of $w$ in opposite directions, the square of the left side of (21) before its lower bound is at most $\sum_{j\ge0} w(2^j)^2 V_X(2^{j+2}\sigma)^2$ by (20). Average over phases and take $\sigma=2^{-n}$. If the right side of (39) is finite, the normalized averaged shear masses are bounded on **all** dyadic scales by the preceding estimate, the finite intervening energies and the uniform ultraviolet law. The sum is then dominated by a summable sequence and (39) follows.

In particular a vanishing periodic limit would give a gap in almost every phase. The inequality gives no common positive mass scale across such phases. A specific character of zero probability needs its own readings or the separate [phase selection by separated words](distant.md#4-what-can-be-charged-to-a-wilson-construction). The extrapolation from the Wilson ultraviolet comparison to a strict infrared saving is precisely what remains to be proved.

