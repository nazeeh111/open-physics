# Transmission through a Wilson slab after recording a sparse grid

This note concerns the **actual four-dimensional Wilson measure** and the positive count features in [the wall paper](../paper/walls.tex). No spectral gap is assumed. Conditioning only on a grid of link products and small neighborhoods of rare cells gives a uniformly convex problem for the other links, even at logarithmic weak-coupling tuning. It permits a bound for the complete count wall in total variation, independently of the sizes of the count entries. The remaining unknown is the **unconditional** transmission of those retained records. A separate single-step calculation identifies a genuinely nonabelian improvement, and explains its limitation.

All distances through Section 6 count lattice steps. Let the spatial side be $N$, the even time period $u=2m$, and let $G$ be a compact connected matrix Lie group in a fixed faithful unitary representation. Use probability Haar on the links, the normalized real Hilbert–Schmidt inner product in the representation, and the bi-invariant metric it induces on the Lie algebra. Write $W(g)=1-\operatorname{Re}\operatorname{tr}(g)/q$, with $q$ the dimension of the representation. Thus $W(g)=|g-I|^2/2$ and $W(g)\asymp d_G(g,1)^2$. Each square contributes $e^{-\beta W(U_p)}$, with no change in the coupling while comparing lengths. Positive constants below can depend on the group and representation. Natural logarithms are used.

## 1. What can be kept and what can be dropped

Write $T$ for the Wilson transfer on spatial links, $K=T/\|T\|$, $Z_j=\operatorname{Tr}K^j$, and
```math
 S_g=\frac{\sum_{i>g}\lambda_i^u}{Z_u}
```
for the ordered eigenvalues of $K$. All multiplicities, including winding sectors, are retained. Take integer grid size $s\ge2$. For clarity take $N,u\ge 20s$, first supposing $s$ divides $N$ and $m$. The argument permits rectangular grid intervals of lengths between $s$ and $2s$. Use a repeating half-period pattern for the time grid. Let $w$ be a grid-aligned radius with $20s\le w<m/4$ and write $p=2w+1<m$ for the strip length.

**Theorem 1.** Suppose $\beta\ge C s^{14}\log(2s)$. There is an explicit record $\Theta$ local to the strip from time $-w$ through $w+1$. Its translated copy $\Theta'$ is centered on the opposite cut. The record uses

* one product of fine links per directed positive grid edge, in total at most $C N^3 w/s^4$ group elements,
* a bit per grid cell and, for each flagged cell, at most $Cs^4$ additional link coordinates.

For any $k$ prescribed distinct cells the probability all are flagged is bounded by
```math
      \big(C s^4 \exp(-c\beta/s^{14})\big)^{k/C}.               \tag{1}
```
One may extend the recorded strip by $Cs$ and use all cells intersecting the desired strip instead of dropping the outer few layers in the construction below.

Let $A$ be the untruncated Poisson count wall between times 0 and 1. For every bounded observation $Y$ of the links and auxiliary count draws outside the record strip, one has
```math
  \mathbb E\operatorname{TV}\big(\mathcal L(A\mid\Theta,Y),
                                \mathcal L(A\mid\Theta)\big)
 \ \le\ \varepsilon,\qquad
 \varepsilon=\min\{1,C\sqrt{\beta N^3}\,s^{5/2}
                    \exp(-c w/s^{5/2})\}.                       \tag{2}
```
This assertion concerns the whole law of $A$, not just bounded count moments. It also holds for a wall of raw spatial links. Grid variables are expressed in a rooted gauge. The observation outside is made on fine links. The strip definitions below keep every gauge tree used by the central observation inside the strip.

Write $P$ for the joint probability of $\Theta,\Theta'$, $\mu$ for their common marginal, and
```math
       F(\theta,\theta')=\sqrt{\frac{dP}{d(\mu\otimes\mu)}(\theta,\theta')},
 \quad R_g=\inf_{\operatorname{rank}D\le g}
                \|F-D\|_{L^2(\mu\otimes\mu)},\qquad
       \Delta= Z_{u-2p}/Z_u-1 .
```
The rank is ordinary matrix rank, or the dimension of the range as an integral operator for continuous records. No sign constraint is imposed on $D$. Then
```math
        \boxed{\quad |\sqrt{S_g}-R_g|\le\sqrt{2\Delta}
                                               +2\sqrt\varepsilon .\quad} \tag{3}
```
In particular let $\gamma$ be a symmetric probability coupling of two copies of $\mu$, with positive semidefinite conditional operator $J$ on $L^2(\mu)$ and trace at most $g$. One can condition two independent draws on a common class from any partition into at most $g$ measurable pieces. Then
```math
       R_g^2\le
    \mathbb E_{\gamma}\operatorname{TV}\big(
       \mathcal L(\Theta'\mid\Theta_1),\mathcal L(\Theta'\mid\Theta_2)\big).
                                                                    \tag{3a}
```
The expression $\mathcal L(\Theta'\mid\Theta_i)$ denotes evaluation of the original one-circle conditional distribution at the $i$-th draw. Neither new circle weights nor a postulated effective gauge action appear. The estimate does not require mixing between different classes. A class can carry a discrete winding label measurable from the recorded data, subject to the trace budget. Passing from the exact count marginal to a finite one is addressed below.

If $\beta$ is comparable to $\log N$, $u$ is comparable to $N$, and $s\asymp\beta^\kappa$ with $0<\kappa<1/14$, choose $w\asymp C_*s^{5/2}\log N$ with $C_*$ sufficiently large. Then $\varepsilon$ is below any prescribed inverse power of $N$, and the mean fraction of recorded links in the strip tends to zero. This is compression **relative to the slab**. In this choice of parameters $w/s^4$ need not tend to zero, so cardinality alone need not improve on using a single wall. In units of physical time the strip width $aw$ goes to zero when $Na$ stays fixed. If in addition $\log Z_{u/2}$ stays bounded, then the final error in (3) is $O(\sqrt{w/u})$ by convexity of $\log Z_j$. More generally it suffices that $(w/u)\log Z_{u/2}\to0$. These heat-trace statements are conditions on the same parameters and shape, separate from the unconditional (1) and (2). For the represented histories and the auxiliary rectangles covered by [the pressure note, §10, (28)](pressure.md), its human argument supplies this boundedness when the physical sides are fixed positive lengths. This use is conditional on the represented inputs of that note, including use of the parent bare coefficient on the auxiliary torus.

## 2. Coordinates on the grid and the rare cells

Partition each axis into intervals as above, with one root at the lower corner of each half-open four-cell. At a vertex in a cell take the canonical path from its root by increasing the coordinates in order $4,3,2,1$. Their union is a rooted tree in that cell. Gauge all its links to the identity, leaving the gauge at the root fixed. In these coordinates the original product Haar measure is product Haar on the non-tree links and on the removed vertex frames. Indeed tree integration is triangular, and conditionally on the tree each other link is merely left and right translated. The Wilson density is independent of the removed frames.

For a fine oriented edge crossing between cells $b,b'$, use as reference the product of the straight coarse edge from the root of $b$ to the root of $b'$. This product $C_{bb'}$ is the one remaining crossing link on that straight path after the tree gauge. Keep it as a grid variable. The reference for an edge internal to its cell is one. Write the remaining off-tree, non-grid link as $Z_e C_{bb'}$ or $Z_e$, respectively. The variables $Z_e$ have product Haar as reference conditional on the grid variables. Assign them to the half-open cell of their tail. The closed cell means the same box including its upper faces. Fine edges in a closed cell can be assigned to adjacent half-open cells as well.

Here is a deterministic estimate on one closed cell. Each $Z_e$ assigned to it is a loop word in the ungauged variables along a canonical root path, the edge, the inverse endpoint path and, for crossings, a reversed coarse edge. It can be reduced by interchanges of adjacent positive steps and cancellations, with at most $C s^2$ elementary faces. The same holds for every coarse plaquette on that closed cell. Hence
```math
   d_G(Z_e,1),\ d_G(C_{\square},1)
                    \le C s^2\max_{p\ \mathrm{in\ cell}} d_G(U_p,1).
                                                                    \tag{4}
```
For an edge assigned at a tail, the endpoint path in this formula is the canonical path from its own root. All compared paths are monotone paths from the same lower corner, with the full crossing coordinate moved to the beginning in the second path.

A linear counterpart is needed. For a variation $v_e$ on the off-tree, non-grid links of a **flat** box, set it to zero on every tree and coarse-wire link. Then
```math
               \sum_{e\text{ assigned to cell}} |v_e|^2
                 \le C s^5\sum_{p\text{ in cell}}|(dv)_p|^2,       \tag{5}
```
where $dv$ is the signed sum on the four edges of a face. This follows by the same interchanges. For a noncrossing edge in direction $i$, move its final step back through the steps in coordinates $j<i$, using at most $Cs$ faces. For a crossing edge, the same operation makes a whole run in direction $i$. Move that run to the beginning across each $j>i$, using rectangles with at most $Cs^2$ faces in total. Cauchy–Schwarz gives a factor $Cs$ in the first case and $Cs^2$ in the second. Each face occurs at most once in each reduction, since each transverse direction is crossed only once. Even charging every face to all $O(s^4)$ noncrossing or all $O(s^3)$ crossing edges proves (5). For links lying on the upper boundary the canonical paths from the corresponding upper root are also tree paths, so they have zero variation. For a flat coarse background on a closed cell we can transport everything by fixed gauges at its corners to reduce to this calculation. These gauges are held constant inside each corresponding half-open cell.

Fix one orthonormal Lie algebra basis and take $\rho=\rho_0 s^{-5}$, with $\rho_0>0$ a sufficiently small group-dependent constant. A cell is flagged when any $Z_e$ assigned to it is outside the exponential image of the coordinate cube $[-\rho,\rho]^{\dim G}$, or any of the coarse plaquette holonomies on the cell has distance from the identity greater than $\rho$. The exponential is taken in a fixed injectivity neighborhood. Record the flag and, for a flagged cell, every $Z_e$ assigned there or to cells within one coarse step in maximum norm. The latter is a buffer, not an estimate of the probability of a bad boundary. Conditional on the record the remaining variables range over a product of coordinate cubes. On fixed neighboring cells all restrictions are entirely measurable from the record. There is no conditioning on a complicated joint event in the unrecorded variables.

We give the probability estimate directly. For any collection $\mathcal P$ of distinct plaquettes at any coupling,
```math
        \mathbb E\exp\left((\beta/8)\sum_{p\in\mathcal P}W(U_p)\right)
                                                \le e^{C|\mathcal P|}. \tag{6}
```
For a proof assign each plaquette one of its two axes. Apply Hölder over the four classes. With the assigned axis used as time, halving the coupling of a selected crossing plaquette replaces the Gaussian kernel $e^{-\beta |x-y|^2/2}$ of its spatial link by $e^{-\beta |x-y|^2/4}$. On the ambient Euclidean space of dimension $D$ the latter is at most $2^{D/2}$ times the former in positive-kernel order, by comparing the two Fourier transforms. Restriction to the group preserves that order, as do tensor products with other nonnegative operators, multiplication by spatial half weights on both sides and compression by the same gauge projection. Use the original normalization for both kernels. In the cyclic integral, Schatten Hölder with exponent equal to the time period, and eigenvalue monotonicity on each modified cut, give an upper bound of $2^{D/2}$ per changed plaquette on the ratio of partition functions. The exponent $1/8$ allows the four Hölder factors. This is the Gaussian version of the joint defect comparison, also used in [the gauge-geometry note](geometry.md), equation (6n).

For one flagged cell (4) forces at least one elementary distance at least $c s^{-7}$. Select a subfamily of at least $k/C$ pairwise disjoint closed cells from $k$ prescribed distinct cells by bounded overlap. Choose the witnessing face of each, at most $C s^4$ choices per cell, and apply (6). This gives (1) with enlarged constants, taking the bound one when needed. The estimate is on prescribed cells, without an assumption about independent defects. In particular some flags may be present on a large physically fixed lattice even if their individual probabilities are small. Their values are kept, not discarded.

## 3. Convexity after conditioning

Consider the unrecorded $Z_e=\exp z_e$. The negative log density for these coordinates is the Wilson action plus the negative logarithm of the exponential-chart Haar Jacobians, up to constants. For the moment use the records everywhere. Call the resulting potential $V$. We claim uniformly throughout its domain that
```math
      c\beta s^{-5} I \ \le\ \nabla^2 V\ \le\ C\beta I.           \tag{7}
```
Terms with two different fine links vanish unless both links appear on a common elementary face. This remains true if we freeze any further link coordinates.

To prove (7), restrict a variation to off-tree coordinates and extend it by zero on all fixed links. In every closed cell whose tail variables include a free one, all adjacent cells whose variables enter its closed box are good, by the one-step buffer. The products on coarse plaquettes of the box are within $\rho$ of one. Pick corner gauges, constant throughout the corresponding half-open cells, so that all coarse links on this box are within $C\rho$ of one. One can take paths in coordinate order from a single corner and interchange coarse steps. The constant is uniform since there are only sixteen corners. It follows that all fine links on the closed box after these rotations are within $C\rho$ of one. Each varying logarithm undergoes a fixed adjoint rotation of its argument. At zero logarithms and identity background the Hessian of $W(U_p)$ is exactly the square of the ordinary curl on the variation. Smoothness and bounded incidence therefore imply on that box
```math
 \sum_{p\text{ in box}}\nabla^2 W(U_p)[v,v]\ \ge\
   c s^{-5}\sum_{e\text{ assigned to box}}|v_e|^2
             - C\rho\sum_{e\text{ in box}}|v_e|^2 .
```
Here (5) is used in the fixed local frames. Different boxes may use different corner gauges. To pass to the global sum, first add $C\rho$ times the incident squared variations to each affected face Hessian so that every summand is nonnegative. Sum the resulting box inequalities, using bounded multiplicity of closed boxes, then subtract the added errors once. Every affected face belongs to such a small neighborhood, since it touches a free link and hence no flagged tail cell. For a face beginning in a neighboring good cell use its own corner gauges for this last pointwise lower bound. Taking $\rho_0$ small gives a positive constant times $s^{-5}$. The Jacobians have bounded log Hessian, absorbed since $\beta\gg s^5$. The upper bound follows by bounded incidence and smoothness on compact coordinate neighborhoods. Notice that (7) was obtained after conditioning and gauge fixing. A pointwise convexity assertion for the original ungauged Wilson density would not follow.

### Covariance beyond a buffer

We include a finite-dimensional estimate to specify exactly which boundary conditions are allowed. Use a rectangular domain in the coordinates, with law $d\mu=e^{-V}dz/\int e^{-V}$ and $V$ smooth on a neighborhood. Suppose $\nabla^2 V\ge m_0 I>0$, with absolute Hessian row sums at most $M_0\ge m_0$. Join coordinates in a graph when their mixed derivatives can be nonzero. For functions $f$ of coordinates in $A$, and smooth $h$ with its gradient supported in coordinates at distance at least $d$ from $A$,
```math
 |\operatorname{Cov}_\mu(f,h)|\le
     C m_0^{-1/2} e^{-c d\sqrt{m_0/M_0}}
            \sqrt{\operatorname{Var}_\mu f}\,
            \big(\mathbb E_\mu |\nabla h|^2\big)^{1/2}.          \tag{8}
```

Here are proof details for the rectangular boundary. For smooth $f$ solve the Neumann problem
```math
       (-\Delta+\nabla V\cdot\nabla)b=f-\mathbb E f.
```
For the weak problem the energy is coercive on the mean-zero space by the ordinary Poincaré inequality on this finite rectangle and the positive upper and lower density bounds at the fixed parameters. The weak solution has two square-integrable derivatives. In fact $-\Delta b=f-\mathbb E f-\nabla V\cdot\nabla b$ with ordinary homogeneous Neumann data and a square-integrable right side, so the product cosine expansion proves the assertion directly. For $b_i=\partial_i b$, differentiating the weak equation gives
```math
   \mathbb E \nabla b_i\cdot\nabla v
    +\sum_j\mathbb E\,V_{ij} b_j v =\mathbb E\,(\partial_i f)v
```
for $v$ vanishing on the two $i$-faces. One justification is to approximate $b$ in $H^2$ by finite cosine sums. They satisfy the differentiated identity with their own right sides, since the derivative normal to any other face vanishes for $b_i$ there. Move the derivative from each right side to $e^{-V}v$ in direction $i$, so convergence of the undifferentiated right sides in $L^2$ suffices. The traces of $b_i$ vanish on the $i$-faces. Thus $v=b_i$ is allowed. Summing yields $m_0\mathbb E|\nabla b|^2\le\mathbb E\nabla f\cdot\nabla b=\operatorname{Var} f$.

Next use $v=w_i^2 b_i$, with $w_i=\exp(\theta d(i,A))-1$, capping the distance at an arbitrary large value. The right sides sum to zero. Symmetrization writes the Hessian contribution as
```math
    \mathbb E\, (w\nabla b)^\top V''(w\nabla b)
       +\frac12\sum_{ij}\mathbb E\, V_{ij}(w_i-w_j)^2 b_i b_j .
```
For adjacent indices $(w_i-w_j)^2\le C\theta^2(1+w_i)(1+w_j)$ when $0<\theta\le1$. The second term costs at most $C M_0\theta^2\mathbb E(|w\nabla b|^2+|\nabla b|^2)$. Take $\theta=c\sqrt{m_0/M_0}$ with $c$ small, then remove the cap. This gives $\mathbb E|w\nabla b|^2\le C\mathbb E|\nabla b|^2$. Pairing $\nabla b$ against $\nabla h$ proves (8), including small $d$ by the unweighted estimate. Approximation in $L^2$ of the marginal on $A$ extends the result to bounded measurable $f$. No derivative of the measured observable is needed.

### Applying the covariance estimate

In the strip of Theorem 1 retain the records of Section 2 only where all required tree, grid and neighboring cells fit inside the strip. Use as the test domain all the free variables in the **middle half** of the strip, chosen by the times of their assigned cells, and condition on every other coordinate. The extra margin determines all grid variables, all flags, and every neighboring frozen value needed for this domain from the strip record, except the free variables just beyond the two terminal faces of the test domain. At each of these faces, the adjacent free variables can take any values in their coordinate cubes. The domain is the same for any two admissible external assignments with the same record. If there are no free variables near the observation, its conditional distribution is already fixed.

Interpolate linearly between the two conditional potentials for the different outer free assignments. They satisfy (7) with the same constants, hence so does the interpolation. The difference $h$ of the potentials has nonconstant terms only within one fine step of the two terminal faces. There are at most $C N^3$ such links, with first derivatives bounded by $C\beta$ each. The interaction graph on fine link coordinates can change time by at most a bounded number of lattice steps per edge. A bounded observable of the central cut depends only on the fine coordinates near its time in these variables. In particular, given the two spatial slices and their temporal links, the Poisson cut can be drawn using extra independent common vertex frames and independent Poisson noises. The integrated distribution of this draw is gauge invariant at the two slices. Explicitly it uses the paired links $X^k_e,(g\cdot Y)^k_e$ where $g$ is the actual temporal transporter on those Wilson links and only the vertex frames $k$ are freshly drawn from independent Haar laws, with means $a_i(X^k_e)a_i((g\cdot Y)^k_e)$ of the wall paper. This prescription has the correct cut law by multiplying the two features and normalizing, then integrating the independent frames. For a raw slice observation integrate its independent removed tree frames. These frames and count noises are independent of the outside observation.

Differentiation along the interpolated potentials gives the negative covariance with $h$. Apply (8) with $m_0=c\beta s^{-5}$, $M_0=C\beta$, distance at least $cw$, and $\mathbb E|\nabla h|^2\le C\beta^2 N^3$. The result bounds the total variation uniformly over the two outer assignments by the right side of (2). Mixtures of these assignments given the record and arbitrary external data obey the same bound. This argument also provides a coupling that agrees on the entire central cut except with probability at most $\varepsilon$ by taking the common part of the conditional laws. No exchange of two unconditioned Gibbs fields is presumed.

## 4. The entire thermal spectrum through two strips

This part of the argument uses a reversible stationary reference law only for comparison, and does not replace the actual periodic law by the stationary one. Use the exact Poisson factorization of the physical transfer. Write $V$ from spatial Haar to count letters for the operator with the gauge-averaged feature times the spatial half weight as a row, divided by $\sqrt{\|T\|}$. Thus $V^*V=K$ and $W_*=VV^*$. The real kernel of $V$ is nonnegative. Let $\psi$ be the positive unit top eigenfunction of $K$ and $\phi=V\psi$ the positive unit top vector of $W_*$. Constant-zero cases at $\beta=0$ can be removed, and only large $\beta$ is used here.

The alternating ground chain on raw slices and count cuts has invariant marginals $\psi^2\,dX$ and $\phi_\alpha^2$ and reversible half-step densities $V(\alpha,X)/(\phi_\alpha\psi(X))$ relative to them. In either direction observations of temporal links and independent frames given the raw endpoints and the cut are drawn with the conditional density of the original factorization. Integration gives the exact Wilson link and count law on open arcs with the ground transform at their ends. To see this, multiply the two half-step factors, multiply by the reference mass of the middle letter and sum it out. The result is the gauge-averaged $K(X,Y)/(\psi(X)\psi(Y))$. Before summing, the independent frame integrations at the two endpoints of the count cut may be parametrized by their relative gauge $g$ and the common frame $k$. This restores precisely the temporal-link weight and the conditional Poisson draw in Section 3.

Use $\nu$ for one stationary strip law starting and ending on raw layers, with endpoints $l,r$, length $p$ and count cut $A$ in the middle. Put
```math
 P_j(x,y)=\frac{K^j(x,y)}{\psi(x)\psi(y)},\qquad
 H(\omega,\omega')=
       \frac{(W_*^m)_{A(\omega),A(\omega')}}{\phi_{A(\omega)}\phi_{A(\omega')}},
 \qquad B(\omega,\omega')=P_{m-p}(r(\omega),l(\omega')) .
```
Integrating the two intervening arcs shows that the density of the two actual periodic strips relative to $\nu\otimes\nu$ is $BB^\top/Z_u$. The two half-step ground multipliers cancel at each join. In this product reference,
```math
      \|B\|_2^2=Z_{u-2p},\quad
      \|H\|_2^2=\langle H,B\rangle=\langle H,B^\top\rangle=Z_u . \tag{9}
```
Indeed the first equality uses the two independent ground endpoint marginals. The second norm uses the two independent ground count marginals. For the cross term condition on the two middle letters. Convolution over the $p/2$ steps from the middle letter to $r$, then $m-p$ to $l'$, then $p/2$ to the other middle letter gives the $m$-step count kernel. Thus the conditional mean of $B$, and likewise of $B^\top$, equals $H$.

Pointwise $\sqrt{BB^\top}$ lies between $B$ and $B^\top$, so its squared distance from $H$ is at most the sum of the two squared distances. It follows from (9) that the square root of the actual joint strip density is within $\sqrt{2\Delta}$ in $L^2$ of $H/\sqrt{Z_u}$. The latter is the square root of a probability density carried by the two central letters, lifted by the stationary conditional laws of the strips given those letters. This identity involves all positive eigenvalues, including very small thermal weights.

Map each strip to $(A,\Theta)$. Such separate marginalization is a contraction of square-root distance by the conditional Cauchy–Schwarz inequality. The comparison kernel $H/\sqrt{Z_u}$ is unchanged. Its singular values in the reduced product reference are exactly $\lambda_i^m/\sqrt{Z_u}$, padding by zeros if necessary, since pullback by a coordinate projection is an isometry on $L^2$ of the marginal and the positive spectra of $VV^*$ and $V^*V$ agree.

Under the periodic law, let $\Lambda$ be the joint law of $A,\Theta,A',\Theta'$. By (2) at the first strip with outside observation $(A',\Theta')$ and then at the opposite strip with outside observation $\Theta$,
```math
  \operatorname{TV}\big(\Lambda,\,
        P(d\theta,d\theta')\,\mathcal L(dA\mid\theta)
                             \mathcal L(dA'\mid\theta')\big)
                     \le 2\varepsilon .                       \tag{10}
```
All conditionals on this line are periodic ones. The square-root distance between the displayed laws is at most $2\sqrt\varepsilon$, since $(\sqrt x-\sqrt y)^2\le|x-y|$. Lift $F$ by these conditionals, using the square roots of the one-sided Radon–Nikodym factors relative to the stationary marginals of $(A,\Theta)$. This is an isometry in each coordinate since the conditional laws integrate to one. Equivalently, the square root of the second law in (10) has the same nonzero singular values as $F$. All needed absolute continuities follow from the finite positive kernels and the strictly positive two-strip density. No atomicity of the record is needed.

Distance to operators of rank at most $g$ is 1-Lipschitz in Hilbert–Schmidt norm. By the singular value decomposition its square is the sum of squares after position $g$, proving (3). In fact the same argument controls the whole ordered list of singular values in $\ell^2$ by the same error, by the Hilbert–Schmidt singular-value inequality. The latter follows by expanding the squared difference of the two operators in singular bases and bounding the mixed trace by the scalar product of their sorted singular values. Cauchy–Schwarz gives a doubly substochastic matrix of absolute mixed overlaps, to which the decreasing rearrangement inequality applies.

For (3a), $J$ is a positive contraction by Jensen. Its pairing with $FF^*$ is at most the sum of the largest $g$ eigenvalues. Since $\|F\|_2=1$,
```math
  R_g^2\le1-\operatorname{Tr}(JFF^*)=
   \mathbb E_\gamma\left(1-\int F(\Theta_1,z)F(\Theta_2,z)\,d\mu(z)\right).
```
The quantity in parentheses is at most the total variation of the two corresponding conditional laws. These calculations need no symmetry of the retained records under time reversal. In particular the grid trees can be oriented.

### Finite count and finite record versions

If the cut letters are truncated at total degree $M$ per link, and the spatial factors by their positive Taylor sums as in the wall paper, the actual enlarged measure can be taken to have the same reference, with count events outside the retained set removed and spatial factors downweighted. The total variation from the full enlarged law is at most
$\delta_M=6N^3u\,2^{-(M+1)}$
when $M+1\ge 2e\beta(4D+1)$. Indeed each cut conditional count has Poisson total mean at most $\beta(4D+1)$, the spatial ratio has the same lower bound, and normalizing a downweighted law loses no more variation than the removed mass. Consequently a square-root record matrix computed in that law changes the right side error in (3) by at most $\sqrt{2\delta_M}$. Changing product reference measures causes no problem because both kernels may be represented in any common dominating product measure using square-root factors.

At each fixed regulator one may refine finite Borel partitions of the record coordinates, including flags, to obtain the same approximation with an arbitrarily small extra error. Indeed the conditional averages of the joint density relative to the product of its own marginals converge in $L^1$, so their square roots converge in $L^2$. The resulting square-root matrix is understood with the square roots of the discrete joint probabilities as entries. This is an existence and approximation assertion, without a bound on computational complexity. The preceding explicit comparison uses the exact continuous records before discretization.

## 5. A strict nonabelian contraction on count coordinates

The previous estimate works for abelian groups too. We next isolate exactly where a semisimple Lie algebra changes the transmission of a local count. This calculation is conditional on **actual link values outside the varied set**, before any regularity truncation. It controls optimal square-integrable tests, including those concentrating on rare count values.

Fix one spatial link on the slice beside a count cut. Conditional on all the other Wilson links and on the common frame at that cut, call this link $x$ in the chosen frame, and call the link on the other side, transported to that frame, $y$. Every incident plaquette contributes one distance from a fixed staple $h_j$, $j=1,\ldots,6$, and $y$ is one of these staples. Orient plaquettes by reversal and cyclic permutation as needed. Write all group elements as real unit coordinate vectors as in Section 2 of the wall paper, with coordinate index $1\le \nu\le D$. The conditional law and channel are
```math
  \begin{split}
     \pi(dx)&\ \propto\ e^{-\beta U(x)}dx,\qquad
       U(x)=\tfrac12\sum_{j=1}^6|x-h_j|^2,\\
     Q_x&=\bigotimes_{\nu,\sigma}\operatorname{Pois}(\mu_{\nu\sigma}(x)),
     \qquad \mu_{\nu\sigma}(x)
         =\tfrac\beta2(2+\sigma x_\nu)(2+\sigma y_\nu),\quad
                          \sigma=\pm1 .                         \tag{11}
  \end{split}
```
An exterior is called aligned to accuracy $r$ if the staple diameter is at most $r$. Let $x_*$ minimize $U$. The centered maximal correlation is the operator norm of $f\mapsto\mathbb E[f(x)\mid\alpha]$ on the mean-zero subspace of $L^2(\pi)$, for the count vector $\alpha$. The class restriction requires $f(x)$ to be a function of the conjugacy class of $x_*^{-1}x$. This is invariant under simultaneous vertex frame changes of the link and its staples, including when the two vertices have different frames.

**Theorem 2.** Suppose $\dim G>0$. Uniformly over aligned exteriors with $r\to0$ as $\beta\to\infty$, the centered maximal correlation in (11) tends to $1/\sqrt7$. If the Lie algebra has zero center, its class restriction tends to $1/7$. For a group with a nonzero central Lie algebra direction the latter conclusion fails in general. For $U(1)$ it is exactly the unrestricted correlation at every coupling. For a collection of spatial links sharing no plaquette, the same upper bounds hold simultaneously, up to an $o(1)$ independent of the number of links, conditional on the exterior and common frames, retaining any failed links and their count entries. In the restricted conclusion take functions of the **separate** conjugacy classes.

The constants in the asymptotic statements are limiting correlations, so the corresponding conditional variance fractions are $1/7$ and $1/49$. There is no assumption on the probability of a test event inside this $L^2$ estimate.

### Proof and quantitative tail control

For small enough $r$ the minimizer is unique by the smooth nearest point projection in a tubular neighborhood of the matrix group. Indeed minimize the distance from the Euclidean average of the staples. Their sum minus $6x_*$ is a normal vector of norm $O(r)$. The normal displacement of a chord from its tangent plane is $O(|x-x_*|^2)$ uniformly by smoothness and compactness. Hence
```math
       U(x)-U(x_*)=(3+O(r))|x-x_*|^2                           \tag{12}
```
globally. On the other hand, the exact Poisson second moment relative to $Q_{x_*}$ is
```math
 \begin{aligned}
 \log\sum_k \frac{Q_x(k)^2}{Q_{x_*}(k)}
   &=\sum_i\frac{(\mu_i(x)-\mu_i(x_*))^2}{\mu_i(x_*)}\\
   &=\beta\sum_\nu (x_\nu-x_{*\nu})^2
          \frac{4-y_\nu x_{*\nu}}{4-x_{*\nu}^2}
       \ \le\ \tfrac53\beta |x-x_*|^2 .                         \tag{13}
 \end{aligned}
```
The index $i$ combines $\nu,\sigma$. The identity follows by summing the Poisson exponential series independently. It is important that the coefficient $5/3$ is strictly below three.

Let $\bar Q=\int Q_x\,d\pi(x)$. The neighborhood of $x_*$ parametrized by $x=x_*\exp(z/\sqrt\beta)$, $|z|\le1$, has a density in $z$ bounded below by a positive constant under $\pi$ by (12), Gaussian integration at the nondegenerate minimum, and compactness away from it. For every count $k$, average $\log(Q_x(k)/Q_{x_*}(k))$ in this Euclidean unit ball. The first directional term at zero integrates to zero. The second derivatives in $z$ are bounded by $C(1+|k|_1/\beta)$ since $2+\sigma x_\nu\ge1$. Jensen gives
```math
           \bar Q(k)\ge c Q_{x_*}(k)e^{-C|k|_1/\beta}.
```
Under the summand in (13) divided by its sum, the coordinates are independent Poisson with means $\mu_i(x)^2/\mu_i(x_*)\le C\beta$. Thus
```math
       \sum_k Q_x(k)^2/\bar Q(k)
                         \le C e^{5\beta |x-x_*|^2/3}.            \tag{14}
```
All constants are uniform in the exterior satisfying the stated alignment. In particular (12)–(14) control the Hilbert–Schmidt tail of the conditional expectation even off the coordinate chart, without removing exceptional signal functions.

In the scaled chart let $r_\beta(z)$ denote the density of the source and extend each count coordinate to the cell of width $1/\sqrt{\mu_i(x_*)}$ starting at
$w_i=(k_i-\mu_i(x_*))/\sqrt{\mu_i(x_*)}$,
using independent uniform randomization inside the cell. The original counts can be recovered, so the conditional expectation norm is unchanged. Let $q_{\beta,z}(w)$ and $\bar q_\beta(w)$ be the resulting conditional and marginal densities. Conjugating the two $L^2$ spaces to Lebesgue measure gives the kernel
```math
                    \frac{\sqrt{r_\beta(z)}\,q_{\beta,z}(w)}
                                  {\sqrt{\bar q_\beta(w)}} .     \tag{15}
```
The part outside the fixed chart has vanishing Hilbert–Schmidt norm by (14). The kernels in (15) converge in Hilbert–Schmidt norm along every subsequence on which $x_*$ converges. Here are the details.

* On compact $z$-sets (12) and the Haar Jacobian give uniform convergence to $Z\sim N(0,I/6)$ in an orthonormal Lie basis. With $\xi$ standard normal in the count coordinates, the limiting output is $J Z+\xi$, where
  $(J z)_{\nu\sigma}=\sigma (x_*^{\infty} z)_\nu/\sqrt2$
  and $x_*^{\infty}$ denotes the subsequential limit. This is an isometry on the Lie algebra since multiplication is orthogonal. Indeed the normalized change in the Poisson mean is this linear map plus $o(1)$ uniformly on compact sets, using $y-x_*\to0$. Stirling's formula for the Poisson probabilities gives uniform convergence of the cell densities on compact $z,w$-sets. The cell densities are uniformly bounded globally since the means are between $\beta/2$ and $9\beta/2$, and a Poisson atom of mean $t\ge1$ is at most $C/\sqrt t$. Hence the marginals converge uniformly on compact $w$-sets, with strictly positive limits.
* By (12) and (14) the squared norm at $|z|>R$ is bounded by $C e^{-cR^2}$ in the chart for each large $R$. For $|z|\le R$, the probability weights $Q_x(k)^2/Q_{x_*}(k)$ after multiplying by $e^{C|k|_1/\beta}$ and normalizing are again product Poisson. Their means are within $C_R\sqrt\beta$ of the reference means and their variances are $O(\beta)$. Chebyshev's inequality therefore controls the tail in $|w|$ uniformly on the compact $z$-set. This proves tightness of the squared kernels and hence the asserted convergence.

The source and output unit constant functions after conjugation also converge in $L^2$, since their squares are densities converging in $L^1$. Removing the constant direction now gives convergence in operator norm. In the limit the coordinates $J^*$ of the observation are $Z$ plus independent standard noise. The Hermite basis in standardized input and output coordinates diagonalizes conditional expectation with singular values $(1/\sqrt7)^l$ on total degree $l$. For example the one-coordinate statement follows by taking the conditional expectation of $\exp(tX-t^2/2)$ for a standard normal $X$ jointly normal with another of correlation $1/\sqrt7$, and comparing coefficients. Tensor products give the full statement.

For the class restriction, there is no linear contribution in the limit. A class test in the chart is invariant under the adjoint action. The average of a Lie vector over the adjoint action is its projection onto the Lie algebra center, which is zero under the hypothesis. To make this uniform in tests, let $f_\beta\sqrt{r_\beta}$ have norm at most one. On a fixed ball the square roots of $r_\beta$ and of the limiting Gaussian density differ by a uniformly vanishing relative error. Thus the inner product with each normalized Gaussian linear basis function tends uniformly to zero there by averaging the radial Gaussian weight over the group. Off the ball the Gaussian basis vectors have small norm. This bounds the limiting restricted norm by $1/7$, and the centered radial test $\beta d_G(x,x_*)^2$ attains that limit by (12) and convergence. If a central Lie algebra direction exists, its linear functional in the local logarithm, with a radial cutoff inside the chart, gives the unrestricted limit. Compactness proves the claimed uniformity over all aligned exterior choices.

For a plaquette-disjoint batch, condition on the complementary physical links and the auxiliary common frame of the cut. The pairs $(x_e,\alpha_e)$ in the batch then have independent laws (11), even if their edges share vertices. The conditional expectation is the tensor product of the individual maps. Decompose each source into constants and their orthogonal complement, and keep only the class subspaces in the second assertion. Different nonempty subsets of centered factors have orthogonal images, with norm on each bounded by the product of the individual correlations. This proves the upper bounds uniformly in the batch size.

For an additional check on failure probabilities, diameter of the staples greater than $r$ forces one of the actual incident plaquette chords to exceed $r/2$, by the triangle inequality for the common $x$. In a plaquette-disjoint batch (6) and a union bound therefore give at most $(C e^{-c\beta r^2})^k$ for simultaneous failure on $k$ designated links. The event of alignment is measurable from the complementary physical links. Taking $r=\beta^{-1/4}$ is one choice. At a large spatial volume the failed links cannot all be thrown away without a further estimate.

### What this contraction actually controls

For the class channel on every aligned exterior, conditional data sent through an aligned count update lose at least $1-1/49-o(1)$ of the squared norm of a centered input. This includes the second-order class response missed by a linear analysis. It cannot simply be iterated along the Wilson lattice. A general gauge-invariant function of a plaquette need not be a class function of the innovation $x_*^{-1}x$ with all other links frozen. For example, for $G=\mathrm{SU}(2)$, let the six staples be the identity except for a pair $\exp(\pm tA)$, with $A$ a unit imaginary quaternion. The maximizing staple frame is then one. The plaquette trace relative to the first rotated staple has a linear component in direction $A$. Its odd part under $x\mapsto x^{-1}$ is a multiple of that quaternion coordinate. These exteriors are realizable by assigning the six distinct opposite links in the incident faces. The trace is a class function of the plaquette, while the odd part for this fixed exterior carries first-order information about the link. More importantly, the conditional means in the exterior themselves propagate. This is the distinction between a local loss and the missing estimate in (3a).


## 6. Removing the exceptional-cell records

Theorem 1 deliberately exposed the failed cells. We now remove **all** those records, including the flags, using a two-replica comparison. The grid products are left unaltered. Very atypical boundary data need not pass a uniform conditional mixing test.

**Theorem 3.** Let $\Theta_0$ consist of just the coarse-edge products of Theorem 1 inside the strip, with no flags and no other observations. Suppose $\beta\ge C s^{14}\log(2s)$ with the constant sufficiently large. Then (2), (3), (3a) hold with $\Theta_0,\Theta'_0$ in place of $\Theta,\Theta'$ and with
```math
     \varepsilon_0=\min\{1,\ C(1+\beta N u)^{20}
                              \exp(-c w/s^{5/2})\}               \tag{16}
```
in place of $\varepsilon$. In (2) the external observation can be the entire set of links sufficiently outside the strip. In particular the claimed high accuracy for $u\asymp N$, $\beta\asymp\log N$ and $s\asymp\beta^\kappa,\ 0<\kappa<1/14$ still holds by increasing the constant in the width. The power 20 is inessential.

Here is a proof that does not need the conditional probability of a defect to be uniformly small at a specified coarse field.

### Deletion inequality for binary variables

For finitely many binary variables let their law have strictly positive weights $\exp H(\sigma)$. Suppose
```math
        |\Delta_i\Delta_j H|\le b_{ij}
```
for all settings of all other variables, where $\Delta_i$ denotes the difference of values at $+1$ and $-1$ in position $i$. Let $f$ be a real function with coordinate oscillations at most $a_i$. For each $i$ order all other sites by increasing distances $d_{ij}$ from $i$, breaking ties arbitrarily. Define
```math
              W_{ik}=\tfrac14\sum_{j\ne i:\ d_{ij}\ge d_{ik}} b_{ij}.
```
Then
```math
   |\mathbb E[f\mid \sigma_i=+1]-\mathbb E[f\mid \sigma_i=-1]|
       \le\sum_{i=i_0,i_1,\ldots,i_t\ \mathrm{distinct}}
                  W_{i_0 i_1}\cdots W_{i_{t-1}i_t}\, a_{i_t}.    \tag{17}
```
The length-zero term is $a_i$. This is valid for arbitrary many-body interactions. Large entries are allowed.

For a proof first charge the direct change of $f$ by $a_i$, and fix its $i$-th coordinate thereafter. Interpolate linearly between the two restricted log weights on the remaining sites. Their mixed bounds remain valid. The derivative of the expectation is the covariance against $\Delta_iH$. Expand that difference from a fixed reference assignment, successively inserting actual values in the chosen order. The term inserting site $j$ has absolute value at most $b_{ij}$ and depends only on the prefix through $j$. For binary variables one can sharpen its oscillation to $b_{ij}$ by using the **average over a fair reference value at $j$** and independent fair values on all later sites. More precisely telescope the functions obtained by averaging $\Delta_i H$ over the as yet unrevealed coordinates under the independent fair law. Each increment is then in $[-b_{ij}/2,b_{ij}/2]$.

The covariance with that increment is bounded by $b_{ij}/4$ times the oscillation of the conditional expectation of $f$ on the prefix. This is the elementary variance bound for a variable in an interval applied twice. Change prefix coordinates one at a time. For a changed coordinate $k$, pin all other prefix values and apply the induction statement on the smaller system, from which $i$ has been deleted. The remaining mixed and oscillation bounds are inherited. Use the full $W$ as an upper bound when summing over smaller systems. Summation over $j$ in whose prefix $k$ occurs gives the displayed $W_{ik}$, proving (17) by induction. The deleted coordinates cannot be revisited. This last feature is essential when many sites in a connected rare region may have large influences.

### Conditional replicas and the effective binary law

Draw a value of $\Theta_0$ from the Wilson law. Conditional on just this value draw two independent copies of the entire system. Each copy separately has the true unconditioned law when $\Theta_0$ is averaged. Use the same interior test domain of cells in the middle half of the strip as in Section 3, before deleting any cells. Call it $I$, and test flags also within one coarse step outside $I$. All those flags only use the fixed coarse products and the off-tree residual variables of the corresponding cell itself.

In $I$ put a cell in $\mathcal B$ if it is within one coarse step, including zero, of a flag in **either** replica. Condition on the following unordered data.

* For each $i\in\mathcal B$, retain the unordered pair of its complete vectors of variables $Z_e$, one vector from each replica.
* Retain the unordered pair of the two **entire exteriors** of $I$ as a single object, with label $*$. This includes the outside test $Y$, or the data and independent auxiliary randomness from which it is drawn. Removed vertex frames are independent of the gauge-fixed density. For the raw observation they can be integrated independently at the center.
* Retain $\mathcal B$ itself, or equivalently the union of the flags needed to define it.

Each choice of orientation of these pairs is represented by a binary variable per unordered pair. Equal values can be given a redundant fair binary choice. The union of the flags is unchanged by any of the swaps since individual flag membership depends only on that cell and fixed coarse products. For the remaining cells both replicas are good. Their domain is the same product of cubes for every orientation. In particular this conditioning has imposed no constraint coupling the two free interiors. The free interiors given the swaps are independent, with potentials satisfying (7). Product Haar on the original residual coordinates gives equal reference weight to the two orientations at each pair. Equivalently, this disintegration follows by first averaging the reference product integral over swaps, then multiplying by the original two densities. Thus the log weight $H(\sigma)$ of the orientations is the logarithm of the integral over the two free interiors of the product Wilson weights, including all terms depending only on frozen variables. It is finite. It is unchanged by simultaneous reversal of all labels. In particular each sign of $\sigma_*$ has probability $1/2$.

The covariance comparison (8) is uniform for every choice of the binary variables, since no face with a varying interior coordinate touches an uncontrolled tail cell. We give the details of the interaction bounds. Use $L_s=s^{5/2}$. Use fine-step maximum distance of the lower cell corners for $d_{ij}$ and distance to the exterior of $I$ for $d_{*j}$. Let $d_{iA}$ be distance to the central cut in the same units. Offsets of $Cs$ in these distances only change constants in exponential bounds. Take $n_i=C s^4$ for interior cells and $n_*=C N^3$. These count bounds on the affected plaquettes, omitting terms independent of the other labels and interiors when the whole exterior is swapped. All terms strictly inside the exterior cancel between the two copies upon this swap.

For a bounded test of $A$ of absolute value at most one, let $f(\sigma)$ be its mean on the first copy after integrating the free interiors, the central frames and count draws. For labels $i$, interpolation as in Section 3 gives
```math
   a_i\le C \sqrt{\beta n_i}\,s^{5/2}e^{-c d_{iA}/L_s}.         \tag{18}
```
For labels on the support of the observation use the bound two. Indeed a change of a label changes the gradient of the potential only at fine distance $O(1)$ from the affected links, by at most $C\beta$ per coordinate. For distinct labels,
```math
           b_{ij}\le C\beta s^5\sqrt{n_i n_j}
                                      e^{-c d_{ij}/L_s}.        \tag{19}
```
To see this, interpolate the two potentials in the binary coordinates with the four bilinear weights on $[0,1]^2$. The convex combination retains (7) and bounded row sums. The mixed derivative of the logarithm of the integral is a signed direct mixed term plus a covariance of the two first derivatives. The direct term vanishes unless the two sets meet a common plaquette, in which case its absolute value is at most $C\beta\min(n_i,n_j)$. The two gradient norms of the first derivatives are at most $C\beta\sqrt{n_i},C\beta\sqrt{n_j}$. Use (8) and its unweighted Poincaré estimate $\operatorname{Var}f\le m_0^{-1}\mathbb E|\nabla f|^2$, which also follows by testing the Neumann solution against $f$. Integrate the result over the unit square to get (19).

### Summing paths without conditioning away the bad events

For any $k$ specified distinct interior cells,
```math
                \Pr\{i_1,\ldots,i_k\in\mathcal B\}
                   \le p_0^k,\qquad
       p_0=C(C s^4 e^{-c\beta/s^{14}})^{1/C}.                    \tag{20}
```
In fact choose for each cell a witness in one of the two replicas among at most $2\cdot 3^4$ possibilities. The selected witnesses include at least $k/(2\cdot3^4)$ distinct cells in a single replica. Apply (1) to that replica and sum over choices. This is an estimate averaged over the observed coarse grid. It uses neither independence between the two replicas after averaging the grid, nor a uniform upper bound for conditional defect probabilities.

Apply (17) from $*$. For interior labels the source $*$ has already been deleted by the time they enter the recursion, so use weights $W_{ij}$ calculated only over interior cells. For those cells one may enlarge the sum to all cells of $I$, regardless of which are exceptional. By (19) and $\sum_j e^{-c d_{ij}/L_s}\le C L_s^4$, using all fine lattice points in this upper bound,
```math
       W_{ij}\le C\beta s^{19}e^{-c' d_{ij}/L_s},
       \qquad\sup_i\sum_{j\in I} W_{ij} e^{c'd_{ij}/(2L_s)}
                                                      \le C\beta s^{29}.
```
For the initial weights, the same calculation with the crude count $N^3u$ for both sums gives
```math
      \sum_{j\in I} W_{*j} e^{c' d_{*j}/(2L_s)}
                        \le C\beta s^7 N^{3/2}(N^3u)^2 .
```
Each path in (17) from $*$ through $k$ interior labels requires $k$ **distinct** exceptional cells. The sum of its distances, including the final displacement to the central cut in (18), is at least $c_0w$, since the test domain occupies the middle half of the strip. Charge a fixed fraction of every exponential to this common distance. Average using (20) and sum the remaining weights successively. For the indicated lower bound on $\beta$, $C\beta s^{29}p_0\le1/2$ by enlarging constants. The resulting geometric series, including the direct term at $*$, is bounded by (16) up to changing its constants. The estimate is uniform over all tests of $A$ of absolute value at most one, even if the choice of test depends on the retained unordered data.

Finally the expected total variation in (2) equals the averaged variation between the joint law of $A,Y$ and the product of their marginals given $\Theta_0$. The latter product is realized by $A^1,Y^2$ in the two copies. Conditional on the unordered data, $Y^1,Y^2$ are fixed up to the fair sign at $*$. Thus in comparing $A^1,Y^1$ with $A^1,Y^2$ it suffices to bound the difference in the law of $A^1$ when the sign at $*$ is changed. This is exactly the bound just proved, including tests chosen after the unordered data are given. Average over those data. The two inequalities (3) and (3a) now follow by Section 4 without other changes. This completes the proof.

The same comparison applies if the coarse products in the central region are themselves free and placed in the source set, with the remaining intervening products retained, provided one groups each unfixed end as a single exterior object and leaves the middle band of conditioned products. In particular the proof controls transmission **past** a band of recorded grid products. It does not estimate dependence **within** their unconditional distribution.


## 7. Why the straight grid cannot be propagated indefinitely

There is a second estimate on the very same grid. It becomes powerful in the opposite direction. Write $b=1+\beta$ and $l=\dim G$.

**Theorem 4.** For $s\ge8$ and any set of $M$ straight coarse edges on the grid of Section 2, the joint density of their products relative to independent Haar variables is between
```math
           (1-\eta)_+^M\quad\text{and}\quad(1+\eta)^M,
     \qquad \eta=C b^{l/2}\exp(-cs/b).                          \tag{21}
```
This holds even after conditioning on every link off the wires. It holds as well with arbitrary twists multiplying the plaquette holonomies by fixed group elements provided the individual negative log densities have the same $O(b)$ Hessian bound and the selected links below remain in distinct plaquettes. The bound requires a connected group.

Take the middle half of each wire, omitting a bounded number of edges at its ends. Each selected link occurs in no elementary plaquette with any other selected link. Indeed the parallel active wires are separated by at least $s$ transversely, and distinct directions can meet only near the grid vertices. Within one straight line no two collinear links share a square. For large $s$ this gives at least $cs$ selected links per wire.  Conditional on all other links these selected links are independent. Each has a smooth Haar density $f$ with $\|\nabla^2\log f\|\le C b$.

For such a density, $\|f\|_\infty\le C b^{l/2}$ by integrating a ball of radius $c/\sqrt b$ at the maximum. Moreover
```math
     \int\sqrt{f(x)f(xh)}\,dx\ge e^{-C b d_G(h,1)^2}
```
by Taylor on the geodesic from $x$ to $xh$ about its midpoint, and Haar invariance under the common half shift. Thus for $d_G(h,1)\le c/\sqrt b$, the two densities have overlap $\int\min(f(x),f(xh))dx\ge c'>0$ by Cauchy–Schwarz.

Let $R_x$ be the right regular unitary representation, $M_f=\int f(x)R_x\,dx$, and $v$ a unit vector orthogonal to constants. Put $z=M_f v$. Then
```math
        1-\|z\|^2=\int f(x)\|R_xv-z\|^2\,dx
                       \ge c\|v-R_h v\|^2
```
for each such small $h$, by comparing this integral to its translate and using the overlap. Some $g\in G$ has $\|v-R_g v\|\ge1$ by Haar averaging. Split a shortest geodesic from the identity to $g$ into $C\sqrt b$ equal steps. At least one allowed $h$ therefore has $\|v-R_hv\|\ge c/\sqrt b$. This proves $\|M_f\|_{L^2_0\to L^2_0}\le1-c/b$. The estimate is independent of the location of the one-link density and covers all nontrivial representation frequencies at once.

The density for a product along one wire is a convolution of the selected densities with fixed translations between them. Use the first and last selected densities in $L^2$, costing at most $C b^{l/4}$ each, and contract the centered intermediate terms on $L^2_0$. This bounds the density minus one uniformly by $\eta$. Multiply under the conditioning and then average. This proves (21) for $s\ge8$, the only range used here.

At $\beta\asymp\log N$, $u\asymp N$, every grid with $s\ge C_1 b\log N$ is thus essentially invisible to a test using the complete joint law of its coarse products. More precisely (21) makes that law arbitrarily close to product Haar by any prescribed inverse power of $N$ for $C_1$ sufficiently large, since there are at most $4N^3u$ edges. Let $R_1$ refer to the two strip records made solely from such products. Then $R_1\to0$, by using the constant rank-one approximation in a product Haar reference.

**Consequence for a nontrivial matching construction.** Suppose the hypotheses for [the one-shape implication and removal of the low splittings](../paper/walls.tex) hold for a nontrivial theory with a nonconstant heat orbit. Suppose also the pressure input used after (3) holds at the fixed auxiliary shape. A replacement of Theorem 3 by the same conclusion with errors tending to zero on $s\ge C_1 b\log N$ and $w=o(u)$ would force $S_1\to0$ on that shape. For every positive target $A_*$, the fixed $g=1$ tolerance of the one-shape implication would then eventually be met when $u/N\le\rho_*<1$. Applying the resulting spectral exclusion for arbitrarily large $A_*$ would rule out every finite positive energy. That contradicts the nonconstant heat orbit. This inference is conditional on the indicated matching and pressure inputs. It requires neither a finite uniform energy ceiling nor any assumption on the global winding sectors. It prevents an iteration whose only surviving records are increasingly long, unaveraged straight wire products. More general block variables that incorporate the displaced paths and discarded fluctuations are not subject to (21) on the basis of this argument.

## 8. An actual abelian Wilson adversary

Here no reconstruction or auxiliary pressure input is needed. In this section take $G=U(1)$ in its defining representation and a finite spatial torus of side $N\ge4$. Each spatial flat shift multiplies one coordinate direction by a $U(1)$ factor on a cut, commuting with the Wilson transfer. Its characters are indexed by $\mathbf j\in\mathbb Z^3$. The following estimate concerns the gauge-invariant vacuum transfer at fixed $N,\beta$, with infinite time, and then its finite thermal trace.

**Theorem 5.** For $\beta\ge C_0\log N$, the largest normalized transfer eigenvalue in each electric character $\mathbf j\ne0$ satisfies
```math
              \lambda_{\mathbf j}^{\max}
                       \ge 1-\frac{C|\mathbf j|^2}{\beta N}.      \tag{22}
```
It follows that for $u\asymp N$ and any fixed $g$,
```math
               Z_u\ge c\beta^{3/2},\qquad
               S_g\ge 1-Cg\beta^{-3/2}.                         \tag{23}
```
The constants can depend on upper and lower aspect bounds. In particular at $aN\to L>0$ the first positive physical energy is at most $C/(\beta L)$ for these regulators. The test uses global flux modes. It is not a statement about the existence of a local continuum photon in the resulting infinite-space representation.

### A bound for the sum of principal temporal plaquette angles

In one step of the ground chain let $X,Y$ be spatial configurations, with the temporal gauge array absorbed into $Y$. For a spatial edge $e$ write $\theta_e=\arg(Y_e X_e^{-1})\in(-\pi,\pi]$. For the $V=N^3$ edges in one direction we will prove
```math
                       \mathbb E\left(\sum_e\theta_e\right)^2
                                       \le C V/\beta .          \tag{24}
```
The joint density is proportional to $f(X) f(Y)\prod_e p(\theta_e)$ with the product over **all** spatial edges, $f$ the positive ground eigenfunction times the spatial half weight, and $p(t)=\exp[\beta(\cos t-1)]$. This follows from gauge invariance of the ground vector. Each one-plaquette expectation $\mathbb E\theta_e^2\le C/\beta$ follows from (6) on the periodic torus and then its infinite-time limit. To avoid an unjustified independence assumption about the sum we give the Fourier estimate.

Take Haar Fourier coefficients $p_n$ and $i b_n$ of $p(t)$ and $t p(t)$, respectively, with phase $e^{-int}$. The $p_n$ are strictly positive by the exponential series in $e^{it}$ and $e^{-it}$. The $b_n$ are real and odd. There are constants $c_1,c_2,C>0$ such that for large $\beta$,
```math
 \begin{aligned}
       |b_n|/p_n&\le C\left(\beta^{-1/2}+|n|/\beta\right)
                                         &&(|n|\le c_1\beta),\\
       |b_n|&\le C e^{-c_2\beta}         &&(|n|>c_1\beta).       \tag{25}
 \end{aligned}
```
For $0\le n\le c_1\beta$, shift the integration segment down by $i v$, where $v=\operatorname{arsinh}(n/\beta)$. In the shifted $p_n$ integral the vertical sides cancel by periodicity. Remove the factor
$A=\exp(\beta(\cosh v-1)-nv)$.
The remaining modulus is $e^{\beta\cosh v(\cos t-1)}$, with phase $n(\sin t-t)$. On $|t|\le C_2/\sqrt\beta$ this phase is uniformly $o(1)$ for fixed $C_2$. Choosing $C_2$ large, the tails outside that interval cost less than half of the positive central contribution by the Gaussian bound $1-\cos t\ge c t^2$ on $[-\pi,\pi]$. Thus $p_n\ge c A/\sqrt\beta$. For $t p(t)$ the horizontal integral costs at most $C A(\beta^{-1}+v/\sqrt\beta)$. On the vertical sides the modulus of the exponential at $\pm\pi-i y$ is $e^{-\beta(\cosh y+1)-ny}$, so the lack of periodicity of the factor $t$ costs $O(e^{-2\beta})$. This is absorbed for $c_1$ small. For $n>c_1\beta$ use the fixed shift $\operatorname{arsinh} c_1$. Its horizontal factor then decays exponentially because $\sqrt{1+c_1^2}-1-c_1\operatorname{arsinh} c_1<0$. This proves (25), including negative indices by symmetry.

Let $D=3V$ and $\mathcal Z=\sum_{\mathbf n\in\mathbb Z^D}|\widehat f(\mathbf n)|^2\prod_e p_{n_e}$. The sum divided by $\mathcal Z$ defines a probability $\omega$ on the Fourier indices. For each link
```math
            \mathbb E_\omega n_e^2
              =\mathbb E[\beta\cos\theta_e-\beta^2\sin^2\theta_e]\le\beta,
```
by replacing $p$ by $-p''$ in the corresponding integral. The off-diagonal terms in (24) are
$-\mathbb E_\omega[b_{n_e}b_{n_l}/(p_{n_e}p_{n_l})]$ for $e\ne l$. First keep both $b$'s only in the low range of (25), with $a_n=b_n\mathbf1_{|n|\le c_1\beta}/p_n$. The sum of these ordered off-diagonal terms is
$\mathbb E_\omega[\sum_e a_{n_e}^2-(\sum_e a_{n_e})^2]\le C V/\beta$
by (25) and the preceding second moment.

For the omitted terms in a fixed pair, the absolute values of the two numerator coefficients have product at most $C e^{-c_2\beta}$. Replacing both numerator coefficients by one on every Fourier mode leaves exactly the Haar density of the pair $(\theta_e,\theta_l)$ at $(0,0)$ under the original one-step law. This follows by Fourier expansion or by inserting point masses in place of the two factors $p$, since $p(0)=1$. The sums converge absolutely by square integrability of $f$.

This last density is at most $C\beta$, uniformly in the volume. Indeed $f(X)$ is proportional to
```math
            e^{-\beta S(X)}
                    \int f(Y)\prod_j p(\arg(Y_j X_j^{-1}))\,dY ,
```
where $S$ is the spatial action, by the eigenfunction equation. The Hessian of $\log f$ in any two coordinates is bounded **below** by $-C\beta I$ by bounded incidence of spatial plaquettes and the positive covariance term in differentiating the log integral. The one-step conditional log density on the two $Y$-links with all other variables fixed has the same lower bound, including their two kinetic factors. At its maximum integrate a ball of radius $c/\sqrt\beta$, proving the asserted pointwise density bound. Consequently the discarded sum in (24) costs at most $C V^2\beta e^{-c_2\beta}$, absorbed by $C V/\beta$ for $C_0$ large. This proves (24). The use of the actual weighted kernel near zero avoids any assumption of a uniform bound on the high-frequency ratios $b_n/p_n$.

### The harmonic winding test

A spatial slice is good if the absolute values of every principal spatial plaquette angle are below a fixed $t_0<\pi/3$. On such a slice the real plaquette angles obey the additive cube identity, because the oriented sum is a multiple of $2\pi$ and its absolute value is strictly less than $2\pi$. Fix a spatial direction $i$. For each transverse lattice point $x$, let $P_i(x)$ be the product around the $i$-circle. On the universal cover of the transverse two-torus choose a real lift $p_i(x)$ whose increments in direction $j\ne i$ equal the sum over the circle of the oriented $ji$-plaquette angles. Such a lift exists because those increments are real closed by the cube identity and periodicity along $i$. It represents $P_i$ by telescoping, and is unique up to a common multiple of $2\pi$. Define on the fixed transverse fundamental square
```math
             F_i(X)=\exp\left(\frac{i}{N^2}\sum_x p_i(x)\right),
```
where the $i$ in the exponent denotes the imaginary unit. This uses the fundamental square in the same way at both times, so no assumption about vanishing magnetic flux is needed. The value is gauge invariant and well defined. Multiplying all $i$-links at a single coordinate cut by $e^{i\alpha}$ multiplies $F_i$ by $e^{i\alpha}$ while leaving the other two functions unchanged.

For consecutive layers let the good event include their two spatial sets of faces and all temporal faces of the step. The temporal cube identity and the same telescoping then give
```math
         F_i(Y)/F_i(X)=\exp\left(\frac{i}{N^2}
                                        \sum_{e\parallel i}\theta_e\right)
```
up to a common sign convention of the angles. In detail the difference of the two real lifts has the same transverse increments as the circle sum of temporal angles. It differs from that sum by a single constant integer multiple of $2\pi$. This also shows why independently taking a principal argument on each entire winding circle would lose the desired estimate. By (6) the complementary event has probability at most $C V e^{-c\beta}$.

Let $f_{\mathbf j}=\mathbf1_{\mathrm{good\ slice}}\prod_i F_i^{j_i}$. The operator $K$ commutes with every simultaneous spatial cut multiplication at the two ends of one step. Its simple positive vacuum $\psi$ is invariant under this compact group. The vectors $\psi f_{\mathbf j}$ therefore lie in distinct orthogonal characters. Their squared norms are at least $1-C V e^{-c\beta}$. Moreover
```math
 \begin{aligned}
 \langle\psi f_{\mathbf j},(I-K)\psi f_{\mathbf j}\rangle
   &=\tfrac12\mathbb E |f_{\mathbf j}(Y)-f_{\mathbf j}(X)|^2\\
   &\le C|\mathbf j|^2 V/(\beta N^4)+ C V e^{-c\beta}.
 \end{aligned}
```
Use (24), Cauchy–Schwarz in the three directions, and the bound two on the complementary event. The error is absorbed for nonzero $\mathbf j$ by choosing $C_0$ large. This proves (22) by the variational principle. For the order $\beta^{3/2}$ characters with $|\mathbf j|\le c\sqrt\beta$ the lower bound raised to $u\asymp N$ is at least a fixed positive constant. Thus (23) follows by summing, since each thermal numerator is at most one. The physical energy statement follows for a unit character by $-\log(1-z)\le2z$ at small positive $z$.

### An explicit failure of the proposed iteration in this comparison

Take $\beta=C_0\log N$, $u\asymp N$, with a grid length $s\ge C_1 b\log N$ and $s=o(N)$, and any two disjoint, well separated record strips. By (21) the two grid-only record laws jointly approach independent Haar. Were both shielding estimates (2) to hold for the **raw spatial walls** with $\varepsilon_0=o(1)$, (10) would imply that the raw opposite-wall law approaches the product of its marginals. But its density relative to product Haar is $K^m(x,y)^2/Z_u$. The best squared rank-one error for its square root is $1-1/Z_u$, tending to one by (23). Distance to the square root of the product of marginals is bounded above by the square root of twice the total variation, a contradiction. This disproves the extension for this genuine abelian Wilson comparison without any pressure assumptions. Small per-link variation, or Haar behavior of the observed wires, need not imply that the unrecorded data have lost their signal.

The obstruction uses a continuous character, absent for a connected compact simple group. A compact simple group can instead have a finite center. The [magnetic obstruction](../paper/flux.tex) illustrates the separate concern about a test imposed in every boundary background. Our two-copy estimate averages over the original untwisted law and retains coarse holonomies. We have not shown that a continuous-character mechanism and finitely many winding labels exhaust low-energy behavior.


## 9. Removing every electric character still leaves local massless data in the abelian test

The preceding adversary uses conserved winding information. Here is a separate local check. Let $\Pi_0$ average all three flat spatial cut multiplications in the $U(1)$ theory, and take the transfer $K_0=K\Pi_0$ on the invariant sector. The vacuum is still present since it is fixed by all these symmetries. Write $S_g^{(0)}$ for its ordered thermal tail at $u$. Assume $u/N\to r\in(0,\infty)$ with $u$ even, and $\beta\ge C_0\log N$, with $C_0$ sufficiently large.

**Theorem 6.** For each fixed $g$,
```math
                     \liminf S_g^{(0)}>0 .                      \tag{26}
```
The witness uses only the magnetic curvature on two spatial slices. In both the original and the neutral periodic laws, the joint distributions of the linearly smeared curvature fields, with the normalization in (31) below, converge to the corresponding Maxwell laws in the spatially magnetic components. Taking the infinite-volume limit of the resulting periodic Gaussian field gives local magnetic vectors with energy spectrum down to zero.

### The neutral ensemble and its plaquette coordinates

The ratio $\operatorname{Tr}K_0^u/Z_u$ is the average of $Z(\alpha)/Z(0)$ over $\alpha\in[-\pi,\pi]^3$, where one time seam has the three spatial cut twists $e^{i\alpha_i}$. The same representation holds with any list of insertions invariant under the cuts, since the projections commute and combine. The seam adds total angle $\alpha_i$ to each $0i$-coordinate two-torus. A change of link variables distributes the addition uniformly as $\alpha_i/(uN)$ to every $0i$-plaquette, leaving every spatial plaquette unchanged. One way to do so is first to replace a spatial cut by equal phases on every parallel spatial edge, by a vertex gauge change of its seam transporter. Then distribute the resulting flat shifts over all time layers by successive shifts of the spatial configurations in time. Equivalently the two deterministic real two-cochains have the same plane sums and their difference is a curl, as verified below.

Jensen, symmetry under conjugation of the links, and $1-\cos h\le h^2/2$ give
```math
               Z(\alpha)/Z(0)\ \ge\
                         \exp[-\beta N|\alpha|^2/(2u)] .
```
Consequently $\operatorname{Tr}K_0^u/Z_u\ge c_r\beta^{-3/2}$. There is a matching upper bound as a consequence of the flux calculation below. For the moment we need only the lower bound. For a fixed twist the integral of the positive twisted weight with one plaquette coupling halved is at most the corresponding untwisted integral, by the absolutely convergent Fourier series with nonnegative coefficients before the twist and Haar integration imposing the same integer constraints. Use (6), or its proof with halving on a single cut, on the untwisted integral. In the neutral ensemble the probability any shifted principal angle exceeds $t_0<\pi/3$ in absolute value is thus at most $C_r N^3u\,\beta^{3/2}e^{-c\beta}$. This also holds without the power of $\beta$ for the ordinary periodic law.

Let $d$ denote the real lattice coboundary, with one positively oriented coordinate for each cell. Under product Haar on $U(1)$-links the exponentiated plaquette field has Haar law on the image of the group curl, since the map is a homomorphism. With the additional averaged twists it has Haar law on the larger image obtained by adjoining the three temporal harmonic circles. This follows directly from the homomorphism using the original integer seam representatives of the twists. Write $F$ for the vector of shifted principal plaquette angles. In the event $\|F\|_\infty<t_0$, the real cube identity $dF=0$ holds. In the ordinary ensemble
```math
          F\in H_{\mathbf k}+\operatorname{im}d,\qquad
   (H_{\mathbf k})_{ij}=\frac{2\pi k_{ij}}{N_iN_j},
                 \quad k_{ij}\in\mathbb Z,\quad N_0=u,\ N_i=N .
```
The constant two-form $H_{\mathbf k}$ is specified by the real sums over the coordinate planes. In the neutral ensemble only the spatial plane sums are constrained to be integral multiples of $2\pi$. The real subspace becomes
```math
        \mathcal V=\operatorname{im}d
                      \ \oplus\ \{\text{constant temporal two-forms}\},
                                                                    \tag{27}
```
and the temporal entries of the shift may be set to zero. For the ordinary ensemble use $\mathcal V=\operatorname{im}d$.

For detail, a real closed two-form with vanishing plane sums has zero Fourier coefficient at zero. At every nonzero frequency $k$, the coboundary is exterior multiplication by the vector $v_i=e^{2\pi i k_i/N_i}-1$. Contraction by $\bar v/|v|^2$ inverts that multiplication on closed forms, proving exactness. Conversely a constant form of integral plane sums is the difference between a real curl and a stack of integral $2\pi$ shifts supported on one transverse cut in each of the two plane directions. Those stacks are closed and have the indicated plane sums. They exponentiate to the identity. Hence every listed shift is present. In the neutral ensemble the averaged twists supply the remaining three circles. Haar measure in each small chart of the resulting subtorus is a constant multiple of Lebesgue measure on the associated affine plane. The constant is identical across shifts by translation invariance. This proves the coordinate assertion without omitting the flux sectors.

The relative integral of the sector with shift $H\perp\mathcal V$ is at most
```math
        \frac{I(H)}{I(0)}\le
                     e^{-\beta\cos(t_0)\|H\|^2/2}.              \tag{28}
```
Indeed put $L(z)=\sum_p(1-\cos z_p)$ inside the coordinate cube and $+\infty$ outside. The function $L-\cos(t_0)\|z\|^2/2$ is convex. Thus $e^{\beta\cos(t_0)\|H\|^2/2}I(H)$, with
$I(H)=\int_{\mathcal V}e^{-\beta L(H+v)}\,dv$,
is even and log concave in $H$ by the [Prékopa marginal theorem, Theorem 6](https://rutcor.rutgers.edu/Prekopa/pdf/SCIENT2.pdf#page=8). It attains its maximum at zero. At bounded aspect ratio $\|H_{\mathbf k}\|^2\ge c_r|\mathbf k|^2$, so all other allowed integer shifts have total relative weight $O_r(e^{-c_r\beta})$. The matching upper bound on the neutral-to-ordinary trace ratio follows by using (28) in the ordinary curl subspace with temporal shifts $2\pi k_{0i}+\alpha_i$ in the plane sums, integrating over $\alpha$, then adding the exceptional-event bound. For this comparison the uniform shifts are translates of the original curl torus with the same Haar normalization. Thus the ratio is of exact order $\beta^{-3/2}$.

### A uniform characteristic-function estimate

Use $X=\sqrt\beta F$. On the zero-flux good region its density in $\mathcal V$ is proportional to the restriction of
```math
                       \exp[-\textstyle\sum_p \Phi_\beta(X_p)],
```
where $\Phi_\beta(t)=\beta(1-\cos(t/\sqrt\beta))$ for $|t|\le t_0\sqrt\beta$, continued on both sides by the matching quadratic with second derivative $\cos t_0$. This is a $C^2$ function with $\cos t_0\le\Phi_\beta''\le1$. The extended law has Poincaré constant at most $1/\cos t_0$, by the Neumann calculation in Section 3 on growing coordinate boxes in an orthonormal basis of $\mathcal V$, followed by dominated convergence. The same bound holds with any added linear tilt. Thus for a coordinate $X_p$ the second derivative of its log moment generating function is at most $1/\cos t_0$. Symmetry gives zero first derivative at zero. This proves Gaussian tails and bounded fourth moments uniformly in the dimensions. In particular the full extended law gives the good box probability $1-O(N^3u e^{-c\beta})$. Combining with (28) and the preceding defect bounds, the true law of $X$ differs in total variation from this extended law by at most
$C_r(1+N^3u\beta^{3/2})e^{-c_r\beta}$.
Adjusting $C_0$ makes this quantity vanish. All convergence assertions below concern bounded tests of the random variables, unless separately stated.

Let $b$ be a deterministic real test and $b'=P_{\mathcal V}b$ its orthogonal projection. Under the extended law the odd variable
```math
                   R_b=\sum_p b'_p(X_p-\Phi_\beta'(X_p))
```
has norm in $L^2$ at most $C\|b'\|/\beta$. The Poincaré estimate applied to it gives this since $|1-\Phi_\beta''(x)|\le C x^2/\beta$ everywhere and the fourth moments are bounded. For $\chi(t)=\mathbb E e^{it(b,X)}$, integration by parts in direction $b'$ gives
```math
              |\chi'(t)+t\|b'\|^2\chi(t)|\le C\|b'\|/\beta .
```
Solving from zero to one, and then returning to the original law, yields
```math
  \left|\mathbb E e^{i(b,X)}-e^{-\|P_{\mathcal V} b\|^2/2}\right|
     \le C\|P_{\mathcal V} b\|/\beta
                   + C_r(1+N^3u\beta^{3/2})e^{-c_r\beta}.       \tag{29}
```
The test may have a large norm in the orthogonal complement. This point makes equal-time insertions accessible.

### A witness that survives in the neutral sector

Set $\omega_N=2\sin(\pi/N)$, $\omega_{u,k}=2\sin(\pi k/u)$ and define
```math
 \begin{aligned}
 B_j&= \sqrt{2/N^3}\sum_{\mathbf x}
               \cos(2\pi x_1/N)\, X_{12}(j,\mathbf x),\\
 v_N&=\frac1u\sum_{k=0}^{u-1}
               \frac{\omega_N^2}{\omega_N^2+\omega_{u,k}^2},
                    \qquad Y_j=B_j/\sqrt{v_N}.
 \end{aligned}
```
These are cut-invariant real spatial observables. In either version of $\mathcal V$ their projected covariance at equal times is one for $Y$. At opposite times it is
```math
                 r_N=\operatorname{sech}
                          (u\operatorname{arsinh}(\omega_N/2))
                         \longrightarrow \operatorname{sech}(\pi r)>0.
                                                                    \tag{30}
```
At the two spatial frequencies involved the squared length of the projection of the $12$-form onto curls is $\omega_N^2/(\omega_N^2+\omega_{u,k}^2)$, by the exterior multiplication formula. The temporal inverse Fourier transform is proportional to $e^{-j\eta}+e^{-(u-j)\eta}$ for $0\le j\le u$, where $\cosh\eta=1+\omega_N^2/2$. This follows by the homogeneous second-order recurrence off zero and periodicity. Dividing opposite by equal gives (30). Thus (29) proves convergence of $(Y_0,Y_m)$ to a centered Gaussian pair with unit variances and correlation $\operatorname{sech}(\pi r)$.

For any fixed $g$, let $d_g=g(g+1)/2$, $D_g=d_g+1$, and choose $D_g$ distinct real numbers $\lambda_i$. The matrix
$\mathcal M_{ij}=\mathbb E\exp(i\lambda_iY_0-i\lambda_jY_m)$
has a positive definite limiting matrix. After dividing out the diagonal factors $e^{-\lambda_i^2/2}$ on each side, that matrix has entries $\exp(\operatorname{sech}(\pi r)\lambda_i\lambda_j)$. Its power series through degree $D_g-1$ already gives an invertible Gram matrix by the Vandermonde determinant.

In the periodic law with transfer $K_0$, the square root of the opposite-layer density is the normalized kernel of $K_0^m$, since this kernel is pointwise nonnegative. Approximating it by its first $g$ real eigenfunctions gives squared error $S_g^{(0)}$. Squaring the approximant gives an $L^1$ error at most $2\sqrt{S_g^{(0)}}$, by Cauchy–Schwarz and the two $L^2$ norms. The squared kernel has separated rank at most $d_g$. Therefore $\mathcal M$ is within $2 D_g\sqrt{S_g^{(0)}}$ in operator norm of a singular matrix. Its limiting smallest singular value proves (26). This proof requires no thermal uniform integrability of a polynomial in the measured field.

### Local magnetic fields after taking the limits

With mesh $a$, use the dimension-two magnetic field and a real smooth magnetic test $f$ in the normalization
```math
  \mathcal F_a(f)=a^2\sum_x\sum_{1\le i<j\le 3}
                                      f_{ij}(ax) X_{ij}(x).    \tag{31}
```
This is the Riemann-cell volume $a^4$ times the physical field $a^{-2}\sqrt\beta F_{ij}$. At fixed physical periods, samples of a smooth test converge in the Fourier sums to their continuum values. To justify the projection limit in (29), first take trigonometric polynomials. At each nonzero frequency the discrete symbol $v_i/a$ tends to the continuum symbol $i p_i$, and the orthogonal projections have norm one. The zero-frequency magnetic component is projected out in both ensembles. Uniform approximation of the test by trigonometric polynomials controls the error in the Riemann-sum norm uniformly in the mesh. Hence (29) and real linear combinations give all finite-dimensional magnetic distributions of the Gaussian curl with this Fourier covariance. Growing all physical periods at fixed aspect next, smooth compactly supported tests give the continuum integral by Riemann sums. The multiplier is bounded and continuous except at zero, and the test transforms decrease rapidly. For fixed physical periods one may choose a common sufficiently large logarithmic slope in $\beta(a)$, since the exponential defect estimates beat the number of sites as $a\downarrow0$. These are joint distributions of smeared fields. This argument alone asserts no convergence of every nonlinear composite observable.

For one spatial $12$-magnetic field the limiting Fourier multiplier is
$(p_1^2+p_2^2)/(p_0^2+|\mathbf p|^2)$.
For a nonzero real smooth product test $f(t,\mathbf x)=h(t)g(\mathbf x)$ supported at positive time, take $h\ge0$ and $\int g\ne0$. Fourier integration in $p_0$ gives the reflected two-point function at an additional positive lag $s$ as
```math
 \int_{\mathbb R^3}
  \frac{p_1^2+p_2^2}{2|\mathbf p|}
  |\widehat g(\mathbf p)|^2
  \left|\int_0^\infty h(t)e^{-t|\mathbf p|}\,dt\right|^2
             e^{-s|\mathbf p|}\,\frac{d^3\mathbf p}{(2\pi)^3}. \tag{32}
```
It has strictly positive spectral measure in every sufficiently small interval of positive energies. The three-time form in the question is negative on a sufficiently delayed version of this vector for every proposed $0<r_*<1$, by the spectral multiplier argument of the [gauge-geometry note](geometry.md), equation (13) and the following paragraph. This adversary is gapless even after removing all continuous electric windings. The argument uses abelian additivity and the linear curl representation. No comparable global change of variables or Gaussian limit is assumed for compact simple groups.


## 10. A finite count record with no exceptional flags

One can replace the continuous grid products in Theorem 3 by **finite counts**. Even the number of trials per product can be reduced from order $\beta$ to order $\beta/s^2$. The original count cut $A$ is unchanged. These additional observations are made only in the two thin strips. They are not asserted to form a Markov chain.

For a grid-edge product $C$, represented by the unit vector $x\in\mathbb R^D$, take independent categorical draws conditional on $C$, with probabilities
```math
      p_{\nu\sigma}(x)=\frac{(2+\sigma x_\nu)^2}{2(4D+1)},
      \qquad \nu=1,\ldots,D,\quad \sigma=\pm1.
```
Their sum is one. Use
```math
          M=\left\lceil (4D+1)\beta/s^2\right\rceil,\qquad
                     \tau=M/(4D+1) .                            \tag{33}
```
Record just their count vector $\alpha$ on every selected coarse edge. This is precisely the squared Poisson feature in the wall paper conditioned on total count $M$. The total is independent of $C$. In particular no truncation loss arises from choosing this observation. Denote the resulting record by $\Theta_f$. Use independent observations on the opposite strip to get $\Theta_f'$. The underlying links still have the **exact** periodic Wilson law.

**Theorem 7.** With the constants of Theorem 3 enlarged if necessary, (2), (3), (3a) hold for $\Theta_f,\Theta_f'$ with the bound (16). In particular write
```math
         D_{ij}=\sqrt{\Pr(\Theta_f=i,\,\Theta_f'=j)} .
```
For every $g$, the square root of the thermal tail differs from the least Frobenius distance of $D$ to a matrix of rank at most $g$ by at most
```math
                   \sqrt{2(Z_{u-2p}/Z_u-1)}+2\sqrt{\varepsilon_0}.
                                                                    \tag{34}
```
The constants are independent of the energy levels, the volume and the characters of any global symmetry. One count record uses at most $C N^3w/s^4$ letters with alphabet size
$\binom{M+2D-1}{2D-1}$ per coarse edge.

Here are the details of the change in the proof. Given a count, choose a matrix-group point $\widehat x$ minimizing $\max_i|\alpha_i/M-p_i(\widehat x)|$. A measurable choice is automatic on this finite alphabet. Put $\widehat C$ equal to the selected matrix and make it the background for that grid edge. The difference $p_{\nu+}-p_{\nu-}=4 x_\nu/(4D+1)$ gives a uniformly Lipschitz inverse on the image, in the fixed representation. Declare a failure at the assigned cell if a count disagrees with its fitted probabilities by more than $c_*\rho$, where $\rho=\rho_0s^{-5}$ as above and $c_*$ is small. Use the fitted products in every background plaquette and background link. **Integrate the true coarse products** as single varying links in the tree gauge, assigning each such link to its own tail cell. The residual variable for every crossing edge, including the coarse one, is now $Z_e=U_e^{\rm tree}\widehat C^{-1}$. Require the same cube bound on every unfixed residual. All flag tests are functions of one residual cell and the fixed count data only.

The probability estimate (1) continues to hold. Conditional on the field, the probability that a given count differs from its true probabilities by more than $c_1\rho$ is at most $C e^{-c M\rho^2}$ by the elementary binomial Chernoff estimate in each coordinate. Otherwise, by taking $c_1$ small, the true and fitted products are within $c_2\rho$, with $c_2$ as small as needed. The distance estimate (4) and the coordinate chart comparison then leave only the same elementary plaquette witnesses as before. In particular $M\rho^2\ge c\beta/s^{12}$, stronger than the exponent needed in (1). For joint events choose disjoint closed cells and sum over which failures use count or face witnesses. Conditional on the links the count witnesses use disjoint draws and satisfy the bound uniformly. Apply (6) to the remaining face witnesses.

Next consider the log likelihood on the **one coarse crossing link** whose true value gives the product $x$ after tree gauge,
```math
                   \mathcal L(x)=-2\sum_{\nu,\sigma}
                             \alpha_{\nu\sigma}\log(2+\sigma x_\nu)
```
up to a constant. For the reference counts $\alpha_i=M p_i(\widehat x)$, the first derivative along the group vanishes at $\widehat x$, and the second derivative there is $4\tau$ times the metric. Indeed the ambient gradient is $-2\tau\widehat x$, the ambient Hessian there is $2\tau I$, and $\widehat x\cdot x''=-|x'|^2$ on the unit sphere. Perturb the counts by $O(M\rho)$ and the coordinates by $O(\rho)$ within the good cube. Smoothness and $2+\sigma x_\nu\ge1$ show that the log likelihood Hessian in the exponential chart is between $c\tau I$ and $C\tau I$.

There is a change in (5). With the coarse crossing link now variable, comparison of a crossing path with the route through the full wire adds the variation of that one wire link. In the closed cell at most $C s^3$ crossing links use a particular wire. Thus
```math
 \sum_{e\text{ assigned}} |v_e|^2 \le
       C s^5\sum_{p\text{ in cell}}|(dv)_p|^2
              +C s^3\sum_{e\text{ coarse crossing}} |v_e|^2 .
```
After multiplying by $\beta/s^5$, the last term is controlled by the new log likelihood Hessians. These are single-coordinate-block terms in the tree gauge. All constants remain uniform in the fitted background because the local corner comparison holds for its small plaquettes. The perturbation and Haar terms are absorbed as for (7). All derivatives with respect to different labels still have the locality and size used in (18) and (19). No count with a failed fit is left unrecorded as a background in an active neighborhood. In the two-replica argument a failed cell is frozen only as an unordered pair and its label is then summed out. This proves (16) for the finite observations. The stationary-strip argument is unchanged because the added draws are a stochastic function of each strip alone. This proves (34).

For finite computation the entries of $D^2$ **entrywise** are ratios of Wilson integrals with polynomial insertions, including the multinomial normalizers. One may replace each Wilson factor by the positive Taylor sum
```math
   e^{-2\beta}\sum_{k=0}^{K_0}\frac{\{\beta(1+q^{-1}\operatorname{Re}
                                        \operatorname{tr}U_p)\}^k}{k!}.
```
For $K_0+1\ge4e\beta$ the relative loss in a factor is at most $2^{-(K_0+1)}$ by the Poisson factorial moment. The total variation of the two-record law changes by at most $6N^3u\,2^{-(K_0+1)}$; hence the rank-distance error in (34) increases by at most the square root of twice this number. With these sums every integral uses only finitely many single-group Haar moments. This is a finite specification. Its raw dimension still grows exponentially in the number of records, and no feasibility assertion for numerical certification is made.

### How much can one lower the observation precision?

For fixed $s$ the argument permits $M=o(\beta)$ as well. In general set
```math
 c_s=\min\{s^{-5},\,\tau/(\beta s^3)\},\qquad
                   L_s=c_s^{-1/2}.
```
For $1\le\tau\le\beta$ take $\rho=\rho_0 c_s$ and suppose
```math
      c_s^2\min(\beta/s^4,\tau)\ge C\log(2\beta s).               \tag{35}
```
In this range the conclusions on transmission still hold with the new length $L_s$, with a possibly larger polynomial factor in (16). The probability estimates change. In (1) and (20) replace $\beta/s^{14}$ by
```math
 \Phi=c_s^2\min(\beta/s^4,\tau).
```
Indeed the allowed size of the elementary face chord is now a constant times $c_s/s^2$, and the count tolerance is proportional to $c_s$. These give the two costs in (35). At fixed $s$, all $M$ draws can land in a single specified category with probability at least $[2(4D+1)]^{-M}$. Every fitted vector assigns a positive mass bounded below to the other categories, so this event fails the fit. For $M=o(\beta)$ it rules out the original fixed-$s$ exponential estimate.

The lower Hessian bound in (7) is now $c\beta c_s$. Accordingly in (18) and (19) replace $s^{5/2}$ by $c_s^{-1/2}$ and $s^5$ by $c_s^{-1}$, respectively. Each interior cell touches at most $C s^4$ fine variables. Each of the two weighted exponential summations in the path estimate costs at most $C L_s^4$. The resulting weighted row sum is at most $C\beta s^4 c_s^{-5}$, polynomial in $\beta,s$ since $L_s\le s^{5/2}+\sqrt{\beta s^3}$. The modified (20) absorbs it by (35) with a sufficiently large constant. At fixed $s$ one may take $\tau$ of order $\beta^{2/3}\log(2\beta)^{1/3}$ with a sufficiently large constant. The estimates do not continue to arbitrarily low precision. Any stochastic processing of the invisible long wires in Theorem 4 also loses their joint signal.


## 11. A finite local conditional kernel even for an adversarial link exterior

The comparison admits a stronger version at a smaller power of $\beta$. It permits a standalone conditional calculation on a collar. In the following statement the supremum over the unobserved link exterior is taken **before** the expectation over the observed collar. The remaining expectation over the true marks matters. Uniformity in every possible set of marks is not claimed.

Use the multinomial observations of Section 10 throughout the four-dimensional grid, collecting the four positive edge counts at each coarse site. Denote the resulting finite field by $M_b$ at sites $b$ of the coarse torus $\mathcal L$. Work with the coarse maximum metric. Let $D_0$ be a nonempty set of sites, and let
```math
 \mathcal A=\{b:1\le d(b,D_0)\le k\},\quad
 \mathcal O=\{b:d(b,D_0)>k\},\qquad \Omega=D_0\cup\mathcal A .
```
Take a collar with $\mathcal O\ne\varnothing$. For each vector $c$ of marks on $\mathcal A$, compute the following finite kernel $L^\zeta_c$.

1. Work after fixing the cell trees. Put arbitrary values $\zeta$ on the non-tree links whose assigned cells are outside $\Omega$. Keep the original Wilson plaquette factors meeting variables in $\Omega$ and the multinomial likelihoods of exactly the marks in $\mathcal A$.
2. Integrate the remaining non-tree links in $\Omega$ with their product Haar reference and normalize. Return the distribution of the count marks on $D_0$, using fresh independent draws there.

The selected values on the outside endpoint cells may be fixed to the identity, for example. This calculation uses only the action, the geometry within one extra cell of the collar, the given marks and the chosen exterior values.

**Theorem 8.** For all sufficiently large $\beta$, $2\le s\le\beta^{1/44}$ and $k\ge C s^5\log(2\beta)$, let
$Q_0=(1+|D_0|)(k+1)^4$.
Then
```math
 \begin{split}
   \delta&=\mathbb E\,\sup_{\zeta,\zeta'}
           \operatorname{TV}(L^\zeta_{M_{\mathcal A}},
                                         L^{\zeta'}_{M_{\mathcal A}})\\
         &\le C(1+\beta Q_0)^{20}
                                \exp[-c k/s^{3/2}].             \tag{36}
 \end{split}
```
The constants are independent of the total torus size. The rate refers to distance in coarse cells. For the full Markov comparison in the wall paper it follows that
```math
  \mathbb E\operatorname{TV}\left(
    \mathcal L(M_{D_0}\mid M_{\mathcal A},M_{\mathcal O}),
    \mathcal L(M_{D_0}\mid M_{\mathcal A})\right)\le\delta.       \tag{37}
```
This prices the error of using just the collar for the finite count field. It does not estimate how much its distribution changes if the collar itself changes.

### 11.1. Deterministic local energy control

At each assigned cell in the collar use its fitted product $\widehat C$ from (33) to define residual coordinates as in Section 10. At cells outside the observed collar one can instead use the identity as reference. For a positive coarse edge $e$ with observed empirical probability vector $a_e=\alpha_e/M$ let
```math
 \ell_e(C_e)= M\sum_j a_{ej}\log(a_{ej}/p_j(C_e))
```
with zero terms interpreted by continuity. This differs from the negative log likelihood only by a data-dependent constant and is nonnegative. The probabilities $p_j$ are bounded below by a fixed positive number, and the inverse on the image is Lipschitz. Therefore
```math
  \begin{split}
    \ell_e(C_e)&\ge cM d_G(C_e,\widehat C_e)^2,\\
    \ell_e(C_e)&\le C M\big(\|a_e-p(\widehat C_e)\|^2+
                                       d_G(C_e,\widehat C_e)^2\big).
  \end{split}                                                  \tag{38}
```
Indeed relative entropy dominates half the squared $\ell^1$ distance and is at most the chi-square divergence, and the fitted residual is at most a constant times the residual at any other $C_e$.

Define $E_b$ as the sum of $\beta W$ over fine plaquettes with lower corner in $b$, plus the $\ell_e$ on observed coarse links starting in $b$. Each term is nonnegative and at most $C\beta$, including the likelihood by (33) and the lower bound on $p_j$. Use $J^+$ for the one-cell enlargement of a set $J$. For a subset of cells write $E(J)=\sum_{b\in J} E_b$. For a cell $b$ in the collar let $D_b$ be the sum of the squared group distances of its residual variables from the identity. We have, for every configuration in the collar interior,
```math
        \beta D_b\le C s^5 E(\{b\}^+).                           \tag{39}
```
In fact the full nonlinear path fillings of Section 2 give the same estimate as (5) in distances by the triangle and Cauchy–Schwarz inequalities. Add $Cs^3$ times the squared distances of the true coarse crossing links from their fitted values, as in the proof of Theorem 7. Inequality (38) controls this last cost since $\beta/M\le C s^2$. No good-cell condition is used in (39).

Record also the **function of the fixed collar data**
```math
     B_b=\beta\sum_{\square\text{ on closed }b}d_G(\widehat C_\square,1)^2
              +M\sum_{e\text{ starting in }b}
                                  \|a_e-p(\widehat C_e)\|^2 .
```
This function is used only in cells whose closed box products are available. Under the true observations and for any set $J$ of such cells,
```math
       \mathbb E\exp\left(c s^{-2}\sum_{b\in J}B_b\right)
                                              \le e^{C s^2|J|}. \tag{40}
```
For the proof compare a fitted product with the true one using the Lipschitz inverse and the empirical residual at the true product. Conditional multinomial concentration implies a uniform exponential moment of $cM\|a_e-p(C_e)\|^2$, with conditional independence over edges. Use $\beta/M\le C s^2$. For a true coarse plaquette the squared distance is at most $C s^2$ times the sum of fine defects filling it, by (4) with Cauchy–Schwarz on the filling. The fills are ordinary rectangles of area $O(s^2)$. Fine faces have bounded multiplicity in these fills over $J$. Apply (6) to obtain (40).

### 11.2. The boundary cannot force an extensive collection of interior defects

Fix any choice $\zeta(c)$ of the exterior, allowed to depend arbitrarily on the observed marks. Sample the collar data from their true law and then sample the interior from the finite kernel with that exterior. This synthetic sample need not have the original law. We prove that a set of $l$ specified cells in the middle third of the collar are simultaneously flagged in this sample with probability at most
```math
                          \exp(-c\beta l/s^{19}).               \tag{41}
```
Constants of the middle band can be changed as long as there is a fixed fractional buffer.

For any interior set of cells $J$ with room for two neighboring layers in the collar, condition on its exterior links and all marks. The sum of energy terms depending on the variables in $J$ is bounded below by the sum $E$ in its one-cell interior, after including all terms with bases in $J^+$ as needed. This harmless choice of including constants ensures that all plaquette terms near the boundary are counted by their bases. In the integral over $J$ restrict each residual to distance $1/\sqrt\beta$ of the identity. The Haar volume is at least $\exp[-C s^4|J|\log(2\beta)]$. The energy with bases in $J^+$ on this event is at most
```math
 C s^4 |J|\log(2\beta)+ C s^2\sum_{b\in J^+}B_b
                         + C\beta\sum_{b\in J^{++}\setminus J}D_b .
                                                                    \tag{42}
```
To verify this, in the identity residual background all plaquette products cancel except at simultaneous crossings of two coarse coordinates. There are $O(s^2)$ fine copies of each coarse plaquette per box. Perturb the links and sum squared distances using bounded incidence. Interior perturbations cost $O(s^4|J|)$. Exterior perturbations cost the last term, and (38) bounds the likelihoods. Terms with bases outside $J$ whose variables are unchanged satisfy the same estimate. One may replace $J^+$ by $J^{++}$ in the $B_b$ sum without weakening the conclusion. The logarithm displayed in the first term also covers the volume cost, increasing $C$.

For completeness take a target set $S$ of $l$ cells and let $S_j$ consist of all cells within $6j+2$ of $S$. Apply (42) to $J$ the $6j+4$ neighborhood of $S$. The last sum of (42) is bounded by $C s^5 [E(S_{j+1})-E(S_j)]$ by (39), because the cells controlling the exterior perturbations are outside $S_j$ and within $S_{j+1}$. The conditional probability of an energy with bases in $J^+$ exceeding the bound in (42) by $t$ is at most $e^{-t}$ after the volume cost. This follows by using $e^{-\text{threshold}}$ as an upper bound on the tail integral and the restricted integral as a lower bound on the normalizer. In particular there are nonnegative random $X_j$, each with conditional tail at most $e^{-t}$ given the marks, such that
```math
 E(S_j)\le C s^5[E(S_{j+1})-E(S_j)] + C s^4|S_{j+1}|\log(2\beta)
                      + C s^2\sum_{b\in S_{j+1}}B_b+X_j.        \tag{43}
```
For example take the positive part of the excess on this line. The bound in terms of the random energy shell on the right is larger than the original bound in terms of the fixed exterior displacements, so its excess has the same tail upper bound.

Take $J_*=\lceil C_1 s^5\log(2\beta)\rceil$ with $C_1$ large, fitting all neighborhoods inside the collar by the lower bound on $k$. Rearrange (43) so the next energy has coefficient $C s^5/(1+C s^5)<1$ and the other terms have the complementary coefficient. Iteration gives
```math
 E(S_0)\le C s^4 l(J_*+1)^4\log(2\beta)
                + C s^2\sum_{b\in S_{J_*}}B_b
                +\max_{0\le j<J_*}X_j .                       \tag{44}
```
Here $|S_j|\le C l(j+1)^4$, and the terminal energy term is absorbed using the pointwise upper bound $C\beta s^4$ per cell and the geometric decay. No independence of the shells is used.

If the $l$ target cells are flagged, either a fitted datum or a residual in each is too large. Equations (38)–(39), the definition of $B_b$, and $\rho=\rho_0s^{-5}$ give
```math
                  E(S_0)+\sum_{b\in S}B_b\ge c\beta l/s^{15}.
```
The first term in (44) is smaller than half this cost for $s\le\beta^{1/44}$ and sufficiently large $\beta$. The maximum of the $X_j$ has tail at most $J_* e^{-t}$. For the marked term use (40) with threshold $c\beta l/s^{17}$ for the $B_b$ sum. Its probability is bounded by
```math
         \exp\left(-c\beta l/s^{19}+ C s^2 l(J_*+1)^4\right).
```
The last positive exponent is absorbed since $s^{41}\log(2\beta)^4=o(\beta)$ in the stated range. This proves (41) uniformly for all selections of the exterior. The statement is a probability over the **true** data, even though the second sampling stage uses the chosen boundary.

### 11.3. The two ends of an annulus

Choose for each value of the marks any two link exteriors $\zeta,\zeta'$. The alphabet is finite and the finite conditional probabilities are continuous on compact exterior spaces, so one can choose maximizing exteriors in (36). Use two independent draws in $\Omega$ at these exteriors, randomly reversing the order of the two entire draws and exteriors by a fair coin. Keep only a middle band of collar cells free for the argument of Section 6. The inner region containing $D_0$, with the nearer part of the collar, is now **one additional unordered pair**, labeled $0$. The outer region including the prescribed exteriors is labeled $*$. All swaps in the interior band and the global reversal respect the two-copy comparison. In particular the two possible roles for the fixed exteriors are included before conditioning. If both exteriors are identical the desired comparison is trivial.

Use the flags in and immediately next to this band with a one-cell buffer as before. In either replica (41) applies by using a slightly wider middle band for that estimate. Hence the probability that $j$ specified interior cells are frozen is at most $(C e^{-c\beta/s^{19}})^j$ after adjusting constants. The integrated log weights satisfy (19) as before, with $n_*,n_0\le C s^4 Q_0$ since only the interfaces of the two ends affect the comparison. The observation on $D_0$, averaged over its fresh count draws, depends only on sign $0$ when all unordered data have been fixed.

There is one detail in summing paths to a large endpoint. In the deletion proof of (17), always reveal the target label $0$ **last** in the fair reference expansion. For that last covariance use the trivial remaining oscillation of the test, giving a terminal coefficient $b_{i0}/4$ times its oscillation. In earlier increments no prefix contains $0$. Thus the paths traverse only distinct rare interior cells until the last step to $0$. The large size of an endpoint never enters a repeating interior row bound. The distance between the two composite ends is at least $c s k$. As in Section 6 the first and final weights cost polynomial factors in $\beta,s,Q_0$, and the interior series is geometric since $C\beta s^{29}e^{-c\beta/s^{19}}$ is small. For instance the sum of initial weights after reserving the distance exponential is at most $C\beta s^9 Q_0^{5/2}$ by the crude count $C Q_0$ of band cells twice. The maximum terminal cost is at most $C\beta s^9 Q_0$, also covering the direct term after reserving its exponential. This gives (36), with the loose polynomial shown there. More explicitly, conditional on the unordered data the two orders of the external pair are equiprobable by global reversal. Integrating the difference of the target expectations at these two signs yields precisely the difference of the original two conditional predictions.

Under the true law, conditioning further on the marks beyond the collar merely changes the mixing law of the exterior links of $\Omega$. The same holds if all more distant fine data are given in the tree coordinates. Thus (36) implies (37). If a patch comparison for the retained field uses $L^\zeta_c$ in place of the entire exterior conditional, two such substitutions in a coupling cost at most $2|D_0|\delta$ in expected Hamming distance. This holds for every coupling of the two exteriors with the correct marginal law of the observed collar at either end. It follows by maximal coupling of each conditional draw to its local substitute and gluing. The local kernels are true positive finite integrals, which can also be approximated by the Taylor method of Section 10 on just the relevant plaquettes. What remains is a contraction for **different** collars sampled from the actual mark law, with the appropriate allowance for global information. Taking a supremum over different marks would be a stronger and potentially false requirement.

