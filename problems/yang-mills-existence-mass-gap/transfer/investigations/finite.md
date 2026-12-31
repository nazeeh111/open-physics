# A finite-volume test with movable boundaries for Wilson theory

**Subsequent obstruction.** [A magnetic obstruction to local variance tests](../paper/flux.tex) disproves the universal application of (3), including the choice $n=1024$ for $\mathrm{SU}(4)/\{\pm I\}$ at large inverse coupling. The conditional implications below are retained to identify the exact failure and to cover the cases outside this obstruction. A different [criterion allowing multiple components](../paper/sectors.tex) still requires a proof of its own positive-spectrum bound.

**Scope.** Theorem 1 below reduces a uniform Euclidean sampler gap to a conditional variance comparison in a single bounded physical region. It proves an estimate on discarded boundary configurations for the actual Wilson density, including for functions that concentrate on those configurations. Theorem 2 transfers the result directly through periodic correlations in the required order of limits under a stated approximation condition. Theorem 3 gives a separate sharper finite-size bound for single links and for ordinary nearest-neighbor frustration-free Hamiltonians. These are mathematical results with proofs below. I have no proof of the local comparison in the four-dimensional scaling regime or of all the field identifications needed to apply Theorem 2 to the submitted reconstruction.

The verification script is [finite.py](../checks/finite.py). Its finite examples are diagnostics. No numerical sweep underwrites an infinite-volume claim.

## 1. What can be tested locally

Use an arbitrary compact matrix Lie group in a faithful unitary representation of dimension $d_G$. Normalize Haar to one. Each plaquette has cost
```math
 W_p=1-\operatorname{ReTr}(U_p)/d_G\in[0,2],
 \qquad d\mu=Z^{-1}\exp(-\beta\textstyle\sum_p W_p)\,dU .
```
Here $dU$ is product Haar on the positive links, and inverse links carry inverse matrices. A convention using $\beta_{\rm raw}\operatorname{ReTr}U_p$ has $\beta=d_G\beta_{\rm raw}$. Constants in probability estimates may depend on the group and representation. Neither the Haar manipulations nor the geometry need simple connectivity.

On a four-dimensional rectangular torus let $a$ be the fine spacing. Work first in fine lattice units. Choose a stride $b\ge8$, a power of two, and an integer $n\ge1024$. Assume each period is divisible by $2b$ and exceeds $4(n+12)b$. Put $\beta\ge1$. A block $B_i$, indexed by a site of the stride-$b$ grid, consists of all links with both endpoints in
```math
 bi+[-3b/4,3b/4)^4 .
```
The blocks overlap by a macroscopic fraction. At a genuine continuum application $ab$ can tend to a fixed positive length. The test below then involves a fixed number of blocks while the number of fine links grows.

For a link set $D$ write $P_D$ for conditional expectation given its exterior and $Q_D=I-P_D$. Put $Q_i=Q_{B_i}$ and
```math
 L=\sum_i Q_i,\qquad {\cal E}(f)=\langle f,Lf\rangle=\sum_i\|Q_i f\|_2^2 .
```
This is a dimensionless heat-bath generator, with no division by the number of blocks. It acts on the full $L^2(\mu)$. Its kernel is exactly the constants. Indeed the finite-cutoff density is equivalent to product Haar with upper and lower bounds, the blocks cover every link, and independence of each individual coordinate under product Haar forces a function to be constant. Blocks with grid distance greater than one in maximum norm have no plaquette in common. The corresponding conditional projections commute by conditional product structure. A block can have at most $3^4-1=80$ noncommuting neighbors.

For $z$ on the stride grid use the following sets of **internal links**, meaning that both endpoints lie in the indicated closed cube. All coordinates of the bounds are displaced together.
```math
 \begin{split}
 C_z &: [bz-b,\ b(z+n)+b]^4,\\
 D_{z,l} &: [bz-2b-3l,\ b(z+n)+2b+3l]^4,
       \quad 0\le l<b/4 .
 \end{split}                                                     \tag{1}
```
Vector interval notation here means the product of the four coordinate intervals, with the same scalar offsets. Work in the local unwrapped chart. Define $J_z=z+\{-4,\ldots,n+4\}^4$, $M=|J_z|=(n+9)^4$, and $M_s=M-(n+1)^4$. Every block meeting $D_{z,l}$ belongs to $J_z$. A block containing an entire plaquette of the one-step exterior shell below must in addition have index outside $z+[0,n]^4$.

Let $\Xi_{z,l}$ consist of the plaquettes in the cube enlarged by one fine step that have at least one vertex outside the original cube and all their links outside $D_{z,l}$. These shells are pairwise disjoint as $l$ changes. Each intersection with a block contains at most $C_0 b^3$ plaquettes for an absolute $C_0$, by counting base points within two layers of a face. Let $S$ be the greater of the maximum shell cardinality and $M_s C_0 b^3$. This is of order $(nb)^3$. For two fixed constants $A_*,D_*$ call the frozen exterior admissible if every nonempty subset $U$ of its shell satisfies
```math
 \beta\sum_{p\in U} W_p
 \ \le\ A_* |U|\log(e S/|U|)+ D_*\,\beta b^2.                    \tag{2}
```
This controls the total cost on arbitrary subsets, including sparse ones. With the choice below $D_*=O_G(n^3)$, so the second term divided by $S$ is $O_G(\beta/b)$. The test still allows badly curved individual plaquettes, extended defects, holonomies and arbitrary degrees of freedom beyond these shell conditions. It does not impose pointwise smallness on every link.

**Local problem.** Freeze the true exterior of one $D=D_{z,l}$. In its Wilson conditional measure, require for all square-integrable $f$
```math
 \lambda\ \|Q_{C_z} f\|^2
       \ \le\ \sum_{j\in J_z}\|Q_{B_j\cap D} f\|^2,\qquad
 \lambda=400/n^2.                                                 \tag{3}
```
It suffices that (3) hold for almost every admissible exterior at each of the listed sizes. The left side is the variance left by resampling the core given its complement. Hence a function depending only on the collar costs zero there. This condition is weaker than asking for a local spectral gap at least $\lambda$ on the entire patch. For example, a very slow independent degree of freedom confined to the collar can spoil that stronger condition. The trimmed updates in (3) act inside the patch, with the actual crossing plaquettes retained. In a gauge-invariant version of the conclusion, it suffices to test functions invariant under gauge transformations fixing the frozen exterior. The restriction of a globally invariant function has that property, and all update projections are gauge-equivariant. One can first average continuous functions over the compact vertex gauge group, then pass by density.

**Theorem 1.** There are finite $A_*=A_*(G)$ and $D_*=D_*(G,n)$ such that (3) implies $L^2\ge\gamma L$ with
```math
 \begin{split}
 r_0&=\cos(\pi/n),\quad
 \rho=r_0(1+2r_0)^3/27,\quad d_0=(1-r_0)(1+2r_0)^3,\\
 A&=n^4/16,\quad U_0=\cot^4(\pi/(2n)),\quad
 \kappa=U_0^2/(A M),\\
 \gamma&=\big[\lambda\kappa(1-4M_s e^{-\beta b^3})-d_0\big]/\rho .
 \end{split}                                                       \tag{4}
```
Use the bound when its numerator is positive. For $n=1024$, $\beta\ge1$, $b\ge8$ the bound $\gamma$ exceeds $3\cdot10^{-5}$. One may replace $400$ by a smaller or larger constant subject to the absorption and positivity checks below. The very large patch size is chosen for simple margins. No optimization of this blocked test is claimed.

### 1.1. A bound on all frozen shells that the test can skip

First, for every block $B_j$ and every prescribed collection $\mathcal P$ of plaquettes internal to that block,
```math
 P_{B_j}\exp\!\left(\eta\beta\sum_{p\in\mathcal P}W_p\right)
       \le \exp(K|\mathcal P|+K'\beta b^3),\qquad \eta=1/192.      \tag{5}
```
Here and below an upper bound on a conditional expectation holds almost everywhere in the exterior. The constants are independent of that exterior, the total volume, $b$ and $\beta\ge1$.

Here are details of (5), because replacing a conditional estimate by an unconditioned one would leave a serious gap.

* On a periodic cube of side $2b$, the partition ratio $Z(\beta/2)/Z(\beta)$ is at most $\exp(C(2b)^4+C\beta b^3)$. To see it, delete the wrapping plaquettes, which changes the log partition function by at most $C\beta b^3$. Wrapping links then integrate to one. For the free cube, fix the tree consisting of links in direction $\mu$ whose earlier coordinates $1,\ldots,\mu-1$ vanish. Its edges connect each vertex to the origin by first reducing the earliest nonzero coordinate and their count is the number of vertices minus one. Haar invariance makes the remaining edge variables independent Haar under the reference measure. For each non-tree link in direction $\mu$ at $x$, choose the first earlier coordinate $\nu$ with $x_\nu>0$. The plaquette comparing that link to its predecessor at $x-e_\nu$ has both $\nu$ links in the tree. These plaquettes are distinct and their holonomies, up to reversal, form triangular Haar coordinates in increasing order of the coordinate sum. Dropping all other factors bounds the partition at $\beta/2$ above by $(C_G\beta^{-\dim G/2})^m$, where $m$ counts the non-tree links. This one-link bound follows in a chart from the nondegenerate quadratic minimum of $W$ at the identity, and off the chart from compactness. For the lower bound at $\beta$, keep every non-tree link within chord $c/\sqrt\beta$ of the identity. The reference mass is at least $(c_G\beta^{-\dim G/2})^m$ and the Boltzmann weight at least $\exp(-C(2b)^4)$. The powers of $\beta$ cancel.
* Use tiles of side two. Pick one plaquette orientation and a plaquette whose center, in the first tile, has coordinates $1/2$ in those two directions and $1$ in the others. Reflect it through tile faces to get one plaquette per tile. Site reflection, with the tangent links on the cutting and antipodal planes fixed, leaves two independent reflected halves. Cauchy–Schwarz therefore bounds any tile pattern by the geometric mean of the two patterns obtained by duplicating either half. For insertions $1$ or $\exp(\beta W_p/2)$, divide the expectation by the expectation of the all-marked pattern to the power “marked fraction.” This ratio obeys the same inequality. A maximizing pattern can have a tile duplicated, then a run doubled until it fills a coordinate, and then the procedure repeated on each coordinate. The tile count per side is a power of two. Each duplicated pattern is still maximizing, so the maximum is the homogeneous ratio one. The all-marked expectation is at most $Z(\beta/2)/Z(\beta)$. Thus the log bound per marked tile is $C+C\beta/b$. The orbit of the chosen plaquette has base positions $0,3$ modulo four along each of its directions and odd positions in the other directions. Its $16$ translates, shifting by two along selected directions and by one along transverse directions, partition the plaquettes of that orientation. Hölder over these $16$ classes and six orientations gives the desired estimate for an arbitrary collection, absorbing the $O(\beta|\mathcal P|/b)$ term into $O(\beta b^3)$.
* Embed the actual block inside this $2b$ torus and adjoin an independent exterior with the Wilson weights of only wholly exterior plaquettes. Replacing the genuine fixed-exterior crossing weights by the torus crossing weights alters the action by at most $C\beta b^3$. Each system has only $O(b^3)$ crossing faces and $0\le W\le2$. The normalizing ratio costs at most the same exponential again. This proves (5) for the actual conditional expectation.

For each $(z,j)$ define the nonnegative random variables
```math
 Y_{l,j}=\max_{U\subseteq\Xi_{z,l},\ U\ {\rm internal\ to}\ B_j}
 \left[\beta\sum_{p\in U} W_p-A_* |U|\log(e C_0 b^3/|U|)\right]
```
with empty cost zero. Fix $A_*$ so $\eta A_*\ge K+3$. For a number $L_*>0$ let
```math
 F_{z,j}=\{\textstyle\sum_l Y_{l,j}>L_* \beta b^3\}.
```
For any simultaneous choices $U_l$, the sets are disjoint across shells. Apply (5) to their union, followed by the exponential Markov inequality. Sum over the at most $(e C_0 b^3/k)^k$ choices in any shell at cardinality $k\ge1$. Including the empty set the resulting sum per shell is at most $1+\sum_{k\ge1}e^{-2k}<2$. Thus
```math
 P_{B_j}{\bf1}_{F_{z,j}}\le
 \exp\big((K'-\eta L_*)\beta b^3+(b/4)\log 2\big)
 \le p:=e^{-\beta b^3}                                          \tag{6}
```
for $\eta L_*\ge K'+3$.

Scan the nested patches in (1) from largest to smallest, stopping at the first admissible shell. Its flag is measurable outside the selected patch, because the earlier tests involved only larger exteriors. Denote the disjoint success flags by $e_l$ and the failure indicator by $e_*$.

Every plaquette is entirely contained in at least one block by the overlap and $b\ge8$. For a subset violating (2), assign each of its plaquettes to one such block. Writing $k_j$ for the resulting piece sizes and $k$ for their sum, we must account for the subset entropy after splitting. Concavity of the logarithm now gives
```math
 \sum_j k_j\log(e C_0 b^3/k_j)\le k\log(eS/k).
```
Only $M_s$ blocks can be involved. With $D_*=4 M_s L_*$, failure of every shell implies $\sum_{l,j}Y_{l,j}>(b/4)D_*\beta b^2=M_s L_*\beta b^3$. Consequently
```math
 e_*\le\sum_{j\ {\rm at\ shell}}{\bf1}_{F_{z,j}}.                 \tag{7}
```
A single unconditional probability bound for $e_*$ would be insufficient in the next step.

### 1.2. A positive kernel for the overlapping blocks

For $i-z\in\{1,\ldots,n-1\}^4$ set $w_{z,i}=\prod_{k=1}^4\sin(\pi(i_k-z_k)/n)$ and take zero elsewhere. Then $\sum_z w_{z,i}=U_0$, $\sum_z w_{z,i}^2=A$. Let $K(x)=A^{-1}\sum_z w_{z,i} w_{z,i+x}$. Its factors, for $0\le t\le n$, are
```math
 R_t=\frac{(n-t)\cos(\pi t/n)+\cot(\pi/n)\sin(\pi t/n)}{n},
 \qquad R_1=r_0 ,
```
with zero beyond the support and reflection on negative displacements. These are nonincreasing by the overlap formula for symmetric unimodal sequences, obtained by decomposing each into nested interval indicators. For maximum distance at least two,
```math
 K(x)\le R_2=1-2(1-1/n)(1-r_0^2)\le 1-3(1-r_0)\le\rho .
```

A direct estimate of the different face, edge and corner overlaps by absolute values is wasteful. Add a positive semidefinite translation kernel
```math
 T(x)=d_0{\bf1}_{x=0}+{\bf1}_{\|x\|_\infty\le1}[\rho-K(x)].
```
Indeed its Fourier transform equals
```math
 d_0+\rho\prod_{k=1}^4(1+2u_k)-\prod_{k=1}^4(1+2r_0 u_k)
 \quad (u_k=\cos\theta_k).
```
A multiaffine function has its minimum at a vertex of the cube. Dividing by $(1+2r_0)^3$ at a vertex with $m$ negative signs gives
```math
 1-r_0+(-1)^m\{r_0 3^{1-m}-(1+2r_0)v^m\},
 \qquad v=(2r_0-1)/(2r_0+1)\in[0,1/3].
```
The first two values vanish. For even $m\ge2$ use $(1+2r_0)v=2r_0-1\le r_0$. For $m=3$ multiply by $2(1-v)$ to get $8/9-28v/9+4v^3$, decreasing to zero. Thus $T\ge0$ as a matrix, although individual entries can be negative.

Write $H_z=\sum_i w_{z,i}Q_i$ and
```math
 {\cal C}=A^{-1}\sum_z\|H_z f\|^2,\qquad
 {\cal R}=\sum_{\|i-j\|_\infty\ge2}
             [\rho-K(i-j)]\,\|Q_j Q_i f\|^2 .
```
Pairs are ordered and distances periodic. Add the nonnegative quadratic form of $T$ on the vectors $(Q_i f)_i$. All near off-diagonal overlaps of $K+T$ are exactly $\rho$ and its diagonal is $\rho+d_0$. Far pairs commute, with inner product $\langle Q_i f,Q_j f\rangle=\|Q_jQ_i f\|^2$. Therefore
```math
 {\cal C}+{\cal R}\le \rho\|Lf\|^2+d_0{\cal E}(f).                 \tag{8}
```

### 1.3. Why the discarded fields cannot defeat the test

Put $c=U_0/M$. Every block of positive weight lies in $C_z$. On a successful shell the core projection acts as the identity on $H_z f$, and the flag $e_l$ commutes with both. Completing a square with $\lambda c\, e_l Q_{C_z} f$ and using (3) gives
```math
 \|e_l H_z f\|^2\ge
 \lambda\sum_{i\in J_z}(2c w_{z,i}-c^2)\|e_l Q_i f\|^2 .            \tag{9}
```
Here the trimmed cost $\|e_l Q_{B_i\cap D} f\|^2$ is at most $\|e_l Q_i f\|^2$. In fact $P_i f$ is a predictor measurable outside $B_i\cap D$, and the flag is measurable there as well. This is a conditional least-squares estimate even when $B_i$ crosses the boundary.

Summing (9) over the disjoint flags and then over $z$ yields
```math
 {\cal C}\ge\lambda[\kappa{\cal E}(f)-{\cal B}],\qquad
 {\cal B}=A^{-1}\sum_{z,i} (2c w_{z,i}-c^2)_+
                             \|e_* Q_i f\|^2 .                     \tag{10}
```
Only $w_{z,i}>c/2$ can contribute. For $n\ge1024$ one has $c>0.15$, by $\cot x\ge(1-x^2/2)/x$ for these small $x$. The sine factors put each such $i$ at least $n/50$ inside all the faces of the weight cube. Every $j$ with a nonempty shell intersection lies outside $z+[0,n]^4$. Thus these $i,j$ are far and
```math
 \rho-K(i-j)\ge \sigma:=\tfrac12[1-R(1/50)]>9\cdot10^{-4},\qquad
 R(u)=(1-u)\cos(\pi u)+\sin(\pi u)/\pi .
```
Indeed $R_t\le R(t/n)$, $R$ decreases on $[0,1]$, and $1-\rho\le3\pi^2/(2n^2)$. The lower bound on $\sigma$ follows, for example, by integrating $-R'(u)=\pi(1-u)\sin(\pi u)$ and using $\sin x\ge x-x^3/6$.

For $g=Q_i f$ and $F=F_{z,j}$, decompose $g=P_{B_j}g+Q_j g$. From (6)
```math
 \|{\bf1}_F g\|^2\le2p\|g\|^2+2\|Q_jg\|^2 .
```
This is where a rare but highly correlated boundary is charged to an actual second update. Since $\sum_z(2cw_{z,i}-c^2)_+/A\le2\kappa$, (7) gives
```math
 {\cal B}\le4\kappa M_s p\,{\cal E}(f)+4\kappa{\cal R}/\sigma .
```
By $\cot x\le1/x$, $\kappa\le(8/\pi^2)^4$, so $4\lambda\kappa\le\sigma$ for $n\ge1024$. Substitute in (8) and (10) to obtain (4). This proves Theorem 1. In particular nothing is inferred about an unbounded test function from small probability alone.

## 2. From periodic block projections to the three-time inequality

This part uses no thermodynamic-limit interchange. The coupling, fine spacing and tori remain those of the proposed construction. The positive number $\gamma$ can come from Theorem 1 or any independently verified lower bound on the same sampler. Let $D_0>0$ bound the number of noncommuting neighbors from above.

### 2.1. Alternating complete walls

Let $K_{\rm sw}$ be a product of all block conditional projections, applying the even-time blocks first and then the odd-time blocks. Write $f_k$ for successive results and $d_k=f_{k-1}-f_k$. Orthogonality gives $\sum_k\|d_k\|^2=\|f\|^2-\|K_{\rm sw}f\|^2$. Immediately after its own update $Q_i f_k=0$. A later commuting update cannot increase this norm, and a noncommuting one increases it by at most $\|d_k\|$. Cauchy–Schwarz and summation over $i$ therefore give
```math
 {\cal E}(K_{\rm sw} f)\le D_0^2(\|f\|^2-\|K_{\rm sw} f\|^2).
```
On the centered space the spectral theorem applied to $L^2\ge\gamma L$ implies
```math
 \|K_{\rm sw}\|_{\rm cen}\le q:=D_0/\sqrt{D_0^2+\gamma}.
```

Let $P_E$ and $P_O$ condition on the collections of all **tangent spatial links** at times $2kb$ and $(2k+1)b$, respectively. An even block contains no odd-wall link and an odd block contains no even-wall link. Consequently
```math
 P_E P_O=P_E K_{\rm sw}P_O,\qquad
 0\le S_0:=P_E P_O P_E\le q^2 I\quad\text{on centered functions}.
                                                               \tag{11}
```
Only the second inequality uses the gap. For single links, one can assign updates of time-directed links to either parity and put spatial links in the parity of their time coordinate, with $b=1$.

Take centered functions $F,G$ with time supports in disjoint bands, separated around the circle in both directions by at least $d$ fine steps. Time supports include both endpoints of every link. Given either wall collection the open slabs between those walls are conditionally independent. Thus
```math
 \langle F,S_0^jG\rangle=\langle F,G\rangle
             \qquad\text{if }(2j+2)b<d .                         \tag{12}
```
Indeed the reduced word has $2j+1$ alternating projections for $j\ge1$. The first projection from the right can extend the support by at most $2b$ on either side and leaves it on the selected walls. Each following projection extends it by at most $b$. To insert a new projection in the pairing, conditional covariance vanishes whenever the supports involve no common open slab for that projection. After $k\ge1$ projections the right function is on the opposite walls, at distance at most $(k+1)b$ from its original band. Only the two adjacent intervals of length $b$ around each such wall can share an open slab with it, giving (12).

For an integer $j$ as in (12), apply the polynomial
```math
 p_j(x)=\frac{T_j(2x/q^2-1)}{T_j(2/q^2-1)}
```
where $T_j$ is the Chebyshev polynomial of the first kind. Since $p_j(1)=1$, (11)–(12) imply
```math
 |\langle F,G\rangle|
 \le \frac{\|F\|_2\|G\|_2}
  {\cosh(2j u)},\qquad u=\operatorname{arsinh}(\sqrt\gamma/D_0).
                                                               \tag{13}
```
Here $\cosh(2u)=2/q^2-1$. This estimate uses whole walls, so the propagation cost is independent of the number of block colors.

**Irregular periods.** The divisibility by $2b$ above is convenient, and can be removed for (4) and (13). Keep even fine periods for site reflection. Along an axis of fine length $L_{\rm fine}>4(n+12)b$, choose $N=2\lfloor L_{\rm fine}/(2b)\rfloor$ centers with integer increments differing by at most one and summing to the period. Then $b\le b_{\rm step}\le5b/4$. Use their Cartesian product. Replace $bz$ and $b(z+n)$ in (1) by the actual center positions of those indices, leaving all offsets and block sizes unchanged. Blocks a grid distance two apart still commute. Every plaquette still lies entirely in some block because the overlap along an axis is at least $b/4\ge2$. The inclusions in $J_z$ and the separation of the inner weights from the shell indices only use the lower bound on the steps. In (2) take the maximum shell size also over $z$. The local test must cover these patch geometries. The weight sums and Fourier bound are on the *index* torus, whose periods still exceed $2(n+9)$. Thus the proof of (4) is unchanged. The even and odd wall projections use the actual centers. The support proof of (12) uses $b_{\max}$, the largest time increment, in place of $b$. Accordingly (14) below uses $ab_{\max}$. If $b\to\infty$ and $L_{\rm fine}/b\to\infty$ in the iterated limit, $b_{\max}/b\to1$. No such irregular-grid extension is asserted for the frequency test of Section 2.3.

### 2.2. The field approximation needed in the periodic order of limits

Allow a fine-mesh limit at fixed volume followed by any common subsequential infinite-volume limit. It suffices to have arbitrarily fine sequences nested in this order on which the tested data approach their claimed values. Suppose on these periodic tori
```math
 \liminf \frac{\operatorname{arsinh}(\sqrt\gamma/D_0)}{ab}
           \ \ge\ m>0 .                                         \tag{14}
```
Use a finite lower bound $m$, and take the displayed lower limit along the actual mesh and volume extraction. For varying $\gamma$ we may first decrease it so that $u$ stays bounded, provided $ab$ is bounded above. For fixed $n$ in Theorem 1, a positive fixed margin in (4) and bounded $ab$ suffice. For single links, a diffusive lower bound $\gamma\ge c a^2$ suffices.

Fix positive physical times $s,h$. Choose even fine lattice shifts $s_a,h_a$ with $a s_a\to s$ and $a h_a\to h$. For a given positive-time word or finite linear combination $v$, write $c_k=\langle v,e^{-(s+kh)H}v\rangle$ in the proposed reflection reconstruction. The following condition on the three numbers $k=0,1,2$ is sufficient.

* For each resolution $j$ there are positive-time lattice functions $F_{a,V,j}$ with time support in a fixed physical band $[0,W_j]$ and ordinary Euclidean $L^2$ norms bounded by $B_j$ at late regulators. These constants may diverge with $j$.
* With $\theta$ acting by geometric time reflection, the three raw pairings
```math
   \mathbb E_\mu\big[\overline{\theta F_{a,V,j}}\,
                        \tau_{s_a+k h_a}F_{a,V,j}\big]            \tag{15}
```
  approximate $c_k$ with limiting errors at most $\epsilon_j\to0$. The limits or upper limits are taken with the same regulators and identifications as for the physical field. Component mixtures may be used as described below.

The approximation is required separately for all tested vectors. In the direct case the dense family itself has uniformly bounded Euclidean representatives. For renormalized local fields this is a real additional obligation. Bounded reflected norm is insufficient to justify the Euclidean estimate in (13).

For the following sufficient construction, require the forward sampling kernel and each approximant to intertwine the tested translations and the reflection. In particular use the same approximant translated or reflected at every placement. Under this hypothesis one way to verify the condition would be to exhibit a local forward coarse field $V_j$ sampled from the fine configuration with conditionally independent draws on separated supports. For the lattice insertion $X$, let $A_X=\mathbb E[X\mid V_j]$, and approximate it in ordinary $L^2$ by a function $F'_j$ of a small retained neighborhood with norm $\le B_j$ and error $\delta_j$. If for each of the three reflected pairs $X,Y$ the conditional product error $\|\mathbb E[XY\mid V_j]-A_X A_Y\|_1$ tends to zero, the joint error is at most that term plus $\delta_j(2B_j+\delta_j)$. Require the latter to vanish too, with the analogous adjoint/reflection conventions. If the two forward neighborhoods are disjoint and still within the proper half-spaces, $F_{a,V,j}=\mathbb E[F'_j\mid\text{fine field}]$ has the required pairing by conditional independence. Only these paired comparisons are used. The estimates on such a forward field have not been proved here for the full family of November labels.

**Theorem 2.** Assuming (14)–(15) and the stated approximation, the raw inequality holds at those three times with $r=e^{-mh}$.

*Proof.* Fix $j$ before passing to the regulator limits. Subtract the squared absolute mean from (15), writing $d_k$ for the resulting connected correlations, first at finite cutoffs. For every fixed number of lags, the matrices $(d_{p+q})$ and $(d_{p+q+1})$ on that range are positive semidefinite at all sufficiently large volumes. In fact they are reflection Gram matrices of the centered functions translated by $s_a/2+p h_a$ and $(s_a+h_a)/2+p h_a$. The supporting intervals lie in a closed half-torus eventually. Site reflection positivity follows by conditioning on the two tangent planes. This argument uses no assumption about positivity of a one-step transfer kernel.

The correlations are bounded by $B_j^2$. Take a subsequence for the means and all countably many lags, first in the mesh at each volume and then in the volume. Every such array of limits, still denoted $d_k$, has $d_k\ge0$ and $d_{k+1}^2\le d_kd_{k+2}$. At each fixed $k$ the other path around the torus becomes longer than $s+kh$. Taking the largest admissible degree in (13) then gives
```math
             0\le d_k\le C_j e^{-m(s+kh)} .
```
Indeed $2j' b\ge d-4b$ up to one more stride for the chosen degree $j'$ at large separation, and the loss is bounded by a constant times $e^{5u}$. Short separations can be included by increasing $C_j$. The rate statement follows by using any $m'<m$ first, then $m'\uparrow m$.

If $d_0=0$, then $d_1=0$. Otherwise, when $d_1>0$, successive ratios are nondecreasing by the two-by-two minors. A first ratio larger than $e^{-mh}$ would contradict the large-lag bound. Thus $d_1\le r d_0$ and, for $d_0>0$,
```math
 r d_0+d_2-(1+r)d_1\ge
 (d_0-d_1)(r d_0-d_1)/d_0\ge0 .
```
The case $d_1=0$ is immediate. The raw linear combination is the same because its constant coefficient sum vanishes. The limiting errors of the three entries cost at most $(2+2r)\epsilon_j$. Let $j\to\infty$. This proves the assertion, without ever identifying the finite-torus field with a stationary infinite-time cylinder. $\square$

Applying Theorem 2 to all complex linear combinations gives the matrix inequality. If the vectors span a dense physical subspace, the bounded spectral function
```math
 e^{-sE}(1-e^{-hE})(r-e^{-hE})
```
is negative exactly for $0<E<m$. Hence the spectral projection of that open interval vanishes. Neither vacuum simplicity nor nontriviality follows from this sign, and both must be supplied separately. No uniformity of $m$ in the group is required.

For a mixture of phases, apply the same test at least to every polynomial time translate $p(e^{-hH})v$ of every member of a countable determining set. Here $H$ can be the direct integral reflection generator. The averaged spectral measure for $v$, pushed to $x=e^{-hE}$, tests the signed multiplier against $|p(x)|^2$. Uniform approximation of continuous functions on $[0,1]$ excludes all negative support. The nonnegative phase spectral masses on $(0,m)$ then vanish almost everywhere, simultaneously on the countable set. Density in each phase and a verified intertwining of its physical time evolution suffice for almost every phase. For every supported phase it additionally suffices that the three-time polynomial forms be continuous in the phase parameter with full support of the phase law. A bare averaged inequality for one fixed list would not justify that inference.

### 2.3. An alternative restricted frequency test

Use a sequence of allowed frequencies $p_N\to p$ and take $\gamma_*(p)=\liminf_N\gamma_N(p_N)$ for that sequence, with fixed $D_0$. All limiting assertions here require the corresponding bound along this sequence. Nonconstant frequency means $p\ne0\bmod\pi$ for the two-wall shift.

This independent observation concerns a fixed spatial torus and the infinite-time limit at a **fixed** cutoff. It does not replace the periodic argument above. Order the blocks in parity classes, commuting within a class, with even time first. The sweep commutes with time shift by $2b$. At a frequency $p$ for which $e^{2iNp}=1$ on the circle of $2N$ walls, restrict the sampler and its sweep to the shift eigenspace with multiplier $e^{2ip}$, removing constants at zero frequency. If the sampler has a lower bound $\gamma(p)$ on that sector, the same proof gives (11) on it.

Let $\lambda\in(0,1)$ be the eigenvalue of the normalized $b$-step transfer for a centered wall eigenfunction $g$, with $b$ even. On each parity of walls sum $g(X_k)$ with factors $e^{-ipk}$. These two functions belong to the designated sector, up to the immaterial choice of shift sign. As $N\to\infty$ at allowed frequencies tending to $p$, the absolute correlation of these sums tends to
```math
 \frac{\left|\sum_{k\in\mathbb Z}\lambda^{|2k+1|}e^{i(2k+1)p}\right|}
      {\sum_{k\in\mathbb Z}\lambda^{2|k|}e^{i2kp}}
       =\frac{2\lambda|\cos p|}{1+\lambda^2}.                    \tag{16}
```
For clarity about this limit, at finite spatial volume the one-step symmetric kernel is obtained by integrating the temporal links between adjacent spatial slices, assigning half of each spatial action to either endpoint. It is continuous, strictly positive, symmetric and compact. The top eigenfunction is positive and simple by the positivity-improving property, and there is no eigenvalue of opposite sign of the same magnitude. Normalize the top eigenvalue to one and pass to the even power $T$. Its restriction off that eigenfunction has norm $\xi<1$ and is trace class. The eigenfunction on wall configurations is the ratio of the corresponding continuous eigenvector to the strictly positive top one, so it is bounded. In the periodic trace at separation $k$ insert the decomposition $T^k=P_{\rm top}+R_k$, with $\|R_k\|\le\xi^k$ and $\|R_k\|_1\le\|R_1\|_1\xi^{k-1}$ for $k\ge1$. Terms with one top projection give $\lambda^k$ and $\lambda^{2N-k}$. The double remainder is bounded by $C\xi^{2N-1}$ using one trace norm and one operator norm, also at $k=0$ by putting the trace norm on the long factor. The normalization and mean corrections vanish after summing these bounds. This proves (16).

Writing $\lambda=e^{-abE}$ therefore gives
```math
 \cosh(abE)\ge |\cos p|\sqrt{1+\gamma(p)/D_0^2}.
```
The right side exceeds one if $\gamma(p)>D_0^2\tan^2p$ at a nonzero frequency with $\cos p\ne0$. A time-independent topological mode need not be bounded in this test. The strict quantitative comparison and its use with a mesh-first construction are separate issues.

## 3. A sharper criterion when generators are attached to links

The $80$-neighbor geometry in Theorem 1 buys overlapping physical updates. A different method gives a much smaller asymptotic coefficient for the single-link geometry. This section treats any $d\ge2$. The interaction data are orthogonal projections $Q_e$ indexed by nearest-neighbor links of a $d$-torus. They can act on an infinite-dimensional Hilbert space. Two projections must commute except possibly in the following configurations.

* Parallel links have midpoint separation one along a coordinate axis.
* Perpendicular links have a common endpoint.

This includes Wilson single-link updates, where parallel links on opposite sides of a plaquette can fail to commute. It also includes nearest-neighbor spin projections, where collinear neighbors can fail to commute. Let $H=\sum_e Q_e$ and $H_B=\sum_{e\subset B}Q_e$ for all links with both endpoints in a vertex cube of side $\ell$ in lattice steps. Write $\lambda_\ell$ for a common lower bound in $H_B^2\ge\lambda_\ell H_B$ over all translates. In the Gibbs interpretation this local condition is an essential infimum over pinnings. This part does not use the stopping argument of Theorem 1.

**Theorem 3.** Let $w$ belong to $H^1_0((0,1)^d)$, be nonzero and nonnegative, permutation symmetric, invariant under reflection in each midplane and nonincreasing away from that midplane in each variable. Extend by zero. Define
```math
 I=\int w,\quad J=\int w^2,\qquad
 R(y)=J^{-1}\int w(x)w(x+y)\,dx .
```
Take $\ell=n+1$ and periods greater than $2\ell$. Put
```math
 \rho=R(e_1/n),\qquad R_\perp=R((e_1+e_2)/(2n)),\qquad
 \tau=\rho/R_\perp,\qquad M_\ell=\ell(\ell+1)^{d-1}.
```
For all sufficiently large $n$, and whenever $0<\rho\le R_\perp$,
```math
 H^2\ \ge\
 \frac{\tau\,n^d I^2\lambda_\ell/(M_\ell J)-(1-\rho)}{\rho}\ H .  \tag{17}
```
In particular the large-$\ell$ threshold multiplied by $\ell^2$ is
```math
 \frac{\int|\nabla w|^2}{2d(\int w)^2}.                            \tag{18}
```

*Proof.* Position each edge at its midpoint $x_e$. For a continuous uniform translate $z$ of the window let $w_{z,e}=w((x_e-z)/n)$ with periodization. All nonzero terms belong to the vertex box with lower corner $\lfloor z\rfloor$ and side $n+1$. Integration against Lebesgue measure on the full torus yields $\int w_{z,e}\,dz=n^d I$ and $\int w_{z,e}^2\,dz=n^d J$. A fixed link is in the vertex box for a set of translates of measure $M_\ell$.

The only nontrivial overlap comparison is between parallel and perpendicular neighbors. Give direction $\mu$ the vector
```math
 v_\mu=\sqrt{\tau}\,e_0+\sqrt{1-\tau}\, e_\mu
```
in an auxiliary Euclidean space. Consider the integral of
$\|\sum_e w_{z,e}\,v_{\mu(e)}\otimes Q_e f\|^2/(n^d J)$.
Its diagonal coefficients are one. A potentially noncommuting off-diagonal pair has coefficient exactly $\rho$, either from $R(e_1/n)$ or from $\tau R_\perp$. All other coefficients are at most $\rho$. To see this, $R$ is separately even and nonincreasing in each absolute coordinate. At fixed other coordinates the two slices entering the one-dimensional convolution are symmetric decreasing about the same center. Decomposition into centered interval indicators proves the monotonicity. Two distinct parallel links differ by at least one grid step in some coordinate. Perpendicular links have half-integer differences in their two directions. Periodization creates no additional overlap because the periods exceed $2\ell$. As in (8), commuting pairs have nonnegative inner products. The integral is thus at most $\rho\|Hf\|^2+(1-\rho)\langle f,Hf\rangle$.

For a lower bound keep only the common $e_0$ component. Write $H_z=\sum_e w_{z,e}Q_e$ and $P$ for the kernel projection of its enclosing $H_B$. Then $H_z P=0$ by positivity of the summands of $H_B$, and $\|(I-P)f\|^2\le\langle f,H_Bf\rangle/\lambda_\ell$ when $\lambda_\ell>0$. Completing the square against $\lambda_\ell(n^d I/M_\ell)(I-P)f$, as in (9), gives after integration
```math
 \frac{\tau}{n^d J}\int\|H_z f\|^2dz
 \ge \frac{\tau\lambda_\ell n^d I^2}{M_\ell J}\langle f,Hf\rangle .
```
This proves (17), with the $\lambda_\ell=0$ case immediate.

For any unit vector $v$, the translation difference quotient in $L^2$ gives
$1-R(tv)=t^2\|\partial_v w\|_2^2/(2J)+o(t^2)$. Symmetries make the matrix of the derivatives' inner products scalar, so $1-R_\perp$ is asymptotic to half of $1-\rho$. This justifies the auxiliary vectors eventually and proves (18). $\square$

### 3.1. The torsion profile

The minimizer of (18) among the stated scalar windows is the Dirichlet torsion function $w_d$, up to multiplication. It solves $-\Delta w_d=1$ on the open unit cube with zero trace. Indeed, for any $w$ integration by parts gives $\int w=\int\nabla w_d\cdot\nabla w$, and $\int|\nabla w_d|^2=\int w_d$. The nonnegative solution has all the required symmetries. To verify monotonicity, reflect each strip $0<x_j<s\le1/2$ into the cube about $s$. The reflected solution minus the original one is harmonic there with nonnegative boundary values. Reflection about $1/2$ handles the other half.

Write $\mathcal T_d=\int w_d$. Separation into the sine basis gives
```math
 \mathcal T_d=\int_0^\infty q(t)^d\,dt,\qquad
 q(t)=\sum_{k\ge1,\ k\ {\rm odd}}\frac{8}{\pi^2 k^2}
                         \exp(-\pi^2 k^2 t).
```
For $d=4$ the coefficient $1/(8\mathcal T_4)$ lies between $9.440$ and $9.443$. To enclose it, keep odd frequencies through $51$ on each axis and bound the omitted weighted sum by the omitted probability mass divided by $\pi^2 53^2$. The script sums integer rational terms and bounds $\pi$ separately.

In high dimensions $\mathcal T_d\sim\pi/(8d^2)$. Indeed
$-q'(t)=8\sum_{k\ {\rm odd}}\exp(-\pi^2 k^2t)\sim2/\sqrt{\pi t}$ by a Riemann sum, so $q(t)=1-4\sqrt{t/\pi}+o(\sqrt t)$. Substitute $t=y^2/d^2$. For small $t$, $q(t)^d\le e^{-c y}$, and on $t$ bounded away from zero use $q(t)\le e^{-\pi^2 t}$. Dominated convergence gives $d^2\mathcal T_d\to\int_0^\infty 2y e^{-4y/\sqrt\pi}\,dy=\pi/8$. Thus the large-box coefficient is asymptotic to $(4/\pi)d$, with the box limit first. This is smaller than the $(e/2)d$ leading coefficient proved optimal **within the product class** of [Tan, Zhang and Liao, Sections II–V](https://arxiv.org/pdf/2612.35848). Their equation (29) identifies the product torsion quotient. The midpoint construction here permits a general nonproduct torsion profile by correcting perpendicular overlaps in the auxiliary direction space. No optimality over all finite-size methods is asserted.

## 4. Finite tests for compact links with control of the discarded coordinates

At fixed coupling, mesh and patch size, (3) can be certified by a finite matrix and a scalar test. This section gives a reduction with a mesh cost controlled by block surfaces. It keeps the true marginal label probabilities. Approximating them by independent plaquette weights would require a separate comparison.

Fix an exterior of $D$ and abbreviate $A_j=B_j\cap D$. Partition the group into finitely many Borel cells of positive Haar measure and operator-norm diameter at most $\varepsilon$. A set of Haar measure zero can be omitted. Let $Y$ be the vector of cell labels, one per active link. In the **actual marginal** distribution of $Y$ write $\widehat Q_A$ for subtraction of the conditional expectation given all labels outside $A$. Assume the finite matrix inequality
```math
 \sum_j \|\widehat Q_{A_j}g\|^2
        \ge \lambda_0\|\widehat Q_{C_z}g\|^2
          \qquad\text{for all label functions }g .                 \tag{19}
```
Let $s_\partial$ bound the number of active links outside any one $A_j$ sharing a plaquette with that $A_j$. It is $O(b^3)$, since a link outside $A_j$ but in $D$ lies outside the original block $B_j$. Put
```math
 c_*=54\tanh(\beta\varepsilon^2/4),\quad
 \delta=1-c_*,\qquad
 \nu^2=\exp(36 s_\partial \beta^2\varepsilon^2/\delta)-1 .
```

**Theorem 4.** Suppose $\delta>0$, $\lambda_0>0$ and
```math
 0<\lambda<\delta,\qquad
 (1-\nu^2-\lambda/\lambda_0)(\delta-\lambda)\ \ge\ M\nu^2.        \tag{20}
```
Then (3) holds for that exterior, with the indicated $\lambda$. For fixed $n$ and a fixed strict label margin above the target, the error in this comparison goes to zero if $\beta\varepsilon b^{3/2}\to0$ and $\beta\ge1$.

*Proof.* Condition on all labels. In a single plaquette the change in the log likelihood ratio over two values of one link when another link changes is bounded by $\beta\varepsilon^2$. To see this, take the mixed difference of the trace. It inserts two matrix differences and all remaining factors have operator norm one. Inverses of unitaries have the same distance. With at most $18$ neighbors, the conditional influence bound proved in Section 5 gives a gap at least $\delta$ for the single-link and the covering block generators within every label cell. The proof uses only product reference measures and applies to normalized restricted Haar. The extra factor three in $c_*$ will be used below.

For a block $A=A_j$, fix the labels of its complement $O=D\setminus A$. Let $p_x$ be the conditional law of the continuous links in $O$ when the links in $A$ have value $x$. For any $x,x'$ interpolate the unnormalized exterior log densities linearly with parameter $t\in[0,2]$, starting at $x'$ and attaining $x$ at one. On this interval the absolute sum of coefficients of the two crossing actions is at most three. Thus the interpolated exterior law still has single-link gap at least $\delta$. Let $V$ be the difference of the two log densities. Its oscillation in a single exterior link is at most $12\beta\varepsilon$, from the six incident plaquettes, and only the $s_\partial$ links at the interface can contribute. The second derivative of the interpolated log partition function is the variance of $V$. The single-link estimate bounds it by $36s_\partial\beta^2\varepsilon^2/\delta$, using the squared-range bound divided by four for each conditional variance. Integrating the second derivative with the triangular weight on $[0,2]$ gives
```math
 \int (dp_x/dp_{x'}-1)^2\,dp_{x'}\le\nu^2 .
```
The same bound holds when either law is replaced by a mixture of such laws. This follows from convexity of $(u-v)^2/v$ jointly in the two densities. In particular it holds for the law conditioned on $Y_A$ versus the unconditional exterior law, still at the fixed $Y_O$. For any label function $g$, conditional Cauchy–Schwarz therefore gives
```math
 \|P_A g-\mathbb E[g\mid Y_O]\|
           \le\nu \|\widehat Q_A g\| .                             \tag{21}
```

Write $f=g+u$ where $g=\mathbb E[f\mid Y]$, and $X^2=\sum_j\|\widehat Q_{A_j}g\|^2$. Nested projection and (21) give $\|Q_A g\|^2\ge(1-\nu^2)\|\widehat Q_A g\|^2$. Further,
```math
 |\langle Q_A g,Q_A u\rangle|
    =|\langle P_Ag-\mathbb E[g\mid Y_O],u\rangle|
    \le\nu\|\widehat Q_Ag\|\|u\|.
```
Conditioning on all labels as well as the exterior only reduces the residual variance. Hence $\sum_j\|Q_{A_j}u\|^2\ge\delta\|u\|^2$ by the covering block bound inside each cell. Combining,
```math
 \sum_j\|Q_{A_j}f\|^2\ge
 (1-\nu^2)X^2+\delta\|u\|^2-2\nu\sqrt M X\|u\|.
```
On the other hand the label-only predictor $\mathbb E[g\mid Y_{C_z^c}]$ gives $\|Q_{C_z}f\|^2\le X^2/\lambda_0+\|u\|^2$ by (19). Subtracting $\lambda$ times this upper bound leaves a positive semidefinite two-by-two form precisely under (20). $\square$

**Finite input accounting.** For fixed $D$ only the neighboring exterior links and the tested shell matter. Cover those links by a finite net of radius $\epsilon$. Changing a link by that much changes the normalized plaquette trace by at most $\epsilon$. If $N_\partial$ plaquettes cross the patch, the unnormalized density ratios at the two pinnings lie between $\exp(\pm4\beta\epsilon N_\partial)$. The same holds for the unnormalized cell weights. All conditional variance comparisons, written as infima over predictors, transfer with a loss at most $e^{8\beta\epsilon N_\partial}$ in the ratio. Enlarge the right side of (2) by $4\beta\epsilon |U|$ when accepting net points, to include every rounded admissible exterior. The finitely many probabilities in (19) are compact integrals. For groups with computable charts and certified cell volumes, positive lower and upper enclosures for each can be obtained by further subdivisions, bounding the continuous Wilson weights on each subcell. Relative weight errors are handled by the same infimum comparison. One can use rational weights and rational thresholds with a margin, and test the quadratic form matrix by exact symmetric elimination. No such large matrix has been certified on the weak-coupling trajectory here. A separate uniform proof would still be needed as the cutoff changes.

**Why the mixing error matters.** Let $X,U$ be uniform signs with $\Pr(X\ne U)=p<1/2$ in the symmetric joint law. Update the two coordinates separately and retain only $X$, assigning $U$ a single constant label. Both the label generator and the residual generator conditioned on $X$ have gap one. But $X+U$ has eigenvalue $2p$ for the true sum of the two update complements. The mixed term is essential even when both reduced gaps appear perfect.

## 5. Calibrations and falsification tests

### A real Wilson regime where the comparison holds

For all groups above and $\beta\ge0$ with $c_\beta=18\tanh\beta<1$, the unweighted single-link generator has gap at least $1-c_\beta$ on any sufficiently large four-dimensional box or torus with arbitrary pinned exterior. So does a sum of block conditional generators covering every active fine link at least once. In particular, the local comparison (3) then holds with $1-c_\beta$ in place of $\lambda$, without (2). This strong-coupling check does not require $\beta\ge1$ in the probability lemma of Theorem 1 because it skips no shell.

Here are the details. Two distinct links occur together in at most one plaquette, with at most $18$ neighbors of any link. Changing one neighbor varies the conditional log likelihood ratio over a range at most $4\beta$. If a normalized likelihood lies in $[l,u]$ with $u/l\le e^{4\beta}$, convexity bounds its total variation from the reference by $(1-l)(u-1)/(u-l)\le\tanh\beta$, maximizing at endpoints reciprocal to one another. Write $C$ for the single-link influence upper matrix, with row sums at most $c_\beta$.

For a block $B$ and a changed exterior link $i$, couple two equilibrium block samples using repeated uniformly chosen single-link updates with a maximal coupling. Start with the two correct equilibrium marginals. The vector of disagreement probabilities is bounded at the next step by
```math
 v'\le [(1-1/|B|)I+C_{BB}/|B|]v+C_{Bi}/|B|.
```
The iteration gives the limiting upper vector $(I-C_{BB})^{-1}C_{Bi}$, without needing convergence of the joint coupling itself. Its sum over exterior $i$ in each row is at most $c_\beta$, since $C_{B B^c}\mathbf1\le c_\beta\mathbf1-C_{BB}\mathbf1\le c_\beta(I-C_{BB})\mathbf1$. For the coordinate oscillations $\delta_i f$ of a bounded function, this proves
```math
 \sum_i\delta_i(P_B f)
 \le \sum_i\delta_i f-(1-c_\beta)\sum_{i\in B}\delta_i f.
```
For the random average of $N_B$ block projections covering the domain, the oscillation sum contracts by at least the factor $1-(1-c_\beta)/N_B$. Iterating bounds the supremum norm of its powers on centered bounded functions by that factor to the corresponding power times the initial oscillation sum. Positivity, self-adjointness and density then give the claimed $L^2$ spectral gap for the sum of the complements. At fixed small $\beta$, the single-link version has a positive rate in lattice units. If used with $a\to0$ it would send the physical lower edge to infinity, destroying nonzero finite-energy propagation. It is not the required scaling trajectory.

### A gapless model with excellent local behavior

Use the four-dimensional massless scalar Gaussian with nearest-neighbor precision $-\Delta$ and fixed exterior in each finite box. Its conditioned covariances do not depend on that exterior. Its infinite-volume Fourier multiplier is $[4\sum_{\mu=1}^4\sin^2(k_\mu/2)]^{-1}$, locally integrable at zero. The Euclidean time covariance at spatial momentum $\mathbf k\ne0$ is proportional to $e^{-|t|E(\mathbf k)}$ with $4\sinh^2(E/2)=4\sum_{\mu=1}^3\sin^2(k_\mu/2)$. Thus the theory is reflection positive and gapless. An arbitrarily small positive mass approximates every fixed finite covariance list by dominated convergence. This control challenges the inference from finitely many excellent local measurements.

Take the site analogue of (3) and $f$ the sum of all active sites. Its core variance is at least
```math
 \frac{\cot^8(\pi/(2(N+1)))}{((N+1)/2)^4\,8(1-\cos(\pi/(N+1)))},
```
where $N$ is the number of core sites in each direction. This is the first normalized sine mode contribution to $\mathbf1^T(-\Delta_{C_z})^{-1}\mathbf1$. Each trimmed block variance is at most $m_b^4/[8(1-\cos(\pi/(m_b+1)))]$ with $m_b=3b/2$, by the first Dirichlet eigenvalue and domain inclusion. With $b\to\infty$ followed by $n\to\infty$, the best possible $\lambda$ times $n^2$ is consequently at most
```math
 (3/2)^6/(8/\pi^2)^4<27.
```
This falls strictly below the required $400$. It would be unsound to replace (3) by strict positivity for each fixed patch, or even by a lower bound of unspecified positive constant times $n^{-2}$. The strictly positive mass regularization also shows why matching a finite covariance table to within errors is not evidence of a positive limiting margin.

### Other traps

* A boundary event of probability $\varepsilon$ need not cost $O(\varepsilon)$ in a quadratic form. Take an independent rare bit $Y$ and a centered unit function $X$ of an interior bit. With $f=X{\bf1}_{Y=1}/\sqrt\varepsilon$, the full interior update energy is one and all of it occurs on that event. The second-update charge in (8) is essential.
* A phase mixture or additional zero-energy sector can pass the raw three-time test. Vacuum simplicity must be proved for the selected representation. If a discarded sector carries low energy, checking only the projected field algebra requires a density or intertwining proof.
* Gauge-invariant functions of a whole box can transform nontrivially on its interior when the exterior is frozen. A color-singlet degree-counting argument at free boundary need not apply in (3). The test as written does not delete conditional color sectors.
* The fixed $n$ comparison controls all larger periodic volumes through (8)–(10). It supplies no inductive control in $a$. For the obstructed groups, a replacement must account for the magnetic information. Uniform verification of (3) for other groups remains unresolved.

## 6. Independent challenges and references

1. Check (3) for the remaining group cases at the actual tuned coupling, one fixed physical stride and a strictly positive margin in (4). A counterexample must use admissible frozen links and the conditional core denominator. A failure of a stronger whole-patch gap is inconclusive.
2. Check (15) at the three required shifts for a dense collection of time-translated field words in the very same construction. Establish finite Euclidean bounds at each fixed approximation depth, or replace (13) with an estimate directly in the reflection norm.
3. Independently test the order of limits on a periodic family with an increasing number of ultraviolet degrees of freedom. An estimate for stationary infinite time at fixed cutoff alone does not pass this test.
4. For Theorem 3, verify both the perpendicular and the parallel overlap conditions and the factor $M_\ell$. A comparison of normalized local averages with unnormalized global generators changes the threshold.

The source inputs for the three results are the Wilson action and the displayed hypotheses. For method comparisons see [Gosset and Mozgunov](https://arxiv.org/abs/1512.00088), [Lemm and Xiang](https://arxiv.org/abs/2112.07756), [Lemm and Lucia](https://arxiv.org/abs/2409.09685), [Tan, Zhang and Liao](https://arxiv.org/abs/2612.35848), [Anshu, Arad and Vidick](https://arxiv.org/abs/1602.01210) and [Gosset and Huang](https://arxiv.org/abs/1509.06360). The earlier project [sweep calculation](https://github.com/nazeeh111/open-physics/blob/c42e45f893d091fb63eab24c57572e74dd11c013/problems/yang-mills-existence-mass-gap/paper/sweep-spectrum.tex) includes the single-probe reflection estimate and the polynomial filtering idea. Section 1 retains the otherwise discarded commuting pairs, and Section 2 uses complete alternating walls before passing through three fixed periodic pairings. The [November comparator](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) and [assessment repository](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6) fix the construction context. None of the conditional arguments above verifies that all their hypotheses hold for that witness.
