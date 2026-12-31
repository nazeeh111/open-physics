# Conditional Wilson measurements and the physical transfer

**Open problem.** These are sufficient tests on the Wilson measure and an obstruction to one attempted relaxation. No test here has been passed on a tuned four-dimensional weak-coupling family. The common attachment to the reconstructed physical space is stated in Section 6. There is no claim of a positive Yang–Mills mass in this note.

The shortest test is **Section 9.1**. In a four-step bridge of entire spatial slices, take the maximal correlation of the middle slice with its two neighbors jointly, at fixed endpoints. Its square below one half with a uniform margin would suffice. An exactly soluble two-state transfer passes this test while failing the shorter three-step test. **Section 9.4** permits exceptional endpoints at quantified cost. It uses a displaced pair of observations in the original periodic ensemble.

| Section | What the test uses | Main limitation |
|---|---|---|
| 2–3 | One- and two-block laws after random partial observation of a four-dimensional field | Integrated conditional susceptibility at intermediate revelation probabilities |
| 4 | Correlation matrices for several lengths of time bridges | The accumulated gain must be strict relative to the Brownian bridge |
| 5 | A reflection-positive field whose endpoints record the trajectory | A small mean conditional covariance at deterministic times can coexist with gaplessness |
| 7, 9 | A pair of time intervals of complementary random lengths | A quantitative bound is needed on the averaged excess for the resulting bridge |
| 10 | A weighted inequality on one finite physical patch, with a genuine Wilson estimate for skipping rare defects | The local inequality, including its boundary comparison, is unresolved |

## 1. Common convention and the conclusion to be reached

Fix a compact simple group and one faithful unitary representation of dimension $D$. Use Haar probability and Wilson density proportional to
```math
 \exp\left(\beta\sum_p D^{-1}\operatorname{Re}\operatorname{tr} U_p\right),\qquad \beta\ge0.
```
The constant subtracted from each plaquette action has no effect. Take a nondegenerate periodic box with mesh $a$ and physical side $P$, a multiple of the mesh. Remove the mesh at each fixed period, then increase the period along the proposed extraction. If the chosen construction uses an additional extraction, all comparisons below must use it. A dimensionful time divided by the mesh denotes an integer when it occurs as a matrix power. Fixed positive times can be restricted to a common grid. In natural units energy is inverse length.

A Wilson time transfer $T$ on a spatial slice has a nonnegative integral kernel and is self-adjoint with nonnegative spectrum. In temporal gauge the crossing weight on each spatial link is the exponential of a nonnegative multiple of the real part of a character. Its series is of positive type by tensor products and conjugates. Products, gauge projection and multiplication on both sides by the positive square root of the spatial weight preserve the operator inequality. Gauge averaging restores the temporal links. The kernel on a finite lattice is pointwise positive. Normalize by the top eigenvalue. A mark $F$ within $w$ layers gives a kernel $B_F$ with $|B_F|\le\|F\|_\infty T^w$ pointwise. The trace normalization is $Z=\operatorname{Tr}T^{P/a}$. These are the usual transfer facts, cf. [Lüscher, 1977](https://doi.org/10.1007/BF01614090). No property of a presumed low-energy spectrum enters.

For a bounded positive-time mark in a fixed physical box let
```math
 C_j=\mathbb E[(\Theta F)\tau_{jd}F],\qquad d>0 .
```
Here reflection $\Theta$ includes complex conjugation and link reversal as appropriate. Marks may depend on both regulators with a uniform bound per family. In the limits, a bound
```math
 |C_j-C_{j+1}|\le C_F e^{-m_0jd},\qquad m_0>0,                    \tag{1}
```
at all sufficiently large fixed integers $j$, with the same $m_0$ for every such family, suffices for the bounded marks. Indeed in the finite periodic trace the terms are positive coefficients times powers of the ratios of two transfer eigenvalues. Some ratios can exceed one. Empty collars avoid zero eigenvalues. Both Hankel matrices $(C_{i+j})$ and $(C_{i+j+1})$ are positive for each fixed size at sufficiently large periods. Extract all bounded entries together. For the limiting polynomial form, $a_k=\|z^kp\|^2$ is bounded and $a_{k+1}^2\le a_ka_{k+2}$. This implies $a_1\le a_0$, including the case $a_0=0$. Thus multiplication by $z$ descends to a positive self-adjoint contraction. Its measure at the constant polynomial represents the entries on $[0,1]$. In (1) the drop integrates $z^j(1-z)$, so the measure of $(e^{-m_0d},1)$ is zero. In particular for all polynomials $p$
```math
 \int |p(z)|^2 (r-z)(1-z)\,d\nu_F(z)\ge0,\qquad r=e^{-m_0d}.       \tag{2}
```
This conclusion is stable under limits of each finite list of entries. The approximating constants $C_F$ need not be uniform over that final approximation. Section 6 specifies the additional attachment to physical fields.

## 2. A random partial observation of the full Wilson measure

### 2.1. Test and statement

Freeze the spatial links of one time slice $A$ on the opposite side of the time circle from the marks. The remaining coordinates $X_i$ consist of either individual positive links or the complete lists of positive links based in four-dimensional blocks of physical side $b$, with the frozen links omitted. Use regular blocks, allowing boundary blocks of at least half side length, and denote by $b$ the maximum side. For individual links put $b=a$. To count blocks below use congruent blocks or ones of side between $b/2$ and $b$. Join two coordinates whenever they occur in one plaquette. The degree is at most $D_0=18$ for individual links and $D_0=80$ for blocks, since neighboring block indices differ by at most one in each of four directions. Freezing links can only remove dependencies.

Reveal each coordinate independently with probability $p$. The history $Y$ consists of the frozen slice, the Bernoulli mask $S$ and the values $X_S$. In the exact conditional law define
```math
 L(Y)=\sup_{(u_i)}\frac{\operatorname{Var}_Y(\sum_{i\notin S}u_i(X_i))}
                              {\sum_{i\notin S}\operatorname{Var}_Y(u_i(X_i))}.
                                                                    \tag{3}
```
The supremum uses positive denominators and square-integrable functions. Use zero for an empty family. At each history (3) uses only one- and two-coordinate conditional laws. Measurability follows by using countable dense continuous tests on the compact spaces. A gauge reduction is allowed. For gauge-invariant marks one may restrict each test to be invariant under the vertex rotations preserving the revealed data, including the frozen slice. Conditional averages of invariant marks have precisely this invariance, and all averaged operators used below preserve full gauge invariance.

Set
```math
 p_*=1-1/(4D_0),\qquad
 I(p)=\int_0^p \frac{K(t)}{1-t}\,dt,\qquad
 R=\int_0^{p_*} e^{I(p)}\frac{\mathbb E_p[(L(Y)-K(p))_+]}{1-p}\,dp. \tag{4}
```
Here $K\ge0$ is any deterministic integrable envelope, allowed to depend on the regulators. The expectation uses the *original* distribution of revealed values and independent masks. Put $\delta=\min(1/2,e^{-I(p_*)})$.

**Theorem 1.** Suppose $b$ stays bounded above and
```math
 \lim_{P\to\infty}\limsup_{a\to0}R=0,\qquad
 \liminf_{P\to\infty}\liminf_{a\to0}\frac{\sqrt\delta}{b}>0.       \tag{5}
```
Then (2) holds with any fixed $m_0$ below one quarter of the second quantity. The test at fixed physical $b$ asks for a bounded integral in (4). At the fine-link scale it permits $I(p_*)\le 2\log(\ell_0/a)+O(1)$ with a fixed reference length $\ell_0$ and uniform constant. No pressure estimate or passage from finite-volume transfer gaps is needed for this implication. Conditional distributions are always those on the full finite lattice. Unrevealed variables include every fine degree of freedom in unobserved blocks.

The construction of a variance estimate by exposing coordinates is related to [Chen and Eldan, Localization Schemes](https://arxiv.org/abs/2203.04163). The use of erasures in [the earlier Wilson slab analysis](https://github.com/nazeeh111/yang-mills-existence-mass-gap/blob/f8976df85ff181aecdc71ece081fbb017328e839/paper/slice-revelation.tex) concerns information about an opposite slice. Here the endpoint is the resampling operator on the entire field with one frozen time slice.

### 2.2. Variance bound, including rare histories

Let $P_S F=\mathbb E(F\mid A,X_S)$, $U=\mathbb E_{p_*}P_S$, and $QF=\mathbb E(F\mid A)$. These are operators on the original $L^2$, with $U$ a positive self-adjoint Markov contraction, $UQ=QU=Q$. Let $V(p)=\mathbb E_p\operatorname{Var}_Y F$. Differentiate the finite Bernoulli polynomial and apply the conditional variance identity to each newly revealed variable. This gives
```math
 -(1-p)V'(p)
 =\mathbb E_p\sum_{i\notin S}
    \|\mathbb E_Y(F\mid X_i)-\mathbb E_YF\|^2_{2,Y}
 \le \mathbb E_p L(Y)\operatorname{Var}_Y F.
```
For the inequality apply the adjoint of the summation map in (3) on centered functions. Since $\operatorname{Var}_Y F\le\|F\|_\infty^2$, integration with the factor $e^{I(p)}$ gives
```math
 \langle F,(1-U)F\rangle
 \ge\delta\left(\|F-QF\|_2^2-R\|F\|_\infty^2\right).          \tag{6}
```
If the parenthesis is negative use positivity when reducing the constant to $\delta$. No lower bound on the probability of a history has been imposed.

For bounded $g$ with $Qg=0$, applying (6) to $U^jg$, using $1-U^2\ge1-U$, yields
```math
 \|U^j g\|_2^2\le (1-\delta)^j\|g\|_2^2+R\|g\|_\infty^2 .
```
The spectral mass at $g$ of $[1-\delta/4,1]$ is at most $3\sqrt R\|g\|_\infty^2$ when $0\le R\le1$. Indeed $(1-\delta/4)^4\ge1-\delta$. For $R>0$ take the least $j$ with $(1-\delta)^j\le R$, so that this power exceeds or equals $R/2$. For $R=0$ send $j$ to infinity.

For the Chebyshev polynomial $T_k$ let
```math
 q_k(x)=\frac{T_k(2x/(1-\delta/4)-1)}{T_k(2/(1-\delta/4)-1)} .
```
It equals one at one. On $[0,1]$ its absolute value is at most one. On $[0,1-\delta/4]$ it is at most $2e^{-k\sqrt\delta}$, by $2\operatorname{artanh}(\sqrt\delta/2)\ge\sqrt\delta$. Hence
```math
 \|q_k(U)g\|_2\le 2e^{-k\sqrt\delta}\|g\|_2+\sqrt3 R^{1/4}\|g\|_\infty.  \tag{7}
```
The coefficient absolute sum is at most $(3+\sqrt8)^k$. All roots are positive, and the sum is $|q_k(-1)|=T_k(v+1)/T_k(v-1)$ at $v=2/(1-\delta/4)\ge2$. Each root factor of this last ratio decreases with $v$, giving the bound at $v=2$.

### 2.3. Propagation in the randomly unrevealed components

Take bounded $F,G$ supported, apart from frozen coordinates, on sets at graph distance at least $n$. For a given mask the unobserved connected components are independent given the revealed variables. Resampling a component does not enlarge dependence beyond that component and its graph neighbors. In particular $\langle F,P_S G\rangle=\langle F,G\rangle$ when no unobserved component meets both supports. This follows by conditioning, since conditional covariance then vanishes.

For a product of $k$ independently drawn projections, propagate the support of $G$ backwards through the masks. At one stage allow a stationary step or movement by $r\ge1$ edges along a simple path with the first $r$ vertices unobserved, stopping either within the component or on its outer boundary. This overestimates the support. For each initial vertex the expected sum of the path weights $e^r$ is at most
```math
 B=\sum_{r\ge0}(eD_0(1-p_*))^r=(1-e/4)^{-1}.
```
If the resulting reachable set misses the support of $F$, drop the leftmost projection in the pairing by conditional independence, then repeat. A spanning unobserved component would have supplied such a path. Since different stages use independent masks, the failure probability is at most $|\operatorname{supp}G|e^{-n} B^k$. On failure use the contraction bound twice. Expanding the polynomial and using $q_k(1)=1$, with $k=\lfloor n/4\rfloor$, now gives
```math
 |\langle F,G\rangle-\langle F,q_k(U)G\rangle|
  \le 2 |\operatorname{supp}G|e^{-\gamma n}\|F\|_2\|G\|_2,
 \qquad \gamma=1-\tfrac14\log((3+\sqrt8)B)>1/4.              \tag{8}
```
No product structure of the observed variables was used. The count concerns mask randomness alone.

### 2.4. Removing the frozen contribution

Choose $G=\tau_tF_0-\tau_{t+d}F_0$ and the first mark in the pairing to give $\Theta F_0$. Place the frozen slice at a distance comparable with $P/2$, with $t,d$ and the widths fixed until after the two limits. Then
```math
                    \|QG\|_1\le C(d/P)\|F_0\|_\infty .        \tag{9}
```
For a direct proof use any test of modulus at most one on the frozen slice, padded to the same width $w$ in layers as the other mark. Write $l,r$ for the two unmarked lengths in layers and $D'=d/a$. Both $l$ and $r-D'$ can be at least $P/(4a)$. In the transfer eigenbasis with eigenvalues $x_i$, the difference of trace weights is
```math
 x_j^l x_i^r-x_j^{l+D'} x_i^{r-D'} .
```
For $x_i\ge x_j$ use $u^{l'}(1-u^{D'})\le D'/(l'+1)$ at $u=x_j/x_i$, $l'=\lfloor l/2\rfloor$. The absolute difference is bounded by $D'/(l'+1)$ times $x_j^{l-l'}x_i^{r+l'}$. For the other order use the second term, interchanging the eigenvalues and using $\lfloor(r-D')/2\rfloor$. Zero terms cause no difficulty. For any resulting pair of exponents $v,w'$ summing to $P/a-2w$, Cauchy–Schwarz bounds the absolute sum over matrix entries by the product of two square roots of reflected traces with those gaps. Each trace is at most $Z$ times the squared sup norm by the pointwise kernel bound. Dividing by $Z$ proves (9) by duality. This is the only estimate needed for the frozen slice. It requires transfer positivity.

Apply (7) to $g=G-QG$ and keep (9) separately. The graph distance in (8) is at least $t/b-O(1)$ for a reflected pair, with the harmless rounding constant independent of the regulators. The support size is $O_{F_0,d}((1+1/b)^4)$ in a fixed length unit. For fixed $b$ this factor is harmless at large time. For $b\downarrow0$ the term vanishes at every fixed positive separation. More generally the exponential absorbs that power uniformly for large times at any rate below $\liminf\sqrt\delta/(4b)$, using $\gamma>1/4$. Send the mesh to zero, the period to infinity, then use all fixed $t=jd$. This proves (1) and Theorem 1.

## 3. What can be bounded directly

### 3.1. Wilson strong coupling, every boundary history

For single links let $m_{ij}$ count shared plaquettes of distinct links. Changing only link $j$ in the conditioning of $i$ changes the log of the unnormalized conditional density by a function of oscillation at most $4\beta m_{ij}$. The total variation distance of two such laws is at most $\tanh(\beta m_{ij})\le m_{ij}\tanh\beta$. Indeed if the likelihood ratio ranges in $[u,v]$, its mean is one, so its mean positive excess is at most $(1-u)(v-1)/(v-u)$, maximized at $u=1/\sqrt{v/u}$ for fixed $v/u$. Define $C_{ij}=m_{ij}\tanh\beta$, $C_{ii}=0$. The row sums are at most $c=18\tanh\beta$.

If $c<1$, in every history the total variation contraction coefficient from conditioning on a remaining link $i$ to the marginal at a different link $j$ is at most $[(1-C)^{-1}]_{ji}$. To see it couple two conditioned copies, updating a uniformly chosen remaining link by maximal coupling. Starting each marginal in equilibrium and averaging the disagreement probabilities over update times gives, along a converging subsequence, $v_k\le\sum_l C_{kl} v_l$ at every updated link, with $v_i\le1$ and zero on the other pins. This uses telescoping of the one-neighbor changes. Inverting the nonnegative geometric series proves the bound. The reverse coefficient has the same bound by symmetry. The centered conditional expectation norm between these two links is at most that bound as well. Indeed the positive operator obtained by going both ways contracts oscillation by the product of the two coefficients. Iteration on bounded centered functions, then the spectral theorem and density, gives the squared-norm bound.

Apply this to all the off-diagonal covariances in (3). The row-sum estimate gives $L(Y)\le(1-c)^{-1}$, so $R=0$ and $\delta=72^{-1/(1-c)}$ is admissible. This is a calculation in the Wilson measure for every indicated gauge group. It gives a lattice decay rate bounded away from zero at fixed such coupling. It cannot yield a nontrivial relativistic physical limit along this trajectory. A diverging inverse length $\sqrt\delta/(4a)$ eliminates the finite positive energies of the matched bounded probes. The tuned weak-coupling trajectory is outside the estimate.

A separate simplification at any coupling comes from the gauge stabilizer in (3). For example, a hidden link between two different components of the revealed graph contributes zero in the gauge-invariant test if one component is a tree. An arbitrary rotation at the root of that tree propagates uniquely along its revealed links and acts transitively on the hidden link. Thus the allowed one-link test is constant. The argument does not bound the links whose revealed paths close cycles.

### 3.2. Finite rank without dropping difficult observations

At a fixed regulator and positive tolerance, approximate each Wilson factor $e^{\beta u}$ by $e^{-\beta}$ times a Taylor polynomial for $e^{\beta(1+u)}$, where $-1\le u\le1$. The relative error is uniformly as small as desired by the factorial tail. Choose degrees so the entire product differs in log by at most $\varepsilon$, uniformly on all configurations. This remains true with any variables fixed. Normalization costs another $\varepsilon$. Comparing variances as infima over constants bounds the true $L(Y)$ above by $e^{4\varepsilon}$ times the approximate one. This argument also applies to (3) on a conditional time bridge below. The same density comparison applies to averages over the revealed data.

The new one-coordinate and pair densities against product Haar are polynomials $h_i,h_{ij}$. The span of a finite list of polynomials divided by $h_i>0$ contains the constants and every conditional prediction from any other single coordinate. Use the polynomials in a separated expansion of all the $h_{ij}$ and include $h_i$. On the orthogonal complement all cross terms vanish. Thus the full unrestricted quotient is bounded by the larger of one and the finite generalized Gram eigenvalue on these spans. One may keep all functions to obtain an upper bound even if a gauge restriction is desired. Inverses of positive densities can, for example, be approximated with explicit geometric-series remainders from their positive minimum and finite maximum. This finite reduction says nothing about the size of the resulting list. The number of coordinates of a block and the polynomial degree may both grow. It prevents a false positive from silently testing only the first few representations.

### 3.3. Calibration of the power of $a$

On a four-dimensional periodic scalar lattice use the centered Gaussian precision $(a/P)^2 I+8I-\mathrm{Adj}$, with one time slice frozen. The first Dirichlet sine along time, constant in space, has unit Euclidean coefficient norm and conditional variance
```math
 V(0)=[(a/P)^2+2-2\cos(\pi a/P)]^{-1}.
```
At reveal probability $p_*$ the mean residual variance is bounded uniformly. Indeed on an unobserved component of size $m$ the inverse precision has norm at most $m^2$. From each vertex take a simple path to an exterior neighbor at prescribed value zero for fluctuations. Cauchy–Schwarz on these paths proves the claim. The component of each given vertex has uniformly bounded second moment. A connected set of size $m$ containing that vertex has a rooted plane spanning tree. At most $4^{m-1}8^{m-1}$ embedded choices suffice by the binary traversal record of a tree and its edge directions. Multiply by the hidden probability $(1-p_*)^m$, taking $D_0=18$. Summing the resulting geometric tail proves the bound. Consequently any zero-defect envelope has $I(p_*)\ge 2\log(P/a)-O(1)$ by (6) before reducing $\delta$. Square-integrable tests here follow by truncation. The mass $1/P$ vanishes at large period. A bound that loses a factor $P^2$ in the reciprocal variance fraction would admit this gapless scaling.

## 4. A finite list of time-bridge tests

There is a different way to avoid a bound on every block history in (4). Use the exact Wilson chain of spatial slices spaced by a fixed physical time $d$, with $N=P/d$ integral. For finite $m\ge3$ and $2\le j\le m$, condition on the two endpoint slices of a bridge of $j$ steps. Its density on the remaining $j-1$ slices is
```math
 \frac{\prod_{i=0}^{j-1} T^{d/a}(x_i,x_{i+1})}{T^{jd/a}(x_0,x_j)} .
```
Define $\lambda_j$ as an upper bound on (3) for the $j-1$ individual interior slices, uniformly in the endpoints. Take $\lambda_2=1$, $1\le\lambda_j<j-1$ for $j\ge3$. All slice variables enter, with no finite-state assumption.

Write
```math
 u_2=1,\qquad u_j=\frac{2\sum_{l=2}^{j-1}u_l}{j-1-\lambda_j},
 \qquad b_j=\frac{j(j^2-1)}6.                                    \tag{10}
```
**Theorem 2.** If $u_j<b_j$ for some such $j$, with a common strict margin at all late regulators, the time-slice heat-bath operator defined below has a gap at least
```math
 \Delta=\frac{5}{j^2-4}\left(\frac{b_j}{u_j}-1\right)>0.            \tag{11}
```
Take a common positive lower bound if the estimates depend on the regulators. The limiting reflected observations obey (2) with
```math
                   m_0=\frac1{2d}\operatorname{arcosh}(1+\Delta/2).      \tag{12}
```
One sufficient test, allowing losses and gains at different lengths, is
```math
 \prod_{j=3}^m\left(1+\frac2{j-1-\lambda_j}\right)
 <
 \prod_{j=3}^m\left(1+\frac4{j-2}\right).                           \tag{13}
```
Indeed the left product equals $\sum_{j=2}^m u_j$, and the right product equals $\sum_{j=2}^m b_j$. The critical sequence $\lambda_j=j/2$ yields equality in (10) at every step. When $j=3$, writing $\lambda_3=1+c$ gives $\Delta=1-2c$. The earlier [three-slab result](https://github.com/nazeeh111/yang-mills-existence-mass-gap/blob/f8976df85ff181aecdc71ece081fbb017328e839/paper/rotating-bridges.tex) obtains a sharper time exponent at this particular length under its hypotheses.

### 4.1. Proof of the update gap

Work on the periodic chain with $N>2m+2$. Let $P_i$ average just site $i$ conditioned on all others, $D_i=1-P_i$, $H=\sum_i D_i$. These updates refer to a sampler. Its $H$ is distinct from the physical Hamiltonian. At distance at least two the projections commute. Write $V_{t,j}$ for the orthogonal projection subtracting conditional expectation given everything except the sites strictly between $t,t+j$, and
```math
 A_j(f)=\sum_t\|V_{t,j} f\|^2,\qquad E=\langle f,Hf\rangle=A_2(f).
```
Within an interval of $j$ steps condition further on one interior site $l$. The sum, over choices of that site, of variances of the conditional predictions is at most $\lambda_j$ times the original variance. This is the adjoint form of (3). On each split the left and right open intervals are independent, so the remaining variance is at most the sum of their expected conditional variances with the opposite side also given. Integration and summation over starting sites yield
```math
             (j-1-\lambda_j) A_j(f)\le2\sum_{l=2}^{j-1} A_l(f).
```
Hence $A_j(f)\le u_j E$.

For the reverse comparison take $c_i=i(j-i)$ for $1\le i<j$, zero elsewhere, and $W_t=\sum_i c_i D_{t+i}f$. This lies in the range of $V_{t,j}$. Put $C_l=\sum_i c_i c_{i+l}$, $B_l=\sum_t \operatorname{Re}\langle D_tf,D_{t+l}f\rangle$, using cyclic indices. Then $B_l\ge0$ except possibly at the two neighboring offsets, by commutation of the corresponding projections. The nonnegative symmetric unimodal sequence $c$ has $C_l\le C_1$ for every nonzero cyclic offset. This follows by decomposing it into positive combinations of indicators of concentric intervals. Their intersection size is nonincreasing with shift up to the midpoint of the circle. Elementary sums give
```math
 \sum_i c_i=C_0-C_1=b_j,\qquad C_1=b_j(j^2-4)/5 .
```
It follows that
```math
 \sum_t\|W_t\|^2=\sum_l C_l B_l
 \le b_j E+C_1\|Hf\|^2,\qquad
 b_j E=\sum_t\langle V_{t,j}f,W_t\rangle .
```
Cauchy–Schwarz and the upper bound on $A_j$ give $H^2\ge\Delta H$ in quadratic forms, including the case $E=0$. At fixed finite cutoffs the exact kernel is the constants, because the density is strictly positive relative to product Haar and being independent of every site separately implies constancy by successive Haar integrations. The spectral theorem proves (11).

### 4.2. Going from update time to physical time

For even $N$ let $P_E,P_O$ be the products of the projections on the even and odd sites, respectively. Set $K=P_O P_E P_O$. On the complement of the kernel,
```math
                   \|K\|\le r_0=4/(4+\Delta).
```
Indeed apply first $P_O$ to $v$, then the even projections in sequence, ending at $w=P_E P_O v$. The odd gradients start at zero. During an even update a nonneighbor gradient cannot grow, while a neighboring gradient grows by at most the norm of the change of the vector. Each odd site has at most two even neighbors and vice versa. Squaring and summing gives
```math
 \Delta\|w\|^2\le \langle w,Hw\rangle
     \le4(\|P_O v\|^2-\|w\|^2).
```
This uses Pythagoras at each projection. On an odd circle use one remote site $z$ as a third color. On the remaining path use ordinary alternating colors. Set $U=P_E P_O P_z$ and $K=U^*U$. After its own update each gradient starts at zero and grows by at most the norms of subsequent changes at its at most two neighbors. Each change is counted by at most two gradients. The same argument gives $\|K\|_{\rm cen}\le 4/(4+\Delta)$ using the original periodic bound (11). For each fixed lag, take the circle large enough that $z$ is beyond the entire interval swept out by the test in the next paragraph. The extra $P_z$ factors then act as the identity there.

Replace each bounded slab mark by its conditional average on all the skeleton sites. The active support consists only of the skeleton sites inside the slab and the two immediately outside. Marks in disjoint such intervals factor conditionally. For two separated tests, the pairing is unchanged when applying successive parity projections to the second as long as their supports have not met. At each step omit projections outside the current support, by commutation within the color. The omitted step's complement on the first test is then zero, while the new support grows by at most one site. For lag $nd$ one can therefore apply a polynomial of degree $n/2-O_F(1)$ in $K$, normalized to one at one, since $K^k$ uses only $2k+1$ parity steps. On centered tests the Chebyshev polynomial on $[0,r_0]$ yields a bound $2\exp[-k\operatorname{arcosh}(2/r_0-1)]$. This proves (1) with (12). No assertion equating a sampler eigenvalue to a physical energy was needed.

For an interval of active sites, extend the index set by deterministic sites at its ends, with projections there equal to the identity. Sum the same inequalities over all integer starts with $V_{t,j}$ defined by the intersection with the active interval. There are only finitely many nonzero terms. For this separate interval assertion replace $\lambda_j$ by a nondecreasing envelope so the shorter bridges at the ends also satisfy the bound. Recompute (10) and (11) after the replacement and require strict gain for the new bounds. An improvement for the original list need not survive this operation. Conditional independence at a split through a deterministic site holds since at most one subinterval is active. The reverse estimate uses the zero-padded gradients and ordinary correlations of $c$. This proves (11) with kernel the functions of the frozen sites. In particular for one remote frozen slice use (9) on the temporal difference, proving the same rate for odd periods under this envelope condition. For even periods the periodic argument suffices.

### 4.3. An averaged version and its extra requirement

If only bounded tests are controlled, define the defect at given endpoints by the positive part of the supremum of
```math
 \operatorname{Var}_Y(\textstyle\sum_i u_i)-\lambda_j\sum_i\operatorname{Var}_Y(u_i)
```
over real one-site functions of modulus at most one. Suppose its actual bridge endpoint average vanishes in the two limits, at each length in the test. On any **fixed** active interval the following statement still follows. Every limiting spectral measure $\mu$ of $K$ at uniformly bounded real tests satisfies
```math
                  \operatorname{supp}((1-x)\mu)\subset[0,r_0].         \tag{14}
```
Use a nondecreasing envelope and the interval convention above, with strict gain and $\Delta,r_0$ computed for that envelope. In the adjoint variance inequality take the centered conditional predictions $u_i$ of the interval test of bound $M$. These predictions have modulus at most $2M$. If $s=\sum\|u_i\|^2$ and $v$ is the interval variance, then $s^2\le v(\lambda_j s+4M^2 e)$, where $e$ is the defect. Thus $s\le\lambda_j v+2M^2\sqrt e$. Integration yields the earlier recursion with vanishing additive errors. For a fixed test sequence take limits of the Gram entries of all words in the finitely many $P_i$ applied to that sequence, passing to a further diagonal subsequence. Each word preserves the sup norm bound, and finite linear combinations have a fixed bound. The limiting Gram space after quotient and completion carries the same projections and commutations. The inequalities for $H^2\ge\Delta H$ pass there, by Cauchy–Schwarz as before. The parity proof on the orthogonal complement of the kernel establishes (14). This argument permits a new kernel in the limit.

Equation (14) alone leaves open whether the new kernel contains physical time variations. Under the additional pressure, displacement and matching inputs in Sections 2, 3, 5 and 7 of [the earlier analysis](https://github.com/nazeeh111/yang-mills-existence-mass-gap/blob/f8976df85ff181aecdc71ece081fbb017328e839/paper/rotating-bridges.tex), (14) can replace its weighted support estimate. Its polynomial on $[0,4c^2]$ is then taken on $[0,r_0]$, giving the exponential rate (12) up to polynomial prefactors. Those additional inputs are not established here. In particular a mere average bounded-test condition cannot be used in the periodic uniform proof above. Section 5 exhibits the problem.

### 4.4. A sharp bridge calibration

Condition a scalar Gaussian random walk on the two endpoint values of a bridge of $j$ steps. The interior covariance in unit increment variance is $G_{ik}=\min(i,k)-ik/j$. Its correlation matrix $R$ has Perron eigenvector $(\sqrt{G_{ii}})_i$, because $\sum_k G_{ik}=jG_{ii}/2$. The full one-site quotient is exactly $j/2$. Indeed the centered normalized Hermite polynomials of degree $l\ge1$ have cross-Gram $(R_{ik}^l)$, by the exponential generating function. Other degrees are orthogonal and each such matrix is entrywise bounded by $R$. This gives equality for a deliberately gapless benchmark at every length in (10). The loss of strictness has a direct physical meaning in that model.

## 5. Almost deterministic bridges can conceal a gapless field

Here is an obstruction to inferring the physical gap from an averaged conditional covariance defect, however small, without further input on the sampled field. It has positive transfers, bounded tests of all the interior coordinates and the mesh-first periodic order of limits. It is an auxiliary spin system, with spatially independent time columns and growing single-site state spaces. The limiting field violates the relativistic cone and is not a Yang–Mills construction.

**Theorem 3.** There are four-dimensional periodic nearest-neighbor spin measures with positive definite time transfers, strictly positive local weights and coordinate reflection positivity, having both properties below.

* On every fixed finite list of physical bridge lengths, the average conditional variance of **any** interior test of modulus at most one given the two endpoint spatial slices tends to zero, uniformly in the test.
* A countable family of time-zero observations gives a translation-continuous Gaussian scaling limit with a simple vacuum, nonzero excitations at energies approaching zero and failure of the proposed raw inequality for every fixed triple $(s,h,r)$.

### 5.1. A finite graph and its trace

At fixed positive integer period $P$, let $m$ run over powers of two, $a=m^{-2}$, $N=P/a$, $r=N^{40}$, $D=2r$, $M=D^{\lfloor N/4\rfloor}$. In this section $r$ counts permutation generators. Take an odd integer $L$ nearest to $2\pi\sqrt2\,m^3$. At late cutoffs $L>2N$. On
```math
             \{1,\ldots,M\}\times\mathbb Z/L\mathbb Z
```
choose independent uniform permutations $\sigma_1,\ldots,\sigma_r$ of the first factor. A half-step $B$ chooses uniformly a generator label $i$ and sign $s=\pm1$, replacing $(x,y)$ by $(\sigma_i^s x,y+s)$. The matrix $B$ is symmetric stochastic. Use
```math
          T=(1-2\eta)B^2+\eta I+\eta\Pi,\qquad
          \eta=(ML)^{-3},                                        \tag{15}
```
where $\Pi$ averages uniformly. This transfer is positive definite and pointwise positive. Compared to the trace of $(B^2)^N$, all terms using an extra $I$ or $\Pi$ in the positive path mixture have total trace at most $2N\eta ML$. Since the stochastic transfer has eigenvalue one, such terms change normalized expectations of bounded path tests negligibly. A determinant or sign cancellation in the path law is unnecessary.

For the $B^2$ trace the $2N$ signs must balance. At fixed balanced sign string $s$, average over independent uniform generator indices and let $A_s$ be the mean number of fixed points of the resulting permutation word. Then
```math
     \operatorname{Tr} B^{2N}
       =L\,2^{-2N}\binom{2N}{N}\,\mathbb E_{s\ \mathrm{balanced}} A_s.     \tag{16}
```
Here the sign average in (16) is uniform. The path law reweights it by $A_s$. We verify that for suitable deterministic permutation choices this reweighting is negligible.

For a fixed string, the contribution $A_s^*$ from index lists with all entries different has expectation $1-O(N^2/r)$. Their products are uniform permutations, with first two fixed-point moments one and two. Two such lists are independent in their permutation evaluations when disjoint. By Cauchy–Schwarz and a union bound on shared indices, $\operatorname{Var}(A_s^*)\le C N^2/r$. For a word whose free reduction is nonempty, the expected fixed-point count is at most $C N^2$. Starting at a fixed vertex, expose the reduced path sequentially. Until it returns to a previously seen vertex, its next edge is fresh, since immediate inverses were cancelled. At most $2N$ images or preimages per permutation have been assigned, so the probability of such a collision is at most $4N^2/(M-2N)$. This proves the bound. The event of repeated indices has probability $O(N^2/r)$. Freely trivial words are covered by a noncrossing cancellation matching of the positions. There are at most $4^N$ such matchings and each costs $r^{-N}$ for equality constraints on indices. Its fixed-point count is $M$. Consequently, uniformly in the balanced signs,
```math
 \mathbb E_\sigma |A_s-1|\le C\left(\frac{N}{\sqrt r}+\frac{N^4}{r}
                                      +M(4/r)^N\right)=O(N^{-19}).       \tag{17}
```
The same bound controls the expected trace fraction before normalization from repeated-index paths.

### 5.2. Endpoint decoding

For a word with distinct indices and fixed initial vertex, condition on return to that vertex. The other $2N-1$ path vertices are independent uniform choices, since each permutation is used only once. With probability $1-O(N^2/M)$ they and the initial vertex are distinct. Conditional on this cycle each used permutation has one prescribed value and the rest is uniformly random subject to that prescription.

Take any segment of length $l\le N/8$ half-steps. Among paths following only the prescribed edges in either direction, the original path is the only walk of length $l$ between those two vertices. Its distance along the simple cycle is $l$. For a fixed alternative word that leaves those edges, the first fresh edge and the subsequent freshly exposed ones must at some point hit a cycle vertex or a previously visited off-cycle vertex to get back to the target. Without such a hit the newly exposed undirected edges form trees attached to the cycle. Returning along a tree simply wastes steps, incompatible with length $l$. The probability of a hit is at most $C N^2/(M-2N)$ by deferred exposure, including inverses. There are at most $D^{\lfloor N/8\rfloor}$ words of a given permitted length. Even after summing over all starts and lengths the expected trace contribution from these failures, divided by the reference factor in (16), is $O(N^4 D^{\lfloor N/8\rfloor}/(M-2N))$.

Average (17) over balanced signs and add the nonnegative repeated-index and decoding errors. There is a deterministic choice for each pair of regulators with their sum $O(N^{-19})$. The mean weight in (16) is then $1+O(N^{-19})$, so normalizing changes only the constant in the error. One can recover every half-step in a short segment from its base endpoints by searching for the unique word of its specified length. The signs then recover the circle labels from the starting label. On nonunique inputs choose an arbitrary output. This deterministic decoder fails with probability $O(N^{-19})$ under the periodic law, including the tiny mixture terms in (15).

Use identical copies independently at the $N^3$ spatial sites. The spatial transfer kernels of this model are positive semidefinite products with no coupling across the cut. Time reflection positivity follows from (15). With probability $1-O(N^{-16})$ all columns decode. Every fixed physical bridge has length below $P/16$ for sufficiently large $P$, and hence is in the permitted range after taking the stated sequence of limits. For every bounded interior test the optimal conditional mean has squared prediction error no larger than the decoder's, at most four times the failure probability for tests of modulus one. Even the expectation of the conditional supremum has this bound, since the conditional probability of decoder failure bounds the conditional variance simultaneously for all those tests. The same proof covers endpoint-dependent choices of tests.

### 5.3. A gapless observation with a simple vacuum

For each positive dyadic rational $k$ use the circle character
```math
                 \exp(2\pi i\, m^2 k y/L).
```
The frequency is an integer for sufficiently large $m$. Use its real and imaginary parts multiplied by $\sqrt2$. The initial circle label is uniform and independent of the signs for the ordinary trace. Thus different positive frequencies have vanishing cross covariance at late cutoffs. By (17) the signs on each column have law within $O(N^{-19})$ in total variation of the simple symmetric walk conditioned to have total increment zero, up to the negligible terms in (15). At fixed $0<t<P$, the increment over $2t/a$ half-steps, divided by $\sqrt2\,m$, converges to a centered normal of variance $t(1-t/P)$. Indeed its exact law at increment $2u-2t/a$ is
```math
 \binom{2t/a}{u}\binom{2N-2t/a}{N-u}\big/\binom{2N}N .
```
Stirling expansion for $|u-t/a|\le C m$ gives the Gaussian Riemann sum, and the hypergeometric variance bounds the omitted tail by $O(C^{-2})$. Mesh rounding gives the same limit. The character covariance therefore tends to $\exp[-k^2 t(1-t/P)/2]$.

For a smooth compactly supported spatial test $f$, take $a^{3/2}\sum_x f(x)Y_x$ with $Y_x$ the respective column variable at site $x$. The columns are independent and centered, and the largest single summand goes to zero. The multivariate central limit theorem for any fixed list of times and tests gives Gaussian limits. After $P\to\infty$ each component has covariance
```math
                 \langle f,g\rangle_{L^2(\mathbb R^3)}
                         e^{-k^2 |t-s|/2} .                           \tag{18}
```
Components are independent. Realizing (18) by independent Gaussian Ornstein–Uhlenbeck coordinates on an orthonormal spatial basis gives a stationary Markov field. Hermite products have transfer energies equal to the sum of occupied rates, with multiplicity. They are total in the Gaussian time-zero space. Reflection conditional expectation onto that space gives the reconstructed Hilbert space, since time-zero polynomials are approached by positive-time translations. Thus constants are the only zero-energy vectors and the nonzero thresholds accumulate at zero. For any $s,h>0$, $0<r<1$, choose $k$ with $r<e^{-hk^2/2}<1$. The quadratic form for its one-particle vector is strictly negative. Bounded truncations also witness the failure by continuity.

The obstructing short-period pressure is explicit. For $l\le N/16$ full steps, following each generator by its inverse contributes at least $ML D^{-l}$ to $\operatorname{Tr}B^{2l}$. The $(1-2\eta)^l$ factor does not change the divergence in its logarithm at fixed $P$, while (16) grows only polynomially. Each spatial column contributes independently. This example explains why conditional predictability can be caused by a long record of the time path. The record is invisible to the chosen observations but is encoded in the conditioned endpoints.

### 5.4. Matching finite observations

For any finite prescribed set of temporal separations including zero, one scalar Gaussian combination of (18) can be matched exactly there by a gapped scalar combination. For $J$ distinct separations use $J$ distinct positive rates $q_i=k_i^2/2$, assign positive weights and form the covariance sum. The evaluation matrix $(e^{-t_j q_i})$ is invertible. A nontrivial linear combination of $J$ exponentials has at most $J-1$ distinct real zeros, by division by the slowest exponential, differentiation and Rolle's theorem inductively. Add a summable positive tail of other dyadic rates decreasing to zero, and subtract its values at the given separations by adjusting the original weights with that inverse matrix. A sufficiently small nonzero tail preserves all initial weights. The fields agree on the complete Gaussian laws of the observed times and arbitrary spatial tests. Their spectral conclusions differ. Here and throughout Section 5 the spatial dispersion is flat, so spatial momentum is unrestricted at fixed energy. This comparison does not supply an admissible alternative Yang–Mills theory.

## 6. Physical attachment and the unresolved step

Equations (1) and (2) were deduced for bounded local marks under the indicated sufficient conditions. A renormalized point insertion can have diverging ordinary variance. One must still connect its separated reflected pairings to these bounded marks. A sufficient attachment, stated in terms of the data actually used, is as follows.

1. Use the same extracted Wilson couplings, entire marked words, limiting phase decomposition and reconstruction. On a compact phase space with full-support probability $\pi$, let $H_\chi\ge0$ be the physical generator, and let a common determining list supply dense physical vectors $v_{\chi,F}$ in each relevant phase. Alternatively it suffices to use a dense list in a larger reflection space containing an isometrically embedded physical space with the same heat pairings.
2. Require continuity in $\chi$ of the individual heat pairings at every tested grid lag, including the norm. The $\pi$-average of each finite list must be obtainable as an entrywise limit of reflected local-mark pairings as in (2). Use the same approximant for all entries of a finite list. Bounded approximants may depend on the list and accuracy. One possible route uses clipping after conditional localization, with uniform tail and separation errors and forward block draws independent across disjoint enlarged supports. The necessary data are made explicit in [Section 7 of the earlier study](https://github.com/nazeeh111/yang-mills-existence-mass-gap/blob/f8976df85ff181aecdc71ece081fbb017328e839/paper/rotating-bridges.tex). This note does not assert those hypotheses from the source files.
3. Apply (2) and approximate square roots of nonnegative continuous functions supported in $(r,1)$ by polynomials. The continuous phase integrand is nonpositive and its average nonnegative, so full support forces it to vanish at every phase. Exhaust the open interval. Density gives the spectral exclusion $\mathbf 1_{(0,m_0)}(H_\chi)=0$. Polynomial uniqueness on $[0,1]$ transfers this conclusion through the alternative isometry. Consequently all raw finite matrices satisfy the requested inequality at every $s,h>0$ with $r=e^{-m_0 h}$, since the scalar multiplier is nonnegative on the remaining spectrum.
4. A simple vacuum and nontrivial complement are independent requirements. If established in the same reconstruction they imply finite first positive threshold, since the increasing spectral windows $[1/j,j]$ exhaust the nonzero complement. The vacuum claim does not follow from a polynomial that kills every vector of zero energy.

For the actual tuned Wilson trajectory neither (5) nor the strict test in (10) has been proved here. In (5) the unresolved term is the integrated largest conditional covariance of single blocks in the intermediate observation range, with its excess charged as in (4). In (10) it is the strict gain relative to the Brownian bridge across the indicated finite list of physical lengths for entire spatial slices. A fixed small set of test functions gives a lower bound on these suprema. The needed bounds go in the opposite direction. Uniformity in the regulators is essential for each group separately. No universal value across groups is required by [Jaffe and Witten, pp. 5–7](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6).

## 7. Paired time intervals with a hidden observation clock

A random displacement can be introduced without changing the partition function. Its size must be chosen with care. The extra record of time between two large spatial slices can itself produce Brownian bridge correlations. Here the clock width shrinks with physical volume. A test at a logarithmically growing lag absorbs the resulting large derivative. This gives a version of the averaged three-step test with an explicit defect rate and no separate pressure bound.

### 7.1. Observable and test

Let $d>0$ be fixed, $D=d/a$ integral, $L=P/d$. In this section $D,L$ have these meanings. Fix $\alpha,\eta>0$, $0<c<1/2$, and define
```math
 g=-\log(2c),\qquad A=(\alpha+\eta)/g,\qquad
 n=\lceil A\log L\rceil,\qquad
 \sigma=d L^{-\alpha},\qquad M=\lfloor\sigma/a\rfloor.                 \tag{19}
```
Use late periods and meshes so that $1\le M<D/3$. Give the integer length $l$ probability
```math
 \nu_l=\frac{(M+1-|l-D|)^2}{\sum_{j=-M}^{M}(M+1-|j|)^2}
        \mathbf 1_{|l-D|\le M}.
```
Start two arms on the same Wilson time circle, at layers zero and $\lfloor P/(2a)\rfloor$. At each step draw an independent length $l$ with law $\nu$. Read the next spatial slice of the first arm $l$ layers forward and that of the second arm $2D-l$ layers backward. Write $Z_i$ for the pair of slices after step $i$, beginning at $Z_0$. The values of the lengths are **not** in $Z_i$. The inner and outer complementary arcs have deterministic lengths for any fixed number of steps because each pair of increments sums to $2D$. All the starts and steps below fit for sufficiently large periods. The joint law has the product of the pair kernels
```math
            K=\sum_l\nu_l T^l\otimes T^{2D-l}                       \tag{20}
```
with an ordinary transfer kernel connecting the two coordinates at each of the two ends. This uses symmetry of the original transfer. Expanding (20) and composing the kernels around the circle gives the same trace $Z$ for each clock list separately.

For the bridge from $Z_i$ to $Z_{i+3}$, condition on its endpoints. Write $e_i$ for the supremum over real tests of modulus at most one on $Z_{i+1}$ and $Z_{i+2}$ of
```math
                    (|\operatorname{Cov}(u,v)|-c\,\sigma_u\sigma_v)_+ .  \tag{21}
```
The conditional law has density $K(x,u')K(u',v')K(v',y)/K^3(x,y)$ in the interior slice pairs given $x,y$. The standard deviations and covariance in (21) use this law. Expectations of $e_i$ use the observed endpoints in the unmodified periodic measure, with the clocks integrated. Tests can be selected separately at each pair of endpoints.

**Theorem 4.** Suppose that for every fixed integer $B>0$
```math
     \limsup_{a\downarrow0}\ \max_{0\le i\le 2n+B}\mathbb E e_i
                      \le C_B L^{-2(\alpha+\eta)}                    \tag{22}
```
at all sufficiently large periods in the given extraction. Then all the bounded marks of Section 1 satisfy (2) with
```math
                    m_0=\frac{g\,\eta}{(\alpha+\eta)d}.                 \tag{23}
```
With the attachment of Section 6 this suffices for the requested raw matrix bound. The hypothesis concerns two consecutive observations in conditional time bridges. It is open for the tuned Wilson theory. Section 7.5 checks that (22) is neither automatic from small bridge variances at deterministic times nor forbidden for a growing gapped product.

### 7.2. A bounded cost for displacing sites

Take an interval $I$ of internal pair sites. Shift its two observation times at every site forward by one physical mesh step. For a function $F$ of the observed pairs write $\mathcal L_I(F)$ for the change of expectation divided by $a$, keeping the function of the listed values unchanged. If $s_i$ is the indicator of the shifted sites, the new pair kernels use $\nu_{l-(s_{i+1}-s_i)}$ instead of $\nu_l$. Only the two crossing bonds change. In particular with $P_i$ denoting the original one-site conditional expectation, $D_i=1-P_i$, we have
```math
              \mathcal L_I(P_i F)=\mathcal L_I(F)
                  \quad\text{when }i\text{ is strictly inside }I.      \tag{24}
```

The complementary bound is
```math
 |\mathcal L_I(F)|\le\frac{C}{\sigma}\sum_{i\in I}\|D_iF\|_2
                     + C |I| a^2\sigma^{-3}\|F\|_\infty.               \tag{25}
```
Shift the sites successively from left to right. A single move has zero effect on any function omitting the site. Indeed composing the two neighboring pair kernels integrates this site and only the sum of their two length shifts matters. Subtract $P_iF$ at that move. In the original joint experiment of lengths and slices, the new weights on the common support are a product of at most three ratios $\nu_{l\pm1}/\nu_l$, bounded by four individually. Also
```math
 \sum_{\nu_l>0}\frac{|\nu_{l\pm1}-\nu_l|^2}{\nu_l}\le C/M^2
```
by the difference of consecutive squares. The difference of the two products at a move has $L^2$ norm at most $C/M$. Only the edge of the support can be missed, with probability at most $C/M^3$ for either experiment by the trace identity for every length list. Apply Cauchy–Schwarz on the common support and the sup norm on the remainder. Division by $a$ proves (25). These constants are independent of the size of each spatial slice. The choice of opposite orientations in (20) avoids reweighting by a partition function for a different circumference.

### 7.3. Passing the displacement through a long interval

The local projection calculation below is the three-step argument of [Section 4 of the earlier work](https://github.com/nazeeh111/yang-mills-existence-mass-gap/blob/f8976df85ff181aecdc71ece081fbb017328e839/paper/rotating-bridges.tex), applied to the paired kernel. Include all starts needed for the interval and put $\varepsilon=\max_i\mathbb E e_i$, $q_i(f)=\|D_i f\|_2$. For a real bounded test and adjacent sites $i,j$,
```math
          q_i(P_j f)\le q_i(f)+c q_j(f)
                          +\sqrt{2\varepsilon}\|f\|_\infty/c .           \tag{26}
```
Condition on the pair complement and center $u=P_jf$ there to obtain $U$. Put $V=P_iU$, $a'=\|U\|_2$, $b'=\|V\|_2$ in this conditional space. The covariance of $u,P_i u$ is $(b')^2$, giving $(b')^2\le c^2(a')^2+2e\|f\|_\infty^2$ by (21), with $e$ the endpoint defect. Projection of $V$ onto $U$ shows
```math
 \|D_j P_i u\|_2^2\le (b')^2-(b')^4/(a')^2
               \le c^2((a')^2-(b')^2)+2e\|f\|_\infty^2 .
```
Use zero when $a'=0$. Integrate this inequality. For $x=q_i(u)$ the identity $x^2=\langle D_i u,f-D_j f\rangle$ now gives
```math
 x^2\le x q_i(f)+(cx+\sqrt{2\varepsilon}\|f\|_\infty)q_j(f).
```
Divide by $x$ if $x\ge c q_j(f)$ and $x>0$, otherwise the claim already holds.

Let a mark $F_0$ of modulus at most one fit inside a slab of some fixed width. Choose a fixed number $b$ of clock intervals whose *minimum* total length exceeds this width. Relabel $Z_b$ by index zero, so there are $b$ intervals before it. Put the reflected mark ending at this index on the first arm, and the second mark beginning at index $k$ on that arm. Their relative lag is the random sum $S_k=a\sum_{j=1}^k l_j$ of the $k$ intervening physical lengths, where $l_j$ denotes the corresponding draw. Take $k=n$ or $n+4$, use $b$ more intervals for the second mark and continue through index $2k+b$.

Condition the product on the pair sites, calling the result $F$. Its dependence on the active sites $I=\{1,\ldots,2k+b-1\}$ is confined to $J=\{k,\ldots,k+b\}$. Given the pair sites, the internal length choices and link integrations on the separate bonds factor. For a mark spanning several bonds only the sites in that group are needed. Shifting the whole active interval leaves the relative kernels for both marked groups unchanged. The second mark moves one mesh step, while the first stays fixed. Thus with the original deterministic lag reading $C(t)=\mathbb E[(\Theta F_0)\tau_tF_0]$,
```math
         \mathcal L_I(F)=\mathbb E_\nu\frac{C(S_k+a)-C(S_k)}a .        \tag{27}
```
This identity concerns the raw periodic correlations.

Apply alternating products of all even and all odd projections in $I$. One parity step enlarges dependence by at most one site within $I$. For the first $k-2$ steps the value in (27) is unchanged by (24), since projections outside the current dependence can be omitted. After the first step the updated gradients vanish and the sum of all gradients in $I$ is at most $|I|\|F\|_\infty$. At each further step the updated gradients vanish again. By (26) the new sum is at most $2c$ times its previous value plus $2|I|\sqrt{2\varepsilon}\|F\|_\infty/c$. Within one parity the projections commute and do not enlarge the pending gradients of that parity. Use real and imaginary parts separately. Apply (25) to the final test, whose sup norm is at most the initial bound. We obtain
```math
 \left|\mathbb E_\nu\frac{C(S_k+a)-C(S_k)}a\right|
 \le C_c |I|\left(\frac{(2c)^{k-3}+\sqrt\varepsilon}{\sigma}
                                      +\frac{a^2}{\sigma^3}\right).      \tag{28}
```

### 7.4. A large lag controls a fixed spectral interval

At finite cutoff, $C(t)$ is a nonnegative sum of real exponentials in $t$ on the available lags, as follows from the reflected trace. Equivalently its forward difference quotients on the mesh are nondecreasing. For large $L$, $(n+4)\sigma<d$. All random lags for $k=n$ are then below $(n+1)d$, and all those for $k=n+4$ are above $(n+3)d$. The two averages in (28) bound the deterministic forward quotients between those lags from below and above. By summation and (19), (22),
```math
 0\le\limsup_{a\to0}
 \left[C((n+1)d)-2C((n+2)d)+C((n+3)d)\right]
                     \le C_{F_0,c,B}(1+n)L^{-\eta}.                     \tag{29}
```
At fixed period the mesh disappears before either $n$ or $\sigma$ changes. This step uses no differentiability at noninteger numbers of mesh intervals.

In the same finite trace write $C(jd)=\int x^j\,d\mu_{P,a}(x)$ at available lags, with $x$ the ratio of two eigenvalues of $T^{d/a}$. A positive-time collar on the mark removes null-space terms. The bracket in (29) integrates $x^{n+1}(1-x)^2$. There is no cancellation even for $x>1$. For any fixed $e^{-\eta/A}<u<v<1$, the mass of $[u,v]$ is therefore bounded, after the inner upper limit, by
```math
                  \frac{C(1+n)L^{-\eta}}{u^{n+1}(1-v)^2}\to0.
```
This follows because $\eta+A\log u>0$. Along any diagonal realizing the desired iterated limits of all fixed moments one can impose (29) at each period as well, with error smaller than $L^{-\eta}$. The measures are tight by their first moments, all fixed powers are uniformly integrable along the late sequence by the next moments, and every limiting measure is supported on $[0,1]$ by boundedness of all the moments. Open subintervals of $(e^{-\eta/A},1)$ have zero mass by the preceding bound. This proves (2) with (23). No assertion was made that the continuum correlation at a moving lag is the limit of a fixed-lag formula.

### 7.5. Two tests of the hidden clock

**A gapped product passes.** At each time take $\lfloor L^3\rfloor$ independent spins with one-spin transfer $R_t(x,y)=(1+xy e^{-\theta t})/2$, $x,y\in\{-1,1\}$, $\theta>0$. For deterministic spacing $d$ a two-interior-site conditional bridge has maximal correlation $c_0=u/(1+u^2)<1/2$, $u=e^{-\theta d}$, at every pair of endpoints. This follows by the two-by-two table, or the linear regression onto one neighbor with the other fixed. The product in both arms has the same centered norm by the tensor product decomposition into constants and their orthogonal complements. The derivative of each log entry of $R_t$ is uniformly bounded for $d/2\le t\le 3d/2$. Consequently the ratio of paired kernels with jitter to those without it is between $e^{-C L^3\sigma}$ and $e^{C L^3\sigma}$, uniformly in all entries. The same assertion with a new constant holds for conditional bridge densities. Variance comparison in (3) bounds their two-site quotient by $e^{C' L^3\sigma}(1+c_0)$. For $\alpha>3$ and $c_0<c<1/2$ this is eventually less than $1+c$. The two-site quotient is one plus maximal correlation, by rescaling the two functions. Thus (21) vanishes even before averaging. This rules out a clock obstruction forced solely by the number of degrees of freedom growing proportionally to spatial volume.

**The recording model fails.** In Section 5 the graph distance along the first arm decodes the actual successive lengths in the short bridge, because with high probability the sampled trajectory is a geodesic. The same union bound there excludes all shorter alternative words as well. Given the starting endpoint and either interior site one can infer the elapsed number of full steps by halving the base graph distance, with failure probability vanishing after averaging. Normalize and clip to $[-1,1]$ to read
```math
     U=(l_1-D)/(2M),\qquad V=(l_1+l_2-2D)/(2M).
```
Both tests are permitted in (21). Up to vanishing error it suffices to use the true variables. Indeed the mean squared differences are bounded by four times the failure probability, which controls conditional covariances and standard deviations in mean by Cauchy–Schwarz.

Given the two pair endpoints and the total length $S=l_1+l_2+l_3$ on the first arm, the three draws have their independent original law conditioned only on the sum. This follows by composing (20) at the fixed lengths. They are exchangeable, with pairwise covariance minus one half the individual variance. At the endpoints, let $v$ be the conditional mean of this individual variance divided by $4M^2$, and $w$ the conditional variance of $(S-3D)/(6M)$. The covariance of $U,V$ is $v/2+2w$ and their variances are $v+w,v+4w$, respectively. The correlation is at least one half whenever the variance is nonzero. Also $\mathbb E v=\operatorname{Var}(l_1)/(6M^2)\to1/60$ by the triangular-square weight in (19). The limiting mean excess is at least $(1/2-c)/60$. This remains true even with positive jitter width shrinking as any fixed power of the period because the mesh is removed first. The added clock detects the failure that deterministic averaged bridges missed.

## 8. Reproduction and scope

Run `python3 -B checks/slab.py` from the transfer directory. The finite checks use the Python standard library. They cover the quadratic weights and Brownian equality through length 100, exact conditional variance on all 64 masks of a two-plaquette binary gauge field with one fixed edge, the saturated update gap on eight-spin rings, a finite permutation trace by two counts, and a pair of positive spectral measures with identical moments at 0, 1 and 2. Those measures give zero and a strictly negative value for a higher-degree raw test. The finite permutation example checks the counting formula and decoder logic, without claiming the large-size estimates from a small simulation.

The numerical Wilson comparison uses one spatial square ring in two dimensions with gauge group $SU(2)$, temporal coupling $\beta$ and no spatial plaquettes. The gauge-invariant space is the space of class functions of the ring holonomy. In the character basis, normalized convolution on each edge has multiplier $I_{j+1}(\beta)/I_1(\beta)$ for highest weight $j\ge0$ by integration of $\sin((j+1)\theta)/\sin\theta$ against the angle density proportional to $e^{\beta\cos\theta}\sin^2\theta$. The ring gives its fourth power. Multiplication by the fundamental character shifts the index up and down by one, dropping the negative index. The script evaluates the resulting periodic trace at 40 steps, checking convexity and the stationary raw polynomial on this genuine reduced Wilson input. The truncated numerical series is a diagnostic. Further exact checks cover the displacement and projection identities in Section 7, the distinction in Section 9.3, and the root lattice in Section 10. The calculations verify the 20, 110 and 340 offsets and enclose the first two Gaussian thresholds by rational iteration with the Collatz–Wielandt bounds. To check the arithmetic room in (33), the embedded coordinate cube of half-width $l=\lfloor R/4\rfloor$ gives the trial lower bound $\rho\ge(8q+12q^2)/20$, $q=\cos(\pi/(2l+2))$, by a product first Dirichlet sine. Eight root displacements act on one cube coordinate and twelve on two. Neither these checks nor the analytic comparison models establish (5), (10) with strict gain, or (22) on the intended four-dimensional family.

## 9. A four-step bridge can pass when the three-step test fails

The pressure-free tests in this section integrate over more time slices before taking an operator norm. They apply to the original deterministic skeleton of Section 4 on even circles of at least six steps. No random observation times are used. In particular the conditional laws below are exact four-step Wilson bridges of fixed physical length. As everywhere here, a common bound along the extraction and attachment to the physical fields are required for a continuum conclusion.

### 9.1. Test of the middle slice against both neighbors

Condition on the two endpoints of a bridge of four steps. Denote the interior variables, in order, by $U,X,V$. The numbers used below are maximal correlations in this conditional probability law, namely the norms of conditional expectations on the centered subspaces. Let $R$ be a uniform upper bound on the maximal correlation of $X$ with the *joint* pair $(U,V)$.

**Theorem 5.** If $0<R<1/\sqrt2$, the limiting reflected observations satisfy (2) with
```math
                         m_0=d^{-1}\operatorname{arcosh}(1/(\sqrt2 R)).
                                                                    \tag{30}
```
The Brownian bridge attains the threshold. Its middle value has conditional variance one at fixed endpoints and variance one half after specifying both neighbors. The conditional mean is linear, and Hermite expansion as in Section 4.4 shows the same maximal correlation for all tests.

For the proof let $P_E,P_O$ be the two parity updates, and start with $P_O f=f$. Fix an odd site $i$ and its two even neighbors $j,k$. Put $g=\prod_{l\in E\setminus\{j,k\}}P_l f$. Since those sites are nonneighbors of $i$, $P_i g=g$. Conditional on the exterior of the three sites, $g$ is a function of $(U,V)$. Write $P=P_jP_k$ for projection onto functions of $X$, and $Q=P_i$ for projection onto functions of $(U,V)$. The centered operator $QPQ$ has spectrum in $[0,R^2]$. Constants are fixed by both projections. Therefore
```math
 \|(1-Q)Pg\|^2
   =\langle g,(QPQ-(QPQ)^2)g\rangle
   \le R^2\|(1-P)g\|^2 .
```
After integration the right side is at most $R^2(\|D_j f\|^2+\|D_k f\|^2)$, by commutation on even sites. Sum over $i$. One parity step takes total squared gradients to at most $2R^2$ times their old value. The same proof interchanges the parities.

For clarity, suppose a parity step has this squared-gradient factor $r<1$, and again write $K=P_O P_E P_O$. On $v=P_O f$ one obtains
```math
 \int(1-x)x^{2l}\,d\mu_v(x)
     =\|(1-P_E) K^l v\|^2
     \le r^{2l}\sum_i\|D_i v\|^2 .
```
At fixed finite volume the sum is finite. Let $l\to\infty$ to exclude $(r,1)$ from the support on the range of $P_O$. The exact unit eigenspace is the constants by strict positivity, using equality through each projection. The rest of the space in the kernel of $P_O$ contributes only at zero. The polynomial argument of Section 4.2 now gives the time rate $d^{-1}\operatorname{arcosh}(1/\sqrt r)$. This proves (30).

### 9.2. A one-sided average with no exceptional pair excluded

There is a second sufficient condition. In the same four-step bridge write $\rho_U(v)$ for the maximal correlation of $X,U$ given $V=v$, and $\rho_V(u)$ for that of $X,V$ given $U=u$. Suppose, for both directions and uniformly in the two outer endpoints,
```math
 \mathbb E[\rho_U(V)^2\mid X]\le c^2,\qquad
 \mathbb E[\rho_V(U)^2\mid X]\le c^2.                             \tag{31}
```
The conditioning in (31) only needs the true two-step kernel between $X$ and one outer endpoint. Values of the three-step correlation close to one are allowed on a small part of this conditional law.

**Theorem 6.** Under (31), one parity step has squared-gradient factor at most $4c^2+1/2$. Thus $c<1/\sqrt8$ suffices for the conclusion above with $r=4c^2+1/2$.

For the proof keep the notation of Section 9.1. The exact conditional version of (26), without replacing the local coefficient by a constant, yields
```math
    \|D_i P_j h\|\le \|D_i h\|+\|\rho_U(V)D_j h\|.
```
Indeed apply the zero-error inequality conditionally on the pair exterior and take the norm in that exterior. With $h=P_k g$ the second term is at most $c\|D_jP_k g\|$ by (31), since $D_jP_k g$ is independent of the coordinate $V$ as a function and the two neighbors are conditionally independent given $X$ and the exterior. For the first term, use the reverse orientation and $D_i g=0$, obtaining
```math
 \|D_iP_k g\|\le\|\rho_V(U)D_k g\|
             \le c\|P_jD_k g\|+\|D_jD_k g\| .
```
The latter decomposition separates a one-site term and a two-site term of the commuting even projections.

For each subset $S$ of the even sites let $f_S$ be the component obtained by applying $D_l$ at the sites of $S$ and $P_l$ at the other even sites. These components are orthogonal. With $a_j=\|f_{\{j\}}\|$, $b_{jk}=\|f_{\{j,k\}}\|$, the last estimates give
```math
 \|D_i P_E f\|\le c(a_j+a_k)+b_{jk}.
```
Each even site has two odd neighbors, and each of the unordered pairs used here occurs at most once. Put $A=\sum_j a_j^2$, $B=\sum_{j<k} b_{jk}^2$. Then
```math
 \sum_i \|D_iP_E f\|^2
   \le(2c\sqrt A+\sqrt B)^2
   \le(4c^2+1/2)(A+2B)
   \le(4c^2+1/2)\sum_i\|D_i f\|^2.
```
Truncation extends the conditional gradient arguments to square-integrable tests. This proves Theorem 6.

### 9.3. A strict distinction on a positive transfer

Take the two-state symmetric transfer
```math
 T=\begin{pmatrix}1&4t/5\\4t/5&t\end{pmatrix},\qquad t=1/100.
```
It is positive definite and pointwise positive. With both endpoints one, the three-step interior probability table is proportional to
```math
 \begin{pmatrix}16t^2/25&16t^3/25\\16t^3/25&t^3\end{pmatrix}.
```
Its maximal correlation exceeds $1/2$, since for two binary variables it is the absolute value of the ordinary correlation. Nevertheless the squared middle-versus-pair correlation in the four-step bridge is below $1/4$ for every endpoint pair. One can compute it without any diagonalization, as $\operatorname{Var}(\mathbb E[X\mid U,V])/\operatorname{Var}X$, since the centered middle space is one-dimensional. The reproduction script checks the exact rational inequalities and the uniform bound in (30). This example shows that testing the two neighbors jointly can genuinely change the decision. The required four-step Wilson norm at large inverse coupling remains unknown.

### 9.4. Averaging the four-step test with the hidden clock

Theorems 4 and 5 can be combined with a quantitative bound in place of the supremum in Section 9.1. Use the paired sites of (20) and the quantities in (19), now with $g=-\log(\sqrt2 R)$ and $0<R<1/\sqrt2$. In (21) take a four-step bridge. Its two tests now read the middle paired site and the joint pair of neighboring paired sites, respectively, and the coefficient is $R$. Under (22) for this defect, (23) still follows with this new $g$.

To see this, use the notation $P,Q$ of Section 9.1. For the real test $h=Qh$ obtained by the other even projections, center within the conditional bridge. Write $a',b'$ for the conditional norms of the centered test and its central-site prediction $Ph$ after centering. With $e$ the conditional defect we have
```math
 (b')^2\le R a'b'+e\|h\|_\infty^2
         \le ((b')^2+R^2(a')^2)/2+e\|h\|_\infty^2.
```
As in (26), projection back onto the centered original vector yields
```math
 \|(1-Q)Ph\|^2
   \le (b')^2-(b')^4/(a')^2
   \le R^2((a')^2-(b')^2)+2e\|h\|_\infty^2,
```
with zero used for the first quotient expression at $a'=0$. Thus after integration the new sum of squared gradients is bounded by $2R^2$ times the old sum plus $2|I|\varepsilon$ for a test bounded by one. Apply this after the first parity projection in Section 7.3, which kills that parity of gradients. Use only $k-4$ total steps, for sufficiently large $k$, so every site with an affected gradient has both neighbors and both outer endpoints available. All other active gradients are zero by support. The sum of gradient norms is at most the square root of $|I|$ times the square root of their squared sum. This recovers (28) with $(\sqrt2R)^{k-5}$ in place of $(2c)^{k-3}$, with a changed constant. Section 7.4 applies unchanged.

The clock does not erase the distinction in Section 9.3. A fixed strictly positive two-state transfer with positive eigenvalues, divided by its Perron eigenvalue and transformed by its positive right eigenvector, is a reversible Markov matrix. Its real positive fractional powers have entries of the form $\pi(y)+u^t(\mathbf1_{x=y}-\pi(y))$, $0<u<1$. Thus it embeds at physical step one in a transfer family with bounded log derivatives for durations near one. Boundary conditioning cancels the eigenvector ratios. Independent copies of the example in Section 9.3, with the number of copies growing as $L^3$ and $\alpha>3$, pass the averaged four-step test by the uniform likelihood comparison of Section 7.5. In contrast, for three steps the endpoints equal to one in a specified copy of the first arm have probability bounded away from zero in large periods. The stationary probability of that pair is strictly positive, and the jitter goes to zero. At those endpoints the two single-coordinate indicators have a strictly positive excess at any $c<1/2$, uniformly for small perturbations. Thus even the averaged three-step condition fails for this gapped comparison.

## 10. A finite physical patch and the geometry of the four outgoing links

The preceding exact time bridges still include entire spatial slices. Here the conditional test concerns a bounded region of space and time. A useful feature is that the four positive links based at a site have a different interaction graph from arbitrary links sharing a vertex. The graph is the root lattice $A_4$, allowing a threshold attained exactly by a massless Gaussian. We use a *weighted* local squared-generator comparison. The related [finite-size investigation](finite.md) gives other tests, including an unweighted core criterion with movable exterior boundaries. The estimates below concern different local forms. The proof is included to make all constants and changes of conditioning explicit.

### 10.1. Patch and compression of distant defects

Partition the torus into congruent four-dimensional blocks of physical side $b=ka$ for an integer $k\ge1$. Assign each positive link to the block of its base point. Use block coordinates $x\in\mathbb Z^4$, embedded as
```math
 y=(-\textstyle\sum_{i=1}^4 x_i,x_1,x_2,x_3,x_4)
       \in\mathcal A=\{y\in\mathbb Z^5:\textstyle\sum_i y_i=0\}.
```
Two distinct blocks meeting a common plaquette differ by a root $e_i-e_j$, $0\le i\ne j\le4$. Indeed the four base points of the positive links of a face are its lower vertex, twice, and its two single-coordinate neighbors. Crossing a block boundary increments the corresponding coordinate by one. The root graph has degree 20 and graph distance $s(y)=\sum_i|y_i|/2$ from zero, by moving a unit between a positive and a negative entry.

Choose $r=0$ or $1$. An update at $i$ averages all links assigned to blocks of root distance at most $r$ from $i$, with all other links fixed. Denote the conditional projection by $P_i$ and set $D_i=1-P_i$. In the second version the regions overlap. The projections commute at distances exceeding $s_0=2r+1$, since there are then no cross plaquettes and the regions are disjoint. Define
```math
 z=\#\{v:1\le s(v)\le s_0\},\qquad
 B=1+\sum_{1\le s(v)\le s_0}(s(v)^2-1).
```
For $r=0$ these are $20,1$. For $r=1$ they are $470,3051$, as the first three shells have sizes $20,110,340$.

For $R>2s_0$ use the patch $\Lambda_R=\{y\in\mathcal A:\max_j |y_j|\le R\}$. Assume the torus periods in block units exceed $4R+4s_0+4$, so all local offsets have unambiguous representatives. Let $W$ be the positive Perron vector of the induced root adjacency on this patch, with $\sum_i W_i^2=1$, extended by zero. Write
```math
 \rho=\lambda_{\max}(\text{induced adjacency})/20,\qquad
 \theta=1-\rho,\qquad H=\sum_i D_i .
```
The patch is connected by the same unit transfers and has nonempty boundary. Thus $0<\rho<1$.

Let $\mathcal B_j$ be a bad event at the region updated by $j$, specified locally, with $P_j\mathbf1_{\mathcal B_j}\le\epsilon$ for every exterior. At a translated patch $\Lambda=t+\Lambda_R$ and site $i\in\Lambda$ let $G_{t,i}$ be the event that none of the sites $j\in\Lambda$ with $\max_l |i_l-j_l|\ge R/2$ is bad. These differences use the local five-coordinate embedding.

**Theorem 7.** Freeze the exterior of the union of the update regions in the patch. Require, at each translate and almost every such exterior, the following inequality in its true conditional measure for every square-integrable test $f$:
```math
 \left\|\sum_{i\in\Lambda} W_{i-t} D_i f\right\|^2
        \ge \Gamma\sum_{i\in\Lambda} W_{i-t}^2
                              \mathbb E[\mathbf1_{G_{t,i}}|D_i f|^2].     \tag{32}
```
The events use only those regions together with their specified exterior. Assume
```math
  2\Gamma\le1/25-\theta,\qquad
  \Gamma(1-2|\Lambda_R|\epsilon)>B\theta .
```
Then
```math
 H^2\ge\Delta H,\qquad
 \Delta=\frac{\Gamma(1-2|\Lambda_R|\epsilon)-B\theta}{\rho}>0.            \tag{33}
```
When no locations are skipped, take $\epsilon=0$ and omit the first restriction on $\Gamma$. This last version at $r=0$ has the sharp Gaussian threshold $\theta$. If desired the test can be restricted to functions invariant under all gauge transformations fixing the exterior, provided the global conclusion is then taken on gauge-invariant functions. The conditional operators preserve this restriction.

### 10.2. Proof

Define $C(v)=\sum_i W_i W_{i+v}$. We first prove
```math
 C(e_i-e_j)=\rho,\qquad C(v)\le\rho\quad(v\ne0).                          \tag{34}
```
Call a function on $\mathcal A$ symmetric decreasing here if it is invariant under permutations of the five entries and its value cannot decrease when one unit is moved from a larger to a smaller entry differing by at least two. Nonnegative functions with this property are closed under multiplication and convolution when the sums are finite. For convolution, fix the other three coordinates and their allocation between the two summands. Each resulting one-dimensional slice in the first of the two remaining coordinates is symmetric unimodal about half their prescribed sum, possibly a half integer. Their convolution is unimodal about the sum of the two centers by decomposition into indicators of centered integer intervals. The centers agree for all allocations after convolution. This proves the assertion.

Both the patch indicator and the indicator of zero together with the 20 roots have this property. Convolve repeatedly with the latter and multiply after every step by the former, starting at the patch indicator. The normalized limit is $W$ by Perron theory for the connected adjacency plus identity. Thus $C$ has the same property. Every nonzero lattice vector can be balanced to a root, so the maximum over nonzero offsets occurs at a root. Averaging the 20 root overlaps and using the eigenvector identity gives (34). Also $1-C(v)=\|W-\tau_v W\|_2^2/2\le s(v)^2\theta$ by a shortest path. For offsets inside one patch with $\max_l |v_l|\ge R/2$, five such displacements give disjoint support in the infinite lattice. Thus $1-C(v)\ge1/25$ by the triangle inequality. This last proof is made before periodization. The periodized overlaps at differences of points of one patch are identical to the infinite-lattice ones by the period assumption.

Set $E=\sum_i\|D_i f\|^2$ and sum the left side of (32) over all translates in the full law. Its diagonal coefficients are one. For a commuting pair at distance greater than $s_0$, its off-diagonal inner product is $\|D_jD_i f\|^2$. At distances from one to $s_0$ the deficit $\rho-C(v)$ lies between zero and $(s(v)^2-1)\theta$. Bounding a possibly negative real cross term in magnitude by the mean of the two squared norms yields the upper bound
```math
 \rho\|Hf\|^2+B\theta E
       -\sum_{s(j-i)>s_0}(\rho-C(j-i))\|D_jD_i f\|^2 .                  \tag{35}
```
Offsets of large torus distance without any overlap use $C=0$. The sum is over ordered pairs. In particular (35) retains the positive mixed derivatives from distant updates.

For any distant pair used in the definition of $G_{t,i}$, decompose $D_i f=P_jD_i f+D_jD_i f$. Then
```math
 \mathbb E[\mathbf1_{\mathcal B_j}|D_i f|^2]
             \le2\epsilon\|D_i f\|^2+2\|D_jD_i f\|^2 .
```
In summing the loss from (32), each fixed $i,j$ has total weight at most $\sum_t W_{i-t}^2=1$. The first term costs at most $2\Gamma|\Lambda_R|\epsilon E$. The second term is paid by the negative sum in (35), since its coefficient there is at least $1/25-\theta$. This proves (33), even for tests concentrating on configurations that were skipped. When there are no bad events the loss is absent.

### 10.3. An actual conditional Wilson tail and physical rate

For the region at $j$ let $m$ be its number of links, and $S_j$ the sum of normalized real plaquette traces touching the region. All links outside it are held fixed when taking the maximum. At $\beta\ge1$ take
```math
       \mathcal B_j=\{\max S_j-S_j>u\},\qquad
       \epsilon=\min\{1,\exp[-\beta u+C_Gm+\tfrac12 m\dim(G)\log\beta]\}.
                                                                    \tag{36}
```
There is a finite $C_G$, depending on the representation, for which this bound holds for *all* exterior values. Take a maximizer by compactness. Inside a product of geodesic balls of radius $c_G/\sqrt\beta$ about it the loss is at most $C'_Gm/\beta$. Indeed the first derivative of the full sum vanishes and the second derivative of each plaquette along the separate link geodesics is bounded by a constant times the sum of the squared speeds of its four links. Each link occurs at most six times. The product Haar mass is at least $(c'_G\beta^{-\dim(G)/2})^m$ using normal coordinates, so restricting the conditional denominator to those balls proves (36). This estimate controls large **improvements available by local replacement**. It does not bound the absolute action forced by a frustrated exterior.

For the transfer consequence color the update graph greedily with $q\le z+1$ colors and apply every conditional projection once, one color at a time. Denote this product by $U$. A gradient vanishes at its update. Its norm cannot grow under a later commuting projection, and at a possible noncommuting neighbor it grows by at most the norm lost in that update, meaning the norm of the vector difference. Each site has at most $z$ such neighbors. Cauchy–Schwarz and telescoping squared norms give
```math
       \langle Uf,H Uf\rangle\le z^2(\|f\|^2-\|Uf\|^2).
```
The kernel of $H$ consists of constants by positivity of the finite lattice density and the covering of all links. Thus on the centered subspace $U^*U$ has norm at most $z^2/(z^2+\Delta)$. One color only propagates dependence within the union of the affected update regions and their adjacent exterior links. Measured by the time coordinate of the base blocks, it propagates by at most $s_0=2r+1$ blocks. Omitting each projection off the evolving support and applying the polynomial argument of Section 4.2 gives the physical rate
```math
        \frac{\operatorname{arcosh}(1+2\Delta/z^2)}{2q s_0 b}.           \tag{37}
```
A uniform positive lower limit suffices for (2). Rounding the polynomial degree costs only a bounded factor if one caps $\Delta$ at one. At fixed physical $b$ this is a finite physical patch condition with the same $R$ at every cutoff. The version with no overlap may suffer slow boundary updates in a fine-mesh sequence. The overlap version avoids imposing a single fixed interface, with a larger numerical threshold. Both versions still need (32).

### 10.4. Sharpness of the disjoint threshold

We have $\theta\asymp R^{-2}$. For an upper bound take the trial vector $(1-\max_i|y_i|/(R+1))_+$ with root differences bounded by $1/(R+1)$ and squared norm at least $c R^4$. For a lower bound apply the one-dimensional Dirichlet inequality along one family of root lines, whose intersections with the patch have length at most $2R+1$. The full Dirichlet energy is the sum over all root directions with a fixed normalization.

Take the scalar Gaussian precision $I-\mathrm{Adj}/20$ on the root lattice. Its symbol vanishes quadratically at zero and is positive elsewhere modulo reciprocal periods. It has locally integrable inverse in four dimensions and is a gapless Euclidean comparison for the update problem. No relativistic reconstruction from this particular tilted graph is required. On a patch with frozen exterior the precision is strictly positive. Use the individual-site updates with $r=0$. For any linear $f=\sum_i a_i X_i$, the residuals $D_i f$ have covariance matrix
```math
           \operatorname{diag}(a)(I-\mathrm{Adj}_{\Lambda_R}/20)
                                    \operatorname{diag}(a)
```
for real coefficients, by the unit diagonal of the precision. Taking all coefficients one gives equality at $\Gamma=\theta$ in (32) with no exclusions.

For the reverse estimate on all square-integrable functions, condition a neighboring pair on its exterior. The two standardized variables have correlation $1/20$. The two one-variable centered Hermite systems have cross inner products zero at different degrees and $u_l=(1/20)^l$ in degree $l\ge1$. On their two-dimensional span the two nonzero residual directions have normalized inner product $-u_l$, by subtracting their projections onto the other Hermite vector. On the complement of constants and the two systems both residuals act as the identity. It follows by Cauchy–Schwarz and integration that $\operatorname{Re}\langle D_i f,D_j f\rangle\ge-\|D_i f\|\|D_j f\|/20$. Nonneighbors have nonnegative cross term. Applying the least eigenvalue of the patch precision to the vector $(W_i\|D_i f\|)_i$ now gives the reverse estimate. Thus the weighted test touches equality at every patch size. No uniform positive gap could hold for the infinite system, as linear tests supported in growing patches have update Rayleigh quotients tending to zero.
