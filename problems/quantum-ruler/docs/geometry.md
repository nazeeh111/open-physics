# From a bulk energy to mandatory rectangles of spins

This is a deterministic statement about an energy expectation. Its application to a fitted Hamiltonian uses a separate thermodynamic argument. Throughout, $S^\alpha$ has eigenvalues $\pm1/2$. The ladder has two rows $A,B$, $N$ columns, even $N\ge16$ and periodic boundary conditions along the rows. The dimensionless test operator and energy per spin are

$$
H=\sum_{i,a=A,B}{\bf S}_{i,a}\cdot{\bf S}_{i+1,a}
   +r\sum_i{\bf S}_{i,A}\cdot{\bf S}_{i,B},\qquad
u=\langle H\rangle/(2N),\qquad r>0.
$$

Use **any** pure-state ensemble and **any** factorization of each vector into a tensor product on disjoint sets of sites. Color each site by its factor. Colors, shapes, internal states and weights may vary from vector to vector. A factor need not be connected. All statistics below average over that ensemble and uniformly over starting positions. A common color is a statement about the global decomposition. Even if the finest factorization requires this color, tracing out other spins may destroy its entanglement.

The [joint exchange calculation](thermal.md) gives an additional lower comparison at $4/7$ for the ideal bulk. Sections using the original single chord and sections using both chords each use their own recalculated surface costs.

## Four finite numbers

Let $E_0$ denote the smallest eigenvalue. Use lower bounds $b,c,a,f$ on the following quantities, respectively.

1. The ground energy **per spin** of the same ladder closed into a ring of 16 columns, $E_0(H_{16})/32$.
2. The minimum over $0\le x\le1/2$ of the staggered-field chain expression
   $$\frac1m E_0\left(\sum_{i=1}^m{\bf S}_i\cdot{\bf S}_{i+1}
        -rx\sum_i(-1)^i S_i^z\right)+\frac{r x^2}{2},$$
   where the chosen period is **fixed at $m=14$** with periodic boundaries. The comparison lemma permits other even periods, each with its own numerical bound.
3. A boundary-penalized energy per spin $F_8/16$. Write $D_i={\bf S}_{i,A}-{\bf S}_{i,B}$. Define
   $$F_n=\min_{\|v\|,\|w\|\le1/2}\left\{E_0(H^{\rm open}_n-v\cdot D_1-w\cdot D_n)+|v|^2+|w|^2\right\}.$$
   For even $n$ it suffices to set $v=x\hat z,w=-x\hat z$.

4. The total charged energy $F_2$ of a two-rung piece (no division).

Choose $b<\min(a,c)$, let $\sigma=8(a-b)$, and take $0<\tau\le\min(\sigma,f/2-2b,-r/8-1/4-r^2/16-b)$ for $0<r<2$. Put $w=(\sigma+\tau)/2$. Suppose $u\le U$. Write $\delta=U-b$. A negative $\delta$ signals incompatible bounds.

## Shape theorem

Let $P_h$ be the fraction of length-$h$ windows for which **all $2h$ sites** have one color. Let $L_d$ be the fraction of sites in a run of more than $d$ consecutive equal colors in one row whose factor also includes at least one site in the other row. For $1\le h\le N$ and $8\le d<N$,

$$
P_1\ge 1-\frac{\delta}{c-b},\qquad
L_d\ge 1-\frac{\delta}{\min(c-b,\sigma/d)},
$$
$$
P_h\ge 1-\frac{\delta}{c-b}-\frac{\max(8,h-1)\delta}{w}\qquad(h>1).
$$

Truncate negative lower bounds at zero. A strictly positive ensemble-independent lower bound on $P_h$ forces every explanation to assign positive total weight to components containing such a factor. Taking the finest pure-state factorization gives a factor of at least $2h$ spins. For a prescribed set of sites, the theorem need not locate which window is required. Excluding a fixed leg split allows either leg to be internally entangled without limit. A strictly positive uniform lower bound on $P_1$ also excludes mixtures of partitions that always separate each spin from its actual rung partner.

## Two reflection arguments

The following details isolate the inputs from spin reflection positivity and chessboard estimates. Compare [Lieb and Schupp](https://arxiv.org/abs/math-ph/9910037) and [Biskup](https://arxiv.org/abs/math-ph/0610025). We include the arguments for this geometry.

### Columns

Consider arbitrary local terms $V_i$ in each column with the same unit antiferromagnetic horizontal bonds as above. Time reversal $\Theta$ negates every spin. Write $e_k(V)$ for ground energy **per column** of a periodic $k$-column system alternating $V,\Theta V\Theta^{-1}$. For any fixed even $4\le k\le N$,

$$
E_0(H_{\rm horizontal}+\sum_i V_i)\ \ge\ \sum_i e_k(V_i).
$$

To see this, fix inverse temperature $\beta$ and use $M$ imaginary-time slices of width $s=\beta/M$. A connector label is either empty or specifies a leg and spin direction. Give a column the identity for the empty label and $\sqrt s\,S^\alpha_a$ for an occupied label, calling these matrices $B_l$. At a slice the local tensor for left and right labels $l,r$ is

$$e^{-sV_i/2}(B_l B_r+B_r B_l)e^{-sV_i/2}/2.$$

On alternating columns replace each occupied $B$ by its negative. Contract matching labels across each horizontal link. The empty term and all single occupied links give $I-sH+O(s^2)$ in total. More occupied links contribute $O(s^2)$ at fixed size. Tracing the $M$-fold product thus converges to the partition function. Rearranging the finite sums gives a spatial trace of a product of matrices $X_i$, one per column, indexed by complete left and right label histories. Their entries are traces of ordered local products. Each $X_i$ is symmetric in its two histories. A neighboring time-reversed copy with the other sign gives its complex conjugate, hence its adjoint. This uses antiunitarity, including the conjugation of the trace.

By Schatten Hölder and monotonicity of Schatten norms,

$$|\operatorname{Tr}\prod_i X_i|\le\prod_i\|X_i\|_N\le\prod_i\|X_i\|_k.$$

The $k$-th power of each last norm is the approximant for the alternating $k$-ring. Take $M\to\infty$ first, then minus the log divided by $\beta$, then $\beta\to\infty$. The same derivation works for a one-row chain and different choices of $k$ for different columns.

At a rung split across colors the interaction's expectation is $r\,m_A\cdot m_B$, with $m$ the individual mean spin. Bound it below by $-r(|m_A|^2+|m_B|^2)/2$. This equals the expectation of the column term
$\sum_{a=A,B}(-r m_a\cdot{\bf S}_a+r|m_a|^2/2)$. Keep the original operator at every joined rung. The alternating problem at a split rung is two independent chains with opposite signs of the field on alternating sites. Each chain is bounded by $c$ per spin after a spin rotation. The intact problem is bounded by $b$. Thus $u\ge bP_1+c(1-P_1)$. This proves the first assertion. The same argument gives $u\ge b$ for every state.

### Mirror copies

Split two subsystems coupled by positive sums of matched antiferromagnetic bonds. A state has Schmidt form $\sum_j s_j |l_j\rangle|r_j\rangle$. Compare it with two states obtained by retaining either side and adjoining its reflected time-reversed Schmidt copy, for example $\sum_j s_j |l_j\rangle\Theta |l_j\rangle$. For a crossing spin component the original expectation is the sum of $s_i s_j$ times the product of left and right matrix elements. The real part of each product is at least minus half the sum of their squared magnitudes. In the two copies the corresponding products are minus these squared magnitudes. Terms internal to a side are preserved and copied with their time reversal. The original energy is therefore at least the average of the two copied energies. This argument works for unequal half sizes. For a spatial reflection of identical halves and a reflection-invariant Hamiltonian with longitudinal fields reversing sign, a ground vector can be chosen with total $S^z=0$. Here the Heisenberg exchanges and longitudinal fields commute with total $S^z$. This is essential. Start with a ground vector of definite magnetization and use a Schmidt basis of definite half magnetizations. Both copies have total magnetization zero and neither can be below the ground energy.

Apply this construction to the two rows, across all rungs. Since the input vector factors over colors, use tensor products of the Schmidt bases for the different colors, including rank-one copies for one-row factors. **The pattern in each mirrored ladder is the original color sequence of the chosen row copied to both rows.** Its mean spins are opposite on corresponding sites.

Divide the chosen row into maximal constant runs. At every break between colors the crossing horizontal expectations factor. If the upper mean spins at this break are $p,q$, the two leg bonds contribute $2p\cdot q\ge-|p|^2-|q|^2$. Charge the two penalties to the exposed ends. A proper run of length $n$ now costs at least $F_n$. Indeed the penalty $-|p|^2$ equals $\min_v\{|v|^2-v\cdot 2p\}$, and the mean of $D$ is $2p$. A reduced run may be mixed or correlated with remote runs of the same color. This calculation only uses its marginal. A row of a single color all the way around a ring has no break and costs at least $2Nb$.

If a run belongs to a one-row factor, a stronger cost $2nc$ is available. In its copied ladder the two run marginals are independent, time-reversed states. Repeat the run alternately with reversed time-reversed copies along the horizontal direction. Make the second row its independent time reverse. Now both boundary penalties are realized exactly by the two adjacent interfaces per repeated pair of runs. This is a periodic leg product at mean energy equal to the charged run energy divided by $2n$. Take enough repeats to apply the columns argument. A full monochromatic one-row factor uses that argument directly.

## Surface cost

Reflect an open $n$-rung section across an internal cut at $i$. Copying an end reverses the sign of its field. The sum of the quadratic penalties is preserved on average. This proves $F_n\ge(F_{2i}+F_{2n-2i})/2$ for $0<i<n$, and the central cut for even $n$ permits opposite equal-size fields. A common rotation sets their direction to $z$.

Also $F_{2n}\le2F_n$. Take a minimizing state and concatenate it with its reversed time reverse. At the glued end the actual energy $-|p|^2-|q|^2$ is at most $-|p-q|^2/2$, the sum of the two optimal end penalties there. Here $p,q$ are the two row means at that end. For $n=1$ the two penalties act at the same column but optimize separately. Doubling proves $F_n/(2n)\ge a$ for $n=1,2,4,8$. The cut inequality proves the same for 6 by averaging 4 and 8, and for 3, 5 and 7 by averaging their even neighbors.

The even sequence $F_{2j}$ is concave by cutting one column off center. It differs from the corresponding periodic ground energy by a uniformly bounded term, since only the closing bonds and bounded end fields differ. Hence $\liminf F_{2j}/(2j)\ge2b$ by the columns argument. Every forward increment is at least $4b$, since an increment below that would force all subsequent increments below it. An odd length between two even lengths is bounded by their average. Consequently, for all $d\ge8$ and $n\ge1$,

$$F_n/2-nb\ \ge\ (\sigma/d)\min(n,d).$$

## Counting windows

Sum the run charges in the two row copies, divide by two, then divide by $2N$. Each site of a one-row color contributes excess at least $c-b$. Every proper run of a color touching both legs contributes excess at least $\sigma\min(n,d)/d$ before the division by $2N$. This proves the $L_d$ bound and gives
$\mathbb E\sum_{\rm proper,\ crossing}\min(n,d)\le2Nd\delta/\sigma$.

We can charge breaks more accurately. Every proper run has a cost above the bulk of at least $\tau$. For $n\ge 2$ this follows from the even increments, the odd midpoint inequality, and $F_2\ge f$. For $n=1$, the two fields add, with a minimal penalty of $t^2/2$ for a sum of magnitude $t\le 1$. In the singlet and zero-magnetization triplet basis the diagonal entries are $-3r/4,r/4$ and the off-diagonal element is $-t$. The two other levels are $r/4$. Minimizing $-r/4-\sqrt{r^2/4+t^2}+t^2/2$ gives $F_1=-r/4-1/2-r^2/8$. This cost applies to all runs, including a run whose factor touches only one row, since the boundary inequality was derived before using the additional one-row property.

On the original ladder mark maximal consecutive intervals with both rows joined in a single constant color. The ring with no marked sites and the ring of a single color satisfy the bound immediately. Each interval of length $j$ loses $l=\min(j,h-1)$ starts in going from $P_1$ to $P_h$. Set $d=\max(8,h-1)$. Look ahead to the next interval, cyclically, which can be the same interval. If the next color differs, both row runs containing the current interval must end after its last column and before or at the transition into the next interval. Each costs at least $\sigma l/d$. If the next color is the same, there must be a gap, and in at least one row the color changes and returns. Charge the first run ending there, at least $\sigma l/d$, and the following run wholly within the gap, at least $\tau\ge\tau l/d$. In both cases the charged runs end at distinct row boundaries between the current interval's last column and the next one's first column. These boundary sets are disjoint for different intervals. The charge is at least $2wl/d$ in either case. Thus $P_1-P_h\le d\delta/w$. All inequalities average over arbitrary ensembles, including those that mix entirely different partitions.

The factor containing a crossing run of $d+1$ sites also contains a site in the other row. The factor containing a rectangle of $h$ columns contains at least $2h$ sites. The guaranteed depth is the larger of these two bounds. The two favorable events need not concern the same component. On a finite ring cap the run and rectangle lengths at $N$ and test strict positivity. The bulk statements are limits along increasing even periodic systems.

## What survives when all other spins are traced out?

The large-factor result alone cannot answer that question. Here is a second test on the same data. Write $l$ and $R$ for the mean leg dot product and the negative of the mean rung dot product, so $u=l-rR/2$. Use auxiliary ratios $q_-=9/20$ and $q_+=7/10$ with certified ground lower bounds $b_-,b_+$. Their operator inequalities apply to the very same state, regardless of which interaction generated it. If $u\le U$, then

$$
 R\ge\frac{2(b_- - U)}{r-q_-},\qquad
 -l\ge\frac{-q_+U+rb_+}{q_+-r}.
$$

Indeed $l-qR/2\ge b(q)$ at either auxiliary ratio. Both expressions above are affine divided by positive affine when $U=b(r)+\delta$ uses a common excess and interpolated bulk floor. Their minima occur at endpoints. For either negative dot product $y$ the mean concurrence is at least $\max(0,2y-1/2)$ by the singlet projector. Nothing in this argument assumes pairwise entanglement is exclusive. In a translation- and leg-exchange-invariant Gibbs state all bonds of the same type are equivalent.

For the isotropic antiferromagnetic ladder in zero field at equilibrium, all pairs on the **same sublattice** are separable. Rotate one sublattice by $\pi$ around $z$. The rotated Hamiltonian has nonpositive off-diagonal entries, so the rotated Gibbs matrix has nonnegative entries by the exponential series after a scalar shift. For distinct same-sublattice sites $S_i^+S_j^-$ has nonnegative entries and picks up no sign under this rotation. Isotropy implies their dot product is nonnegative in expectation. The two-site marginal is invariant under joint spin rotation, hence determined by its singlet weight. Such a pair with singlet probability at most half can be obtained by twirling a product of two spins at an appropriate relative angle. It is separable. In particular this covers the short diagonals, all odd offsets across legs and all positive even offsets along one leg. This sign argument alone leaves the other distant pairs open. The [comparison with two perturbed ladders](pairs.md) excludes them for the ideal DIMPY ratios at every positive temperature.

These statements use the ideal equilibrium symmetry. Only the spatially averaged concurrence lower bounds are retained when the allowed interactions break those symmetries.
