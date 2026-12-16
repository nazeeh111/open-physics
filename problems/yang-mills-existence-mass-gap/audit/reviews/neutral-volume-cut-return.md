# The bottom-slice cut in a spacetime cylinder

I verified Stack+ packet 26609a910b13f4384feab8d41e11bea73e24b18c8ce113c61f7fb8dcb159a517 in work/wilson-resume against neutral-volume.md SHA-256 3674af90fc1f43a2ffb6512e6478fd948fee3f05c5c3516af40b30fba83a324c. Step 4 passes conditional on the joint mark estimate after the time limit in Step 3. I checked the finite-cylinder topology, connected set counting, exceptional sample sizes, and the variational consequence. All constants can depend on the fixed short circle and rank. This estimate is for a center sector on that short circle.

## Bad components and probability

For a list of $b$ distinct bad edges mark either an endpoint or the bond on each edge. One event then has at least $c b$ distinct marks of one fixed class by the bounded degree, the two matching parities and the finitely many directions. The factor $3^b$ is absorbed by increasing the lower threshold on $J$. This does not require independence. With adjacency defined by common plaquettes the graph of spacetime edges has degree bounded by a constant depending only on $d$, including at the top and bottom where fewer plaquettes occur.

For the total number $N$ of edges in components that contain a horizontal edge of the bottom layer the expansion uses unordered families of these actual components. A specified family of distinct components has probability at most $\exp(-c'J^{1/4}\sum_C|C|)$ if pairwise disjoint and zero if incompatible. After this step the sum can be enlarged to all ordered lists of rooted animals, divided by the factorial of the list length. The number of connected $k$-edge sets meeting a bottom spatial edge is at most $dM C_d^k$ by recording that root and a walk traversing both orientations of a spanning tree. Hence at $t=c'J^{1/4}/2$,
\[
 \log \mathbb E e^{tN}
 \le dM\sum_{k\ge1} C_d^k e^{-c'J^{1/4}k/2}.
\]
The right side is smaller than $t\epsilon M/2$ once $J$ is sufficiently large at fixed $\epsilon$. This is where the bottom-edge root count is important, since using all spacetime edges as roots would introduce another factor of $H$.

## The cochain argument

If no good component covers $(1-\gamma)M$ sites on the initial slice, take a union $A$ of components by successively adding them until the count at that slice first reaches $\gamma M/2$. The previous count was smaller, so the final count is at most $(1-\gamma/2)M$. Its mod-two indicator difference has support on bad edges. Restrict it to one bad component $C$. At any plaquette all the bad edges, if present, lie in a single component by definition. The sum of the restricted differences around this plaquette is therefore either zero trivially or the original sum, which is zero. This proves closedness for the restriction. Merely joining bad edges sharing vertices would fail for two opposite parallel edges of a plaquette.

Horizontal periods on any two parallel coordinate circles agree by translating the circle one step at a time and summing the intervening plaquette identities, including vertical plaquettes. A nonzero period forces at least one edge of $C$ in every one of $H^{d-1}(H+1)$ edge-disjoint circles, hence at least $M$ edges. Otherwise all periods vanish. The universal cover of the cylinder is a product of integer lines and a finite interval. On its grid any loop reduces by commuting steps and cancelling retracings, keeping the vertical coordinate in the interval by moving all vertical steps together without changing their order. Descending the primitive is legitimate since all basic periods vanish. This gives the asserted mod-two indicator on the cylinder.

Only components containing a horizontal edge of the initial slice can contribute to the indicator differences on that slice. For the primitive $B$ of any such component, the number of changes along vertical edge paths from time zero to a later fixed time is at most $|C|$. Thus the site counts differ by at most $|C|$ and the same holds for the smaller side of each cut. On a single spatial torus
\[
   \min(|B_t|,M-|B_t|)
       \le M^{-1}\sum_z |B_t\mathbin\triangle(B_t+z)|
       \le C_d H |\partial B_t|.
\]
The first bound follows by evaluating the average as $2|B_t|(M-|B_t|)/M$, and the second by writing each translation as at most $dH$ coordinate steps. Averaging in the $H+1$ layers now bounds the smaller side of the initial cut by $(1+C_d)|C|$ because the sum of the horizontal boundary sizes over layers is at most $|C|$. Choose the smaller primitive on that layer for each component. Their mod-two sum has the same differences as $1_A$ there, hence differs by at most a global additive constant. Its support is bounded by the sum of the component supports. In either period case the result is $N\ge c_d\gamma M$ as claimed.

## Concentration and Rayleigh quotient

At each unmarked site the short holonomy lies within a fixed small neighborhood of a unique central value in normalized trace, by continuity and compactness and the stated zero set of the site mark. The trace difference threshold on a good spatial or temporal edge can be chosen small enough that the two neighborhoods must belong to the same central value. A connected component covering the prescribed fraction of the initial slice therefore forces its mean into a small disk about that root, using $|\varphi|\le1$ at the remaining sites. The complement has probability bounded by the exponential estimate above. All these implications use only finitely many sampled times after the infinite-period estimate. In the version with adjoint variables one can pass the resulting one-time concentration estimate to the limit of the Dirichlet domains directly by convergence of the normalized ground functions in $L^2$, which gives total variation convergence at that time.

Take a bump equal to one on the smaller disk, supported in a disjoint larger disk, replicate it at the center translates with the phases of a fixed nontrivial central character, and compose with the mean. Its gradient is zero throughout the typical set and the sum of the squared spatial link derivatives outside it is bounded by $C/M$ since every column has the same fixed number $R$ of links. The norm squared on the ground is bounded below by one half. Gauge invariance and orthogonality to the ground follow from the center and gauge actions. The ground-state identity therefore yields the asserted exponentially small upper bound, in a neutral gauge sector with nontrivial center character. The construction does not address the decompactification of the short circle or the continuum spectral condition.

Run python3 -IB work/dynamics-resume/neutral_volume_cut_check.py, SHA-256 990c9e10fad634f54c6c102733fa1728cb84747fbf54e7240ded4000ffa42a21. Exact finite controls cover 98 closed restrictions comprising six nontrivial periods and 92 primitives on 66 sampled cuts. Three parallel-cut controls distinguish plaquette adjacency from the insufficient shared-vertex rule.
