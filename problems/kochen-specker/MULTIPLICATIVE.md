# Short multiplicative relations forced by a smaller system

Here is a constraint that uses exact products and applies even when a large term of a dot product is much bigger than either of the other two. It also gives a family with a sharp minimum of 31.

Take **any** orthonormal frame. For each perpendicular pair $e$ for which neither ray has a zero coordinate, let $R_e\ge1$ be the ratio of the magnitudes of the two terms of like sign in the dot product, larger divided by smaller. The three magnitudes, scaled by their smallest, then read $1,R_e,1+R_e$ in some order. Use $n$ for the number of rays.

**Theorem.** If an uncolourable real system has $n\le30$, then in *every* frame there is a relation

```math
  \prod_e R_e^{p_e}(1+R_e)^{q_e}=1,
  \qquad \sum_e q_e\not\equiv 0\pmod 5,
  \qquad \sum_e(|p_e|+|q_e|)\le14(2n+1).
```

Here $p_e,q_e$ are integers. At $n=31$ the same holds unless the system is congruent to Conway–Kochen. No bound on denominators or algebraic degrees of the vectors is assumed.

For a direct application, suppose every ratio in one frame is a reduced fraction of two positive odd integers congruent to each other modulo 4. For instance, 1, 5 and $7/3$ are allowed. Then each ratio has no factor of two in its numerator or denominator, whereas $1+R_e$ has exactly one net factor of two. Counting powers of two in the product forces $\sum q_e=0$. Hence **31 is the exact minimum under this condition**, and every example of that size is congruent to Conway–Kochen. The 31-ray example has all $R_e=1$.

More generally, suppose the exponent of a prime in each $R_e$ is zero modulo 5 and in each $1+R_e$ is a common nonzero residue modulo 5. The same argument gives $\sum q_e\equiv0\pmod5$, which suffices for the lower bound. Sharpness here is established for the prime 2.

Another application allows any collection of ratios other than 1 that are algebraically independent over the rationals, alongside any number of ratios equal to 1. Group equal ratios together and clear denominators. Unique factorisation in a polynomial ring, first for $X$ and $1+X$ for each independent value and then for the constant 2, again forces the exponent sum to vanish.

## A small system of linear equations

Pass to a minimal uncolourable subset. Each ray belongs to some required basis. Work with ordinary real logarithms of nonzero magnitudes. Write $x_e=\log R_e$ and $y_e=\log(1+R_e)$. Each difference of product logarithms on a full pair is a difference of entries of the list $(0,x_e,y_e)$. For a pair involving a plane ray there are either two surviving products of equal magnitude or none.

For a formal expression in the $x_e,y_e$, its **weight** in this proof means the sum of the coefficients of the $y_e$. Thus a product-log difference has weight $0,1$ or $-1$. The sign is determined by which side, if any, uses the product of the odd sign. Expressions are kept formally even if some of the real numbers are equal.

For each full ray $u$ choose a basis $u,v,w$ containing it. We can single out two of the coordinate positions whose log difference $d_u$ has a particularly useful expression.

* If $w$ lies in a coordinate plane, take the two positions on which it is nonzero. Both $u$ and $v$ have projections perpendicular to $w$, so the projections are proportional. Twice their common log difference is $\pm x_{uv}$. A basis with a full member cannot have two different members with a zero coordinate, since they would either share just one nonzero slot or span a coordinate plane.
* If all three are full, the odd-sign slots of the three dot products are distinct. Two coinciding odd slots would make all products on the third pair have the same sign. Take positions $i,j$ that are odd on $uv,uw$ respectively, and put $D_{ab}=\log |a_i b_i|-\log |a_j b_j|$. Then $2d_u=D_{uv}+D_{uw}-D_{vw}$. The first two differences have weights $+1,-1$ and use at most two terms each. The last has weight zero and uses at most one term.

In either case $2d_u$ is an integer combination of weight zero with sum of absolute coefficients at most 5.

Subtract the first of those two coordinate logarithms from all three on the ray. The row of logarithms now has the form $(0,d_u,t_u)$ up to permutation and the choice of sign for $d_u$. On a plane ray use $(0,t_u)$ on its support. There is no variable on an axis.

For every perpendicular pair and two positions with nonzero products, equate the difference of the row sums to its actual product-log difference. Move the $d$ terms to the right and multiply by 2. Each equation now has at most two signed unknowns $2t_u$. Its right side is an integer combination of total absolute coefficient at most $2\cdot2+5+5=14$. Its weight is twice the desired product-label difference in the [five-label graph](FIVE.md).

## Where the relation comes from

Make two nodes for the signed values of each $2t_u$ and one for zero. An equation is a difference of two node values. Include its reflection, reversing the order and negating the two node names. Traversing an edge backwards negates the right side. A simple cycle, including a loop or a cycle of two edges, has length at most $2n+1$. The actual logarithms telescope to zero on each cycle, so exponentiating gives a relation of the stated size.

If every such cycle has weight divisible by 5, assign node potentials modulo 5 by summing the weights along paths from one root per component. These are well defined since all closed walks split into simple cycles. Replacing each potential $z_P$ by $(z_P-z_{-P})/2$ preserves every equation by reflection. The two signed nodes now have opposite potentials. Divide once more by 2 for the factor of 2 in the variables. Division by 2 is valid modulo 5.

Use the resulting value for the exceptional coordinate, and zero at the reference and the formerly $d$-labelled coordinate. Keep actual signs and supports, then subtract the first nonzero slot's label on each ray. The equations ensure exactly the adjacency tests in [the finite proof](FIVE.md). That proof and [the classification at equality](EQUALITY.md) give the asserted alternative. Thus, outside that alternative, some short cycle must have weight nonzero modulo 5.

For an arbitrary frame in a hypothetical smaller example the ratios could be multiplicatively dependent. No argument here selects a frame in which the displayed relation is impossible.
