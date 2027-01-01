# A finite record of constant inertia can be misleading

An exact observation at several times says something different from an exact derivative test at one instant. The [long-contact theorem](zero-contact.md) permits a single argument for both. The following is a consequence of its full-rank statement.

**Theorem proposed for review.** Fix $N\ge3$, write $m=4N-6$, and choose a sign. There is an open set of positive masses with the following property for each fixed mass vector in the set. Choose finitely many distinct real times $s_1,\ldots,s_k$ and positive integer multiplicities $n_i$ with $\sum_i n_i=m$. There is a collision-free Newtonian solution on an interval containing those times, with exactly zero angular momentum, and a positive level $c$ such that $I-c$ has a zero of order exactly $n_i$ at each $s_i$. There are no other zeros on the chosen interval. The sign of $I^{(m)}$ on it is the prescribed sign. If $N\ge4$, the configurations throughout that interval can be taken to have full spatial rank.

For instance, the inertia can be **exactly the same at any prescribed $4N-6$ distinct times**, with a nonzero slope at each crossing. Taking two times with multiplicities $1,m-1$ gives the same level at both, with derivatives through $m-2$ vanishing at the latter. Even specifying zero angular momentum and observing all these equalities cannot replace constancy on an interval. No restriction on the spacing of the prescribed times is needed.

## Prescribing the record

Use the initial state in the long-contact theorem and denote it by $x_*$. Keep its masses fixed. Let $I_x(t)$ be the inertia near zero for nearby initial states $x$. This function is jointly analytic by collision avoidance and local analytic ODE theory. List the times with their multiplicities in nondecreasing order as $b_1,\ldots,b_m$. For a small parameter $h$ take the Newton interpolation coefficients

$$
 c_j(x,h)=I_x[h b_1,\ldots,h b_{j+1}],\qquad 1\le j<m.
$$

These are divided differences, with repeated nodes interpreted by derivatives. They are analytic even at $h=0$. For example, a power series term of degree $l$ contributes zero for $l<j$ and the complete homogeneous polynomial of degree $l-j$ in the given nodes otherwise. This follows directly by the divided-difference recursion on monomials, and the new series converges locally by geometric domination with a polynomial factor in $l$. In particular $c_j(x,0)=I_x^{(j)}(0)/j!$.

At $(x_*,0)$ these coefficients vanish and their differentials in $x$ together with those of the angular momentum have full row rank. Applying the implicit function theorem to an invertible minor gives a family of states $x(h)$ with $L=0$ and all $c_j=0$. Equivalently the Hermite interpolation polynomial is constant. To see this directly, the Newton form through $m$ nodes is the sum of the first value and the terms

$$
 c_j(x,h)\prod_{i=1}^j(t-h b_i).
$$

Its difference from $I_x(t)$ has the factor $\prod_{i=1}^m(t-h b_i)$, by the interpolation remainder formula, also valid with repeated nodes by the same analytic argument. This gives the required level and at least the stated multiplicities at the scaled times.

On a small fixed interval about zero the $m$th derivative has the required strict sign by continuity at $(x_*,0)$. Restrict to that interval and choose $h>0$ sufficiently small to include all the scaled times. Noncollision and any strict full-rank condition persist there. More than $m$ zeros counted with multiplicity would force a zero of the $m$th derivative by repeated Rolle's theorem. Hence every assigned multiplicity is exact, and the inertia is nonconstant.

## Restoring the original observation times

If $q(t)$ is the just-constructed solution then $h^{-2/3}q(ht)$ is a solution with the same positive masses and gravitational constant. Its inertia is $h^{-4/3}I(ht)$ and its angular momentum is $h^{-1/3}L$. It has the required zeros at the original times and the same sign of the $m$th derivative. The common level is free to scale. The construction makes no claim that a preassigned value of the level can also be attained for an arbitrary schedule at the fixed mass vector.

## A related local statement

The derivatives through order $m-1$ can be freely varied in a neighborhood of zero while keeping $L=0$ at those fixed masses. In particular there exist nearby orbits with $m-1$ strict extrema of inertia in a time interval as short as desired. Indeed take $m$ distinct nodes of the same level inside that interval in the unscaled construction. Between each consecutive pair there is a zero of $I'$. The strict sign of $I^{(m)}$ forces precisely these $m-1$ zeros with multiplicity one. This is compatible with the compactness argument for a truly constant orbit, which requires an identity at **every** time.
