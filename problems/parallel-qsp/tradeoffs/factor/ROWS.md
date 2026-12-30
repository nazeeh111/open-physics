# How a short list of rows certifies an allocation

A row describes the roots assigned to **one** factor. A table says how often each row occurs. When a short list of legal rows exists, the number of distinct possibilities can be tiny even if the number of slots is astronomical. The solver can then work with repetition counts.

## The finite optimization problem

There are $k$ slots, cap $q$, and $m_i$ copies at site $z_i$. Write $n=\sum_i m_i\le kq$. The site order is the order of first appearance after merging equal squared distances. At a rational radius $D\ge0$, each row $u$ must satisfy

$$
\max\bigl(0,\lceil m_i/k-D\rceil,m_i-(k-1)q\bigr)\le u_i\le
\min\bigl(q,m_i,\lfloor m_i/k+D\rfloor\bigr),
\qquad n-(k-1)q\le \sum_i u_i\le q.
$$

Use $D=q$ as the default. The extra lower bounds reserve enough total capacity for the remaining slots. Some rows can still be impossible to complete. Including them in the optimization is safe, since every table must realize the original column totals.

Let $f(u)$ be the natural logarithm of the uniform norm of the corresponding monic factor on $[-1,1]$, with $f(0)=0$. The normalized log cost is

$$
 \sum_{u\in U}t_u f(u)-f(m),\qquad
 \sum_{u\in U} t_u(1,u)=(k,m),\qquad t_u\in\mathbb Z_{\ge0},
$$

where $U$ is the legal row list. The checker regenerates $U$ using only the integer bounds above. It also checks the choices against the totals. This certifies the product as an identity for all real arguments, including when two imaginary parts differ only by sign.

## Why the cyclic fallback works

The means $m_i/k$ have to lie in the individual count intervals. This necessary condition is also sufficient. Put $\lfloor m_i/k\rfloor$ copies of each site in every slot. Allocate the remainders as consecutive blocks around the cyclic list of slots without restarting between sites.

Every entry is now a floor or ceiling of its mean. Every row total is likewise a floor or ceiling of $n/k$, so the cap holds. At most two changes per site suffice to describe the blocks. Sweeping their breakpoints avoids expanding $k$ rows. The implemented order sorts by real part and then squared imaginary part. When the whole polynomial fits one slot and the radius permits the split, the solver puts it there with the remaining slots empty, attaining unit cost.

The linear relaxation can yield nonintegral $t_u$. One feasible candidate keeps the integer parts and cyclically assigns the residue. If $k'$ slots remain, their required column means are convex averages of admissible rows with weights $(t_u-\lfloor t_u\rfloor)/k'$. The same argument therefore applies. No assumption about the optimality of this candidate enters the certificate.

## From continuous bounds to a dual certificate

Set

$$
 b=\texttt{bits}+\operatorname{bitlength}(k)+4,
 \qquad L_u\le 2^b f(u)\le U_u,\quad U_u-L_u\le2 .
$$

The continuous norm oracle in [the triangle software](../triangles/software/peak.py) computes these integers. It works with rational squared distances, logarithmic derivatives, exact subdivision and bounds for missed variation. Its probes give lower witnesses. No sampled maximum serves as an upper bound.

For an integer mask $a$, let $B_a(u)$ be the parity of the dot product of its binary coefficients with $(1,u)$. The first coefficient is the least significant bit. Whenever the corresponding dot product with $(k,m)$ is odd, every integer table obeys

$$
 \sum_u t_u B_a(u)\ge1.
$$

Indeed that sum is nonnegative and odd. The solver searches for violated inequalities when the site count is at most twelve and uses at most 24. Validity needs no guarantee that it finds all useful inequalities.

The proof supplies integer prices $p$, nonnegative integer cut coefficients $y_a$ and a positive integer denominator $h$. The ordinary test is

$$
 p\cdot(1,u)+\sum_a y_a B_a(u)\le hU_u
 \qquad(u\in U).
$$

Summing over a table gives

$$
 c=\left\lceil\frac{p\cdot(k,m)+\sum_a y_a}{h}\right\rceil
       \le\sum_u t_u U_u.
$$

The ceiling is valid since the right side is integral. Hence $c-2k$ lower-bounds the true total in scaled units. Only checked inequalities affect this conclusion. The optimizer uses [the rational simplex solver](../prices/software/small_lp.py), while [the reader](row_model.py) does not use any optimizer.

### When the exact choice is isolated

A gain smaller than the width of a single computed interval can obscure optimality. A stronger test uses only **different** competing tables. Let $S$ be the support of the proposed table. Let $J$ consist of the supplied cuts tight at that table, including any with zero price. Check linear independence of the columns

$$
 \bigl(1,u,(B_a(u))_{a\in J}\bigr),\qquad u\in S.
$$

With $\pi(u)={\bf1}_{u\notin S}+\sum_{a\in J} B_a(u)$, the proposed table has total penalty $|J|$. Every other integer table has penalty at least $|J|+1$. Equality at $|J|$ would force the same support restriction and equality in every tight cut, leaving only the proposed table by independence.

In this test replace $U_u$ by $U_u-2k\pi(u)$ in the row inequalities. Now $c+2k|J|$ is a lower bound on the scaled true total of every different table. The extra $2k$ for a different table cancels the rounding allowance. If the lower bound reaches the proposed upper cost, optimality is proved. Otherwise include the proposed table's own lower bound when bracketing the minimum.

Subtract the full norm interval, taking the lower endpoint of a difference with the upper subtrahend. Intersect with $[0,\infty)$ by submultiplicativity. A lower bound that leaves too large a gap is still valid. The command only marks this search complete at the requested log tolerance or a proved optimum.

## A small exact relaxation, even for enormous width

Suppose the total is $kq$, the radius is strictly below one and at most five sites have a nonintegral mean. Assume the intervals pass the feasibility test. The linear relaxation has only **integral vertices**. The graph step is the classical support characterization for fractional perfect $b$-matchings. See [Roger E. Behrend, Theorem 22](https://arxiv.org/pdf/1301.7356#page=29). We give the short argument in the case needed here.

Subtract each column floor. At $s$ fractional sites a row picks $r$ of the $s$ columns to round up, with $r$ fixed by the row sum. Complement the picks if $r>s/2$. Now $r\le2$. At zero or one pick the table is forced. At two picks a possible row is an edge between its two chosen sites. The prescribed residual counts are the vertex degrees with edge multiplicities. Their sum is $2k$, so the slot count is already enforced.

At a vertex of this feasible set the incidence columns of the positive edges are independent. A dependence would give two opposite small feasible perturbations. Peel leaves from the graph of positive edges. The incident edge multiplicity at each leaf is its remaining prescribed degree, an integer. Subtract it at the opposite vertex. Any remaining component has minimum degree at least two and, by independence, at most as many edges as vertices. Hence it is a cycle. An even cycle would give a dependence with alternating signs. Two disjoint odd cycles would need at least six vertices, so there is at most one odd cycle. Its edge weights are either all integral or all strict half-integers by solving the degree equations around the cycle. Their total is integral because peeling removed integral edges from $k$. Odd length rules out the second possibility.

There are at most ten row types in this setting. An exact simplex vertex for the rounded costs is therefore a feasible integer table. In the ordinary dual check its total rounded cost is $c$, giving an aggregate interval of width at most $2k+2$ scaled units including the full norm. This is smaller than $2^{b-\texttt{bits}}$. It proves an optimal cost interval. The test for the exact winning table can still encounter ties or indistinguishable costs. Six fractional sites already allow the abstract relaxation to have nonintegral vertices. Take $k=3$, $q=2$, six unit counts and radius $2/3$. The six edges of two disjoint triangles, each with multiplicity $1/2$, form such a vertex.
