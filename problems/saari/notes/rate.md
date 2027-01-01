# A universal bound on relative speed for constant inertia

**Theorem proposed for review.** For every fixed finite $N\ge2$ and strictly positive masses $m_i$ there is a constant $C_N$ such that at every instant of a three-dimensional Newtonian motion with constant scalar inertia on a collision-free interval of positive duration,

$$
 \boxed{\displaystyle
 \max_{i<j}\frac{|v_i-v_j|}{r_{ij}}\ \le\
 C_N\sqrt{\frac{GM}{d^3}},\qquad d=\min_{i<j}r_{ij}.} \tag{1}
$$

Here $v_i$ are inertial velocities, $r_{ij}$ the current distances and $M$ the total mass. The estimate is independent of the mass ratios and of the ratio of the largest to the smallest distance. In particular it forbids an arbitrarily fast passage of a body of negligible mass past another body at the smallest separation. The proof gives no numerical value of $C_N$. The same reasoning works in each fixed Euclidean dimension.

The kinetic-energy bound alone is inadequate. It allows velocities of order $m_i^{-1/2}$ for a small mass. The following proof uses positivity and all derivatives of just one scalar function along the trajectory.

## An analytic family at a purported failure

Use units in which $G=M=d=1$ **at the chosen instant**, which we call zero. The distance unit is held fixed in time. Write $U=\sum_{i<j}m_i m_j/r_{ij}$. Constant inertia implies constant $U$ by the virial and energy identities. In fact this proof only needs that $U$ be constant locally.

Suppose the maximum rate is unbounded. Write its reciprocal as $h>0$. Use oriented edges $ij$ and encode the initial phase data by

$$
 l_{ij}=1/r_{ij},\qquad
 u_{ij}=l_{ij}(q_i-q_j),\qquad b_{ij}=h l_{ij}(v_i-v_j).
$$

Thus $0<l_{ij}\le1$, $|u_{ij}|=1$, $|b_{ij}|\le1$ and equality in the last bound holds for some edge. Use symmetric $l$ and antisymmetric $u,b$. The interval of observation may depend on the data.

We will use real analytic curve selection on a bounded semialgebraic set. Here are all the ingredients of that step. Take $s=t/h$, $y_{ij}(s)=l_{ij}(q_i(hs)-q_j(hs))$ with the **initial** reciprocal held fixed. Put $f(y)=y/|y|^3$. The equations used are

$$
 \begin{aligned}
 y_{ij}'' &= h^2 l_{ij}(a_i-a_j),\qquad
 a_i=-\sum_{k\ne i}m_k l_{ik}^2 f(y_{ik}),\\
 y_{ij}(0)&=u_{ij},\qquad y_{ij}'(0)=b_{ij}.
 \end{aligned} \tag{2}
$$

Choose the bounded variables $(h,m,l,u,b)$ subject to $m_i>0$, the stated signs, symmetries and norms, $\sum m_i=1$, $0<h\le1$, and the condition that

$$
                  \sum_{i<j}m_i m_j l_{ij}/|y_{ij}(s)| \tag{3}
$$

be constant near $s=0$. Every derivative at zero of (3) is polynomial in the bounded variables on $u_{ij}^2=1$, by the ordinary chain rule, since all inverse lengths of $y$ start at one. The ascending chain condition for polynomial ideals reduces the vanishing of all positive-order derivatives to finitely many equations. Analyticity gives the converse. We can enlarge the set by omitting the compatibility relations of the edges with underlying positions and velocities. This enlargement keeps every actual counterexample to the bound. Nothing below uses those relations.

Our sequence now has an accumulation point with $h=0$. The real semialgebraic curve selection lemma, with analytic parametrization after a finite power substitution, gives an analytic arc in the set for $0<\varepsilon\ll1$ ending at this point. Equivalently, one can take a semialgebraic choice of parameters over small $h$ and use convergent real Puiseux expansions of its bounded coordinates. Thus $h$ has positive integer order $p$ in $\varepsilon$. Write $\operatorname{ord}$ for vanishing order, using infinity for a zero germ. The solutions of (2) are jointly analytic for small $s,\varepsilon$ because all initial vectors have norm one, even at $\varepsilon=0$. We can take coefficients in $\varepsilon$ as analytic functions of $s$ on a common short interval.

## The fastest edges

Call an edge fast if $b_{ij}(0)\ne0$, where **zero here means the endpoint of the parameter arc**. All others are slow. At least one edge is fast. The leading solution of (2) is $u_{ij}(0)+s b_{ij}(0)$. Set

$$
       R=\min_{\text{fast }ij}\operatorname{ord}(m_i m_j l_{ij}).
$$

The minimum is finite and nonnegative, and the leading coefficients of the weights at that order are positive. The main issue is that a fast edge may influence the acceleration on a much heavier slow edge. Simply discarding terms of small mass before comparing orders would be insufficient.

Make an auxiliary system by deleting every fast edge from the force sums defining the $a_i$, keeping all the initial data and equations for $y_{ij}$. Mark this auxiliary solution by a tilde. Each coefficient in $\varepsilon$ of a slow $\widetilde y_{ij}$ and its reciprocal norm is a **polynomial in $s$**. Indeed its leading vector is constant of norm one. At each successive order the right sides use only lower-order coefficients of slow edges because of the factor $h^2$. Taylor expansion at the fixed unit vectors, followed by two integrations in $s$, proves the assertion inductively.

## Why the deleted forces enter too late

Put $w_{ij}=m_i m_j l_{ij}$. We claim for **all** edges that

$$
       \operatorname{ord}\left[w_{ij}(y_{ij}-\widetilde y_{ij})\right]\ge R+2p . \tag{4}
$$

Multiply the difference of the equations by $w_{ij}$. For an incident source edge $ik$ the coefficient factors exactly as

$$
 w_{ij}\, h^2 l_{ij}m_k l_{ik}^2
        = h^2\,m_j l_{ij}^2 l_{ik}\,w_{ik}.
$$

There is the symmetric identity for $jk$. All factors outside $h^2 w_{ik}$ are bounded analytic functions of $\varepsilon$. For a deleted force, $w_{ik}$ has order at least $R$. For a retained force, the difference $f(y_{ik})-f(\widetilde y_{ik})$ is an analytic matrix times $y_{ik}-\widetilde y_{ik}$, by Taylor expansion or integration of the Jacobian on the segment near the common limiting unit vector. It follows by induction on order that every coefficient of the weighted differences below $R+2p$ has second derivative zero in $s$. Each has zero initial value and derivative. This proves (4). The same order bound holds for the weighted differences of reciprocal norms.

The coefficient of order $R$ in (3) must therefore be a polynomial in $s$ plus

$$
 \sum_{\substack{ij\ \mathrm{fast}\\\operatorname{ord} w_{ij}=R}}
 \frac{c_{ij}}{|u_{ij}(0)+s b_{ij}(0)|},\qquad c_{ij}>0. \tag{5}
$$

The polynomial comes from the slow auxiliary solution. The sum is nonempty. Each denominator squared is a quadratic in $s$ with strictly positive leading coefficient. If (3) is constant, (5) must equal a polynomial near zero. On the positive real half-line a first zero of any denominator would give a positive divergence, impossible for a polynomial. If none vanishes there, each summand tends to zero at positive infinity. Then the polynomial must vanish identically, although the sum in (5) is positive at zero. This contradiction gives (1).

## Consequences

If the initial range of distances is $[1,A]$ in the above units, all barycentric velocities have magnitude at most $A C_N$, including those of bodies whose masses approach zero. Thus a sequence of normalized bounded-shape motions has a subsequence with ordinary finite limiting positions and velocities and **possibly zero** limiting masses. The limiting equations are valid on a common short interval. The conclusion does not infer constancy of each massless body's radius.

At any instant even without an upper distance bound, the normalized edge equations with $h=1$ and $|b_{ij}|\le C_N$ have initial values and parameters in a fixed compact set away from all their singularities. In particular the normalized displacements extend holomorphically to a time disk of some radius $c_N\sqrt{d^3/(GM)}$ about that instant. The distance branch near a real unit vector is its analytic square root with positive value there. This disk estimate is uniform in all mass ratios and all ratios of length scales. It makes no assertion of entire continuation.
