# A spatial reduction for a moving line

The [27 December 2026 preprint by Vamshi Jandhyala](https://hexagonmath.org/2612.09343v1) studies planar motion of at least five bodies when all but one remain on a moving line. Its Theorem 1 is a proposed proof. Its Theorem 2, which adds a collinear instant, is the part reported as Lean-verified. Here is a way of reducing the corresponding spatial motion to the fixed-plane question. It works also for four bodies and needs no planar rigidity result for the reduction itself.

**Proposition.** Take a collision-free Newtonian solution on an interval with nonempty interior in three-dimensional space. Suppose $N\ge4$, all masses are positive, inertia is constant, and a fixed set of $N-1$ bodies remains collinear. Then the barycentric motion lies in a single fixed plane. If the exceptional body is off the line on an interval, the plane is that of the line and the exceptional body there. In particular the claimed planar conclusions transfer with exactly the status of the respective planar arguments.

**Proof.** Work in the inertial frame of the full center of mass. Write the positions of the line group as $Q+s_i e$, with $Q$ the group center, $e$ the oriented unit vector of a fixed pair and $\sum m_i s_i=0$. Write the exceptional position as $Q+A e+H$ with $H\perp e$. Normalize $G=1$. If $H$ vanishes identically use the collinear calculation at the beginning of [the two-pattern proof](two-modes.md) and [fixed-distance rigidity](continuation/entire.md). Otherwise work on an open interval where $H\ne0$. With $m$ the exceptional mass and $\perp$ denoting projection normal to the line, Newton gives
$$
 Q''_\perp+2s_i'e'+s_i e''_\perp
   =mH\big((A-s_i)^2+|H|^2\big)^{-3/2}.
$$

Suppose $e'$ and $H$ are independent at some time, hence on a smaller interval. Projection along a normal direction annihilating $H$ gives $s_i'=\lambda s_i+\mu$ and centering gives $\mu=0$. Thus $s_i=b c_i$ with $b>0$ and constant distinct $c_i$. Projection along a normal annihilating $e'$ gives
$$
 f_i=((a-c_i)^2+d^2)^{-3/2}=F+L c_i,\qquad a=A/b,\quad d=|H|/b.
$$
The three or more distinct $c_i$ cannot be equidistant from $a$, so $L\ne0$. Along the line the acceleration equations, multiplied by $b^2$, say that the list
$$
 g_i+m(a-c_i)(F+Lc_i),\qquad
 g_i=\sum_{j\ne i,\ j\ \mathrm{on\ line}}m_j(c_j-c_i)/|c_j-c_i|^3
$$
is affine in $c_i$. Take any three ordered $c_i$. The second divided difference, meaning the leading coefficient of the interpolating quadratic, gives $L=[c_1,c_2,c_3]g/m$, a constant. But $[c_1,c_2,c_3](F+L c)^{-2/3}=1$. On the interval of admissible $F$ the derivative of the left side is strictly negative, since the second derivative in $c$ of $-\tfrac23(F+Lc)^{-5/3}$ is negative. Thus $F$ is constant. Recover $a,d$ from any two of the normalized squared distances. Every distance is now a fixed multiple of $b$, so inertia fixes $b$. Fixed distances imply uniform rotation in a fixed plane, incompatible with independent $e',H$. Indeed the plane contains both of them in the one-dimensional subspace normal to $e$.

Consequently $e'$ is always parallel to $H$ on this interval. It cannot vanish throughout it, since then the perpendicular equations make all distances to the exceptional body equal. On a smaller interval with $e'\ne0$, subtract two perpendicular equations to see that $e''$ lies in the span of $e,e'$. The unit normal $(e\times e')/|e'|$ is therefore constant. Both $H$ and $e$ lie in this fixed plane, and centering puts $Q$ there too. Real analyticity extends the same plane to the whole connected time interval. This proves the reduction.

If the collinear subset was allowed to vary, finitely many analytic vanishing conditions cover the interval. One fixed subset then works identically. For each subset use the sum of squared triangle areas within it and apply the identity theorem.
