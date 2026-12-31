# Two exceptional lengths at a pole of a four-body distance curve

**Claim.** Suppose the complex distance closure has dimension one, and at a place of its normalization exactly two homogeneous lengths vanish, with the other four of maximal pole order. Then the two pairs are disjoint and both corresponding physical lengths are bounded. The limiting normalized Gram matrix has rank exactly two.

As in [the leading-matrix argument](curve-rank.md), use $z$ equal to the reciprocal of a maximal length. There is no rank-three possibility. That argument would require the nonzero normalized edges to form a triangle or a matching. We explain the moving frame for rank two, including the case in which the original solution is spatial at ordinary points. A rank-two limiting Gram matrix has a nondegenerate two-dimensional block after fixed real changes of label basis. Use that block to construct the first two vectors of a bounded normalized frame. The third vector is recovered with its normal coefficient a square root of a bounded Gram expression. Complex orthogonal transformations suffice. At ordinary rank two a frame also uses the cross product of two vectors on the nondegenerate plane. Relative velocities in this frame lie in the finite phase field by the pairings and triple products, as in [the single-edge argument](curve-single.md).

The derivative $\nabla=\delta+\Omega$ is defined by comparing the moving frame to the inertial derivative. It can be computed from the first derivatives of two independent frame vectors in the nondegenerate plane. Their prescribed relative velocities minus their frame derivatives give the images of these two vectors under a unique skew matrix, since the three Gram derivatives agree. This defines the same matrix as in the full-rank frame wherever the latter applies.

Take $\gamma=\max(0,-\nu(\delta z/z),-\nu(\Omega))$, with $h=z^\gamma$. Use the residue constants $\sigma=(h\delta z/z)_0,\ S=(h\Omega)_0$. For a relative vector $x$ and $x_*=(zx)_0$ we have
$$
        (zh^2\nabla^2x)_0=D x_*,
        \qquad D=(S-\sigma\mathrm{Id})(S-(1+\gamma)\sigma\mathrm{Id}).
$$
This follows by the product rule and the constant residue field. The first derivative is bounded on the same scale, with $(zh\nabla x)_0=(S-\sigma\mathrm{Id})x_*$. In particular if $\gamma>0$ then $S,\sigma$ are not both zero.

Two elementary observations about $D$ will be useful. A nondegenerate plane cannot be annihilated by $D$ unless $\sigma=0$ and $S=0$. Indeed, when $\sigma\ne0$, the eigenvalues of a skew matrix are zero and two opposites, so at most a single eigenline is in the kernel of $D$, including when the two roots in its defining polynomial coincide. A nonzero nilpotent skew matrix has no nonzero eigenvalue and its square has degenerate kernel. For $\sigma=0$ a nonnilpotent skew matrix has rank-two square with only a one-dimensional kernel. These facts also show that $D$ always has a null eigenline in any invariant nondegenerate plane when $\sigma\ne0$. For a direct verification write $S$ as the cross product by $p+k n$ with $n$ a unit normal and $p$ in the plane. For plane vectors $x$ the normal component of $Dx$ vanishes exactly when
$$
                   k\,p\cdot x=(2+\gamma)\sigma\, n\cdot(p\times x).
$$
If $p=0$, $D$ preserves both null lines of the plane. Otherwise $p$ is an eigenvector of the plane quarter-turn and is null. The vector $p$ itself spans an invariant line. In this latter case $k=\pm i(2+\gamma)\sigma$. Since $p^2=0$, the eigenvalues of $S$ are $0,\pm(2+\gamma)\sigma$ and $D$ is invertible.

## Adjacent pairs

Suppose the exceptional lengths are 12 and 13. Put $u=q_2-q_1,\ v=q_3-q_1$. Then $u_*,v_*$ are null with nonzero pairing, so they span a nondegenerate plane and the preceding frame applies. In the rescaled Newton equations all other forces are bounded with strictly positive order. The independence of $u_*,v_*$ implies that $h^2/r_{12}^3,\ h^2/r_{13}^3$ are bounded by the bounded rescaled accelerations. Denote the limits by $f,g$. They cannot both vanish. If they did $D$ would annihilate the plane, giving $S=\sigma=0$ and hence $h=1$, impossible by the nonzero potential. The leading equations are
$$
 \begin{split}
 D u_*&=-(m_1+m_2) f u_*-m_3 g v_*,\\
 D v_*&=-m_2 f u_*-(m_1+m_3)g v_*.
 \end{split}
$$
If $\sigma=0$, symmetry of $D$ gives $(m_1+m_2) f=(m_1+m_3) g$, so both coefficients are nonzero. The restriction is invertible since its determinant is $m_1(m_1+m_2+m_3)fg$. But a rank-two square of a three-dimensional skew matrix acts as a scalar on its image, contradicting the off-diagonal entries. If $\sigma\ne0$, a null eigenline forces at least one of $f,g$ to vanish, and therefore $D$ is singular. The preceding observations force the case $p=0$, where both null lines are invariant, forcing both coefficients to vanish. This excludes the adjacent case.

## Disjoint pairs

Take them to be 12 and 34. Write $u=q_2-q_1$, $v=q_4-q_3$ and $w$ for the displacement from the center of 12 to the center of 34. Inertia gives $u_*^2=v_*^2=w_*^2=0$. At least one pair of them has nonzero pairing since the four normalized crossing squares are nonzero. Thus the limiting Gram matrix has rank at least two, and hence exactly two by the full-rank exclusion.

If one physical length has a pole, the other is a unit by the potential. Relabel so $r_{12}$ is the unit and $r_{34}$ has pole order $\lambda\in(0,1)$. Then all internal coefficients are bounded, and $\gamma>0$ would give $D=0$ on the limiting plane, which was excluded. Therefore $h=1$. For $s=r_{34}$ the exact radial equation is
$$
                 (s^2)'''=2(m_3+m_4)(1/s)'+O(z).
$$
For the error bound use the exterior force of order $z^2$, its derivative of order at least two and the vectors $v,\nabla v=O(z^{-1})$ in the bounded frame. If $\sigma\ne0$, differentiation preserves the order of the pole $s^2$, contradicting this equation. Thus $\sigma=0$.

Now $D=S^2$ is symmetric, $D v_*=D w_*=0$, while $D u_*=-(m_1+m_2)(r_{12}^{-3})_0u_*$. If $u_*\ne0$, its pairing with some other limiting vector is nonzero because the limiting plane is nondegenerate. This contradicts symmetry and the two different eigenvalues. If $u_*=0$, the plane is killed by $D$, so $S=0$. In this case $\nabla$ strictly increases the order of every vector in the frame, since both $\delta z/z$ and $\Omega$ have positive order. Apply the unscaled equation
$$
             \nabla^2 u=-(m_1+m_2)r_{12}^{-3}u+O(z^2).
$$
The order of $u$ is at most zero by its nonzero limiting physical square. The right side has precisely that order, contradicting strict increase. This proves boundedness of both physical lengths.
