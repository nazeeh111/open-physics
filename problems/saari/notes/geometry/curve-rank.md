# Full-rank poles on a four-body distance curve

**Claim.** Suppose the complex signed length closure of a four-body spatial constant-inertia motion is a curve. Consider any place where some lengths have poles. Normalize lengths by dividing by one of maximal pole order. If the limiting normalized Gram matrix has rank three then exactly one of the following possibilities remains.

* The nonzero normalized edges form a triangle. The mass of the fourth body equals one ninth of the total mass, or the three masses on the triangle are equal.
* The nonzero normalized edges form a matching, meaning two disjoint pairs. At least one of those two pairs consists of equal masses.

In particular, for distinct masses with no mass equal to one ninth of the total, every pole on the distance curve has limiting rank at most two. Pole means a pole of a meromorphic function on the normalization of the algebraic curve. The argument does not assume that physical time itself is meromorphic there.

## The leading matrix equation

Use the [reduced phase field and moving frame](two-zeros.md) with the reciprocal $z$ of a length of maximal pole order. Use mass-normalized labels
$$
       n=(\sqrt{m_i/M})_{i=1}^4,\qquad
       E=n^\perp,\qquad d_{ij}=e_i/\sqrt{m_i}-e_j/\sqrt{m_j}.
$$
Regard the centered positions as a map $X$ from $E$ to physical space, initially defined on four labels by the columns $\sqrt{m_i}q_i$. Thus $Xd_{ij}=q_i-q_j$. In any real orthonormal basis of $E$, Newton's equation reads
$$
  \nabla^2 X=-X A,\qquad
  A=\sum_{i<j} m_i m_j r_{ij}^{-3} d_{ij}d_{ij}^{\mathsf T}.
$$
Both Gram matrices have trace $I$. The six symmetric rank-one forms in $A$ are linearly independent. Indeed their extensions by zero on $n$ have the $(i,j)$ off-diagonal entries supported only on the corresponding pair.

Pass to any place in the finite phase and frame field over this place. Let $h=z^\gamma$ be the time factor defined there. Since the residue field is now just $\mathbb C$, $h\delta$ sends every bounded scalar to an element of positive order or zero. Define
$$
       \sigma=(h\delta z/z)_0,\quad S=(h\Omega)_0,\quad
       X_0=(zX)_0,\quad Z=X_0 X_0^\mathsf T,
$$
where zero subscripts denote reduction. Here $X_0$ is invertible, $S$ is skew and $\operatorname{tr} Z=0$. Applying the derivative in the moving frame twice gives
$$
 \begin{split}
 (zh\nabla X)_0&=(S-\sigma\,\mathrm{Id})X_0,\\
 (zh^2\nabla^2X)_0&=D X_0,\qquad
 D=(S-\sigma\,\mathrm{Id})(S-(1+\gamma)\sigma\,\mathrm{Id}).
 \end{split}
$$
The second factor uses $\delta(zh)/(zh)=(1+\gamma)\delta z/z$. Boundedness of the acceleration and invertibility imply $h^2 A$ is bounded. Independence then gives finite coefficients $k_{ij}=(h^2/r_{ij}^3)_0$. Write $A_0=(h^2 A)_0$, so $D X_0=-X_0 A_0$. In particular
$$
                           D Z=Z D^\mathsf T.                     \tag{1}
$$

Set $s_{ij}=(z^2r_{ij}^2)_0$. These satisfy $\sum m_i m_j s_{ij}=0$. At least one is nonzero by normalization and hence at least two are nonzero. Whenever $s_{ij}\ne0$, $k_{ij}=0$. Conversely some $k_{ij}$ must be nonzero. If $\gamma=0$, this follows from fixed nonzero $U$ and boundedness of the six inverse cubes. If $\gamma>0$, the time normalization gives $(S-\sigma\,\mathrm{Id})X_0\ne0$. For $\sigma\ne0$, $D$ acts by the nonzero scalar $(1+\gamma)\sigma^2$ on the kernel of $S$. For $\sigma=0$, a nonzero three-dimensional skew matrix cannot have square zero. Consequently $A_0\ne0$.

## The drift cannot vanish

If $\sigma=0$ then $D=S^2$. A nonzero skew matrix in dimension three is the cross product by a vector $a$, and $S^2=aa^\mathsf T-(a\cdot a)\mathrm{Id}$. If $a^2=0$, the symmetric matrix $A_0$ has rank one and is nilpotent. Its extension by zero on $n$ is proportional to $vv^\mathsf T$ with $v\in E$ nonzero and null. Nonzero off-diagonal entries then occur on all pairs of the support of $v$. That support cannot have three members. Such a triple would give three null edges, hence two independent orthogonal null vectors under the invertible map $X_0$, impossible in dimension three. A two-member support in $E$ lies on the complexification of a real line and is not null.

If $a^2\ne0$, then $A_0$ has a nonzero double eigenvalue and a simple zero eigenvalue. As a matrix on four labels it is proportional to $\mathrm{Id}-nn^\mathsf T-vv^\mathsf T$ for a unit vector $v\in E$ spanning its kernel in $E$. Put $t_i=v_i/\sqrt{m_i}$. Comparing off-diagonal entries gives $t_i t_j=-1/M$ whenever $s_{ij}\ne0$. The squared-length identity for centered coefficients gives
$$
         (X_0v)^2=-\sum_{i<j} m_i m_j t_i t_j s_{ij}=0 .
$$
But $X_0v$ spans the nonisotropic axis of $S$, a contradiction.

## A spectral restriction for nonzero drift

Now $\sigma\ne0$. If $S=0$, $A_0$ is a nonzero scalar on $E$, giving nonzero coefficients on all six edges, impossible. If $S$ is nilpotent, or if its three eigenvalues have distinct images under
$$
                 d(x)=(x-\sigma)(x-(1+\gamma)\sigma),
$$
then $S$ is a polynomial in $D$. This follows by interpolation for three distinct eigenvalues. In the nilpotent case use $S^3=0$ and $d'(0)\ne0$ to invert the polynomial modulo the third power. In either case (1) implies $S Z+Z S=0$. For $S$ the cross product by $a$, the left side is the cross product by $(\operatorname{tr} Z)a-Za$. This is impossible since $\operatorname{tr} Z=0$ and $Z$ is invertible.

The nonzero eigenvalues of $S$ are opposite. Their images cannot coincide, so one must have the same image as zero. These eigenvalues are therefore $\pm(2+\gamma)\sigma$. The eigenvalues of $A_0$ are $b,b,bR$ with
$$
      b=-(1+\gamma)\sigma^2,\qquad
      R=\frac{(3+\gamma)(3+2\gamma)}{1+\gamma}
        =9+\frac{2\gamma^2}{1+\gamma}\ \ge9 .
$$
The symmetric matrix $A_0$ is diagonalizable. Its extension to all labels has the form
$$
     A_0=b(\mathrm{Id}-nn^\mathsf T+(R-1)vv^\mathsf T),\qquad
     v\in E,\quad v^\mathsf T v=1 .
$$
Write $t_i=v_i/\sqrt{m_i}$ and $c=1/[M(R-1)]>0$. The off-diagonal entries give
$$
               k_{ij}=b(1/M-(R-1)t_i t_j).
$$
Thus every nonzero $s_{ij}$ requires $t_i t_j=c$.

Conversely a zero $s_{ij}$ requires $t_i\ne t_j$. To see this, $X_0v$ belongs to a nonzero eigenspace of the skew matrix $S$ and hence is null. The space $v^\perp\cap E$ maps under $X_0$ to the span of the nonisotropic axis and the opposite null eigenline of $S$. On this two-dimensional label space the Gram restriction therefore has rank one, and its trace is zero since the full trace and $(X_0v)^2$ vanish. A symmetric rank-one form of trace zero on a nondegenerate plane is a scalar times the square of a null linear form. Its zero set is an isotropic line. If $t_i=t_j$, then $d_{ij}\in v^\perp\cap E$ and is real of positive square. Its image cannot be null. This proves the assertion.

In the graph of nonzero $s_{ij}$, two edges sharing an endpoint force equal $t_i$ at their two other endpoints because $c\ne0$. Those endpoints must then be adjacent as well. Each component is a clique. Since at least two but fewer than six edges occur, the graph is a triangle or a matching.

## The triangle

The three outer $t_i$ on the triangle are equal. The three nonzero $k_{ij}$ on the complementary star are therefore equal. The corresponding star matrix has eigenvalues $m_{\rm center} k$ twice and $M k$ once. This follows by using the central differences as coordinates, or by applying the label matrix to the outer zero-mean subspace and its orthogonal complement in $E$. Hence $M/m_{\rm center}=R$. If $\gamma=0$ this gives $M=9m_{\rm center}$. If $\gamma>0$, the three leading reciprocals after multiplication by $h^{2/3}$ have the same nonzero cube. Fixed potential forces their weighted sum to vanish. The weights are positive and the three possible phases are the cube roots of unity. Both real and imaginary parts then require all three outer masses equal.

## The matching

Take the nonzero edges to be 12 and 34. Put
$$
 P=m_1m_2,\quad Q=m_3m_4,\quad A=m_1+m_2,\quad B=m_3+m_4,\quad
 x=s_{12},\quad y=s_{34}.
$$
Then $Px+Qy=0$. The vectors of the two edges and the difference of their geometric midpoints are pairwise orthogonal, of squares $x,y,-(x+y)/4$, respectively. This follows by expanding the four zero crossing squares. Full rank gives $x+y\ne0$, so after interchanging the pairs assume $Q>P$.

Write $G=X_0^\mathsf T X_0$ on $E$. Its restriction to $v^\perp\cap E$ is singular, hence $v^\mathsf T G^{-1}v=0$ by the cofactor formula in an orthonormal basis containing $v$. Equivalently the vector $(X_0^\mathsf T)^{-1}v$ is null. Its pairings with the limiting position vectors are $t_i$. Computing its square in the orthogonal midpoint coordinates above gives
$$
 \frac{(t_1-t_2)^2}{x}+\frac{(t_3-t_4)^2}{y}
       -\frac{(t_1+t_2-t_3-t_4)^2}{x+y}=0 .
$$
Put $u_i=t_i/\sqrt c$, so $u_1u_2=u_3u_4=1$. Write $T_1=u_1+u_2$, $T_2=u_3+u_4$. The last identity becomes $(y T_1+x T_2)^2=4(x+y)^2$. Changing the sign of $v$ if needed, we obtain
$$
       T_1=2+Q\zeta,\qquad T_2=2+P\zeta
$$
for a common $\zeta$. Since $\sum m_i u_i=0$ and $\sum m_i u_i^2=M(R-1)$, the weighted sum $L=m_1u_1+m_2u_2=-(m_3u_3+m_4u_4)$ satisfies $L(T_1-T_2)=MR$. Thus $\zeta\ne0$ and $L=N/\zeta$ with $N=MR/(Q-P)$.

Now $L^2-A T_1 L+A^2+P(T_1^2-4)=0$ by $u_1u_2=1$. The second pair gives the corresponding equation with $-L,B,Q,T_2$. Subtract and multiply by $\zeta$ to obtain
$$
  PQ(Q-P)\zeta^3+
       [A^2-B^2-(A Q+B P)N]\zeta-2MN=0.                          \tag{2}
$$
All roots are real. To check the discriminant, set
$$
      r=\sqrt{P/Q}\in(0,1),\qquad
      a=A/(2\sqrt Q)\ge r,\qquad d=B/(2\sqrt Q)\ge1,
$$
and $l=R-1+r^2$, $m=1+(R-1)r^2$. Nonnegativity of the discriminant in (2) is equivalent after cancellation of positive factors to
$$
              4(la+md)^3\ge27 R^2 r^2 (1-r^2)^2(a+d).            \tag{3}
$$
Use $4(X+Y)^3\ge27XY^2$ for nonnegative $X,Y$. If $r\ge2/(R-2)$, take $X=m(a+d)$ and $Y=(R-2)(1-r^2)a$. This gives (3) because $m(R-2)^2\ge R^2$. If $r<2/(R-2)$, the quotient $(la+md)^3/(a+d)$ increases in $a$ since $l>m$. At $a=r$ it increases in $d$ because
$$
             2m(r+d)-(R-2)(1-r^2)r>0 .
$$
Reducing to $a=r,d=1$, (3) is just $4(X+Y)^3\ge27XY^2$ with $X=(1-r)^2$ and $Y=Rr$.

It follows that $T_1,T_2,L$ are real. If neither pair has equal masses, then within each pair the ordinary sum and the mass-weighted sum determine both $u_i$ by an invertible real linear system. Hence all four $u_i$ are real. Since their pair products are one, each $T_j$ is either at least two or at most minus two. By the common sign of $Q\zeta$ and $P\zeta$ both sums must have the same sign. Thus all $u_i$ have the same sign, contradicting the vanishing weighted sum. This proves the matching restriction.
