# Two fixed real patterns allow the physical plane to move

**Theorem.** Take arbitrary positive masses in three dimensions, and a collision-free Newtonian motion on a nontrivial interval. Suppose the centered positions have the form
$$
 q_i(t)=a_i x(t)+b_i y(t)
$$
for two fixed **real** lists of coefficients and two vectors in physical space. If the scalar inertia is constant, the solution is a relative equilibrium.

This includes every three-body solution and configurations of arbitrary size tethered to two independent linear combinations in the space of body labels. The instantaneous span of the physical vectors can be a moving plane. Merely being coplanar at every time does not impose the fixed coefficient lists. The theorem differs from the [December planar theorem for two complex patterns](https://github.com/tomato414941/truth-mines/pull/740). That theorem allows complex coefficients and fixes a physical plane. We work with real coefficients and spatial accelerations. The argument below is a mathematical proof for review.

## Reduction to a curve

Normalize gravity to one by the time unit. Constant inertia gives constant positive potential and kinetic energy, by the virial and energy identities. Analyticity propagates constancy to the maximal collision-free interval. Uniform phase bounds and a positive lower distance bound from the potential give global continuation.

If the configuration is persistently collinear, write the centered positions as $s_i(t)e(t)$ with $e$ a unit vector in the direction of a fixed oriented pair. Use the component of acceleration perpendicular to the line. It gives
$$
  2s_i'e'+s_i(e''+|e'|^2 e)=0 .
$$
Multiply by $m_i s_i$ and sum. Inertia is constant, so the parenthesized vector vanishes. Wherever $e'\ne0$, every $s_i'$ vanishes, and analyticity fixes all distances. If $e'=0$ identically, a fixed line results. The second derivative of the positive potential on that line is the sum of its nonnegative velocity Hessian term and the squared mass norm of acceleration. The latter is positive because the mass pairing of position and acceleration is $-U<0$. This contradicts constant potential. Thus in the rest of the proof we can use an interval with two independent physical vectors.

The coefficient lists must then be centered and independent. Choose a mass-orthonormal basis of their span, still denoted by $a,b$. Denote by $X$ the physical matrix with columns $x,y$, by $B=X^{\mathsf T}X$ its Gram matrix and by $I=\operatorname{tr}B>0$ the inertia. Write each edge vector as a positive multiple of $Xp$ up to sign, where $p$ is a real unit vector in the coefficient plane. Merge parallel directions, including antipodal ones. For the finite set of resulting lines choose one representative each. Projection of Newton's equations onto the two mass-orthonormal lists gives
$$
 U=\sum_p w_p/r_p,\qquad r_p^2=p^{\mathsf T}Bp,\qquad
 X''=-X\sum_p w_p r_p^{-3}pp^{\mathsf T}.
$$
Here $w_p$ is the sum of $m_i m_j$ divided by the positive edge multiplier over the merged class. All are positive. Projection is valid even if arbitrary initial data in the two-mode space would leave that space. The assumed trajectory stays in it.

The fixed trace leaves two free entries for $B$. The potential is a nonconstant algebraic function on this plane. For example, the positive branch has positive second derivative along any line where one of the measured squares changes, and one can choose such a line through a positive definite $B$. More invariantly, on the complex affine trace plane each distinct $r_p^2$ is a nonconstant affine linear polynomial with distinct zero line. Their square classes are independent by taking orders along those lines, so adjoining all the square roots produces a field on which $U$ cannot be constant. The directions span the coefficient plane because the centered coefficient lists are independent. If only two orthogonal directions occur, all coefficient points would form a set whose pairwise differences lie in two orthogonal lines. Three noncollinear points cannot have that property. Thus at least two of the measured linear parts on the trace plane are independent.

Suppose some distance varies. All these variables therefore have joint algebraic dimension one, where dimension means transcendence degree over the complex constants. Indeed the potential relation cuts the dimension from two to at most one and a varying analytic germ is transcendental over the constants. We record why the mixed scalar products of $X,X'$ also belong to a finite extension of this curve field.

## Velocities do not supply a free parameter

At a real, rank-two configuration choose a real orthogonal frame so that the coordinates of $X$ are algebraic in $B$ (ordinary triangular factorization, with a zero third row). Apply it also to the instantaneous velocity $V=X'$ without differentiating the frame. Each time derivative of $U$ is a rotational scalar polynomial in the six entries of $V$ with coefficients algebraic in these position data. Its highest possible homogeneous part, in degree equal to the derivative order, is the same derivative of the free-line potential at zero for $X+sV$. This follows by differentiating the position dependence, since differentiating a velocity instead lowers the degree.

The common zero set of all these top homogeneous parts over the complex numbers contains only $V=0$. Indeed otherwise the free-line potential would be constant. Continue the square roots along a ray avoiding their finitely many zeros. Terms with nonconstant squared lengths vanish at infinity, and those with constant squares keep their positive initial values. Positivity at zero forces all the squared lengths to be constant. All velocity differences are then null in the complex bilinear metric. The span of those differences is totally isotropic by polarization, so it has dimension at most one in three dimensions. If a nonzero common null vector occurs, the first derivatives of the squared distances force all differences between distinct velocity groups to be orthogonal to it. These differences span the position differences, by subtraction through another group. The orthogonal complement of a real rank-two plane has no nonzero complex null vector. Thus all velocities coincide, and centering makes them zero.

By projective compactness a finite set of these homogeneous equations has no common projective zero already at this real configuration. The locus of coefficients permitting such a zero is Zariski closed by projectivity. Hence there is no such zero over the generic point of the local algebraic position branch either. Homogenizing the corresponding full derivative equations now gives an affine velocity fiber missing the hyperplane at infinity. Such a fiber is finite, since every positive-dimensional projective variety meets a hyperplane. Thus the entries of $V$ in the chosen frame are algebraic over the position field. In particular the field generated by $B,r_p$ and all scalar products among the columns of $X,X'$ has transcendence degree one. It is preserved by differentiation by the displayed force law. This is the finite-fiber argument of [Mitra and Cao](https://arxiv.org/html/2612.01111v2) adapted to a real rank-two configuration in three dimensions.

## The clock at a complex zero

Work on the smooth projective curve of this last field. A varying signed length has a zero. At any such zero another length must vanish by constancy of $U$. Two independent vanishing directions $p,q$ cannot be orthogonal, since then $I=r_p^2+r_q^2$ there. The two squares and the trace therefore determine a **finite** $B$ by linear algebra, even if a pole was initially allowed. A nonzero homogeneous quadratic in two variables has at most two projective null lines. Thus exactly two lengths vanish and all others are units. Put $z=r_p$, $r=r_q$, $\rho=w_q/w_p$ and orient $p,q$ so $d=p\cdot q>0$. Constant potential gives $r=-\rho z(1+O(z))$. The expansions are Puiseux series in $z$, meaning convergent local series after taking a finite root of $z$. All products here use the complex bilinear extension.

Use $u=Xp$, $v=Xq$, $P=u^2=z^2$, $Q=v^2/\rho^2=z^2+O(z^3)$, $C=u\cdot v$, $K=u'\cdot v-u\cdot v'$. In particular
$$
 C=\frac{P+\rho^2 Q-(1-d^2)I}{2d}=C_0+O(z^2),\qquad C_0\ne0.
$$
Let $\nu$ denote lowest exponent, with $\nu(z)=1$, and put $h=\nu(z'/z)$. The prime denotes physical time differentiation, which on this field equals $z' d/dz$. It increases the order of a term of nonzero order by exactly $h$. On a unit one first subtracts its constant term. The number $h$ is finite since $z$ varies.

Set $f=z^{-3}$, $g=-\rho^3/r^3=f(1+O(z))$, $a=w_p$, $b=w_q/\rho^3$, $\kappa=bd$. In this basis the exact equations have the form
$$
 u''=-af u+\kappa g v+R,\qquad
 v''=bg v-ad f u+S .
$$
Both $R$ and $S$ are linear combinations of $u,v$ with regular coefficients from the other lengths, each a constant plus $O(z^2)$ since $B=B_0+O(z^2)$. In particular
$$
 K'=-(af+bg)C+\kappa g v^2+ad f u^2+R\cdot v-u\cdot S .
$$
Thus $\nu(K')=-3$. If $h=-3$ this is impossible, because differentiation annihilates the coefficient of exponent zero. If $h<-3$, $K$ is bounded. If $h>-3$, then $\nu(K)=-3-h$.

Differentiating the squares three times gives
$$
\begin{aligned}
 P'''&=2\kappa[g'C+g(2C'+K)]-2a(f'P+2fP')+R_1,\\
 Q'''&=-2\kappa[f'C+f(2C'-K)]+2b(g'Q+2gQ')+S_1 .
\end{aligned}
$$
Here $R_1=2u\cdot R'+6u'\cdot R$ and $S_1=(2v\cdot S'+6v'\cdot S)/\rho^2$. Their orders are at least $\min(2+h,\nu K)$ by writing each mixed product in terms of $P',Q',C',K$. These identities use $ad=\rho^2\kappa$.

* For $h<-3$, the order of $P'''$ is $2+3h$, since none of the three successive leading powers disappears. All terms on its right have order at least $h-3$, strictly higher.
* For $-3<h<-1$, subtract the two equations. The term $2\kappa (f+g)'C$ has order $h-3$ with nonzero leading coefficient. The $K$ term has order at least $-5-h$ since $g-f=O(z^{-2})$. This is strictly higher, as are all other terms. The left side has order at least $3+3h>h-3$.
* For $h\ge-1$, add the equations. The term $2\kappa(g+f)K$ has order $-6-h$. The derivative term involving $(g-f)'$ has order at least $h-2$, strictly higher, and all other terms on both sides have higher order as well. In particular the left side has order at least $2+3h$.

The three contradictions and the excluded logarithmic case exhaust the possible clocks. Therefore all distances are constant. The [fixed-distance theorem](continuation/entire.md) gives a single constant angular velocity vector in the barycentric frame.
