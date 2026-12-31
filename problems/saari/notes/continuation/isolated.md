# Single-valued isolated singularities

**Conditional four-body theorem.** Suppose the Cartesian positions of a real constant-inertia Newtonian four-body motion in three dimensions have a single-valued holomorphic continuation to the complex plane minus a closed countable set. Then the motion is a relative equilibrium.

The additional hypothesis is significant. This proof does not rule out a branch point, nontrivial monodromy, or a perfect set of nonremovable singularities. The main point below is that any isolated singularity on a single-valued branch is removable.

Use [the entire trajectory argument](entire.md) and [the pole argument](hidden-poles.md), with their notation and with $G=1$. Center the positions, take complex bilinear products, and let $t=0$ be the isolated singularity. Write $I>0$ for the constant mass trace of the position Gram matrix and $H>0$ for the constant positive real potential continued from the original motion. All local statements concern germs connected to the original real interval by analytic continuation. The positive real values of each length and of each mass enter repeatedly. In particular a sign change of any nonempty subset of length germs around a loop would force a vanishing subsum of the potential, impossible on continuing back to the real interval. Thus all lengths are single-valued and holomorphic on the punctured disk, even at zeros of squared lengths.

## Lengths are meromorphic at the puncture

At **ordinary** points of the punctured disk the zero graph and derivative proof in [the entire trajectory argument](entire.md) is local. Every vanishing-distance event is a triangle with equal orders, at most three triangles are possible, and for any choice of one private edge for each active triangle the functions
$$
 u_e=r_e/\prod_{T\ni e} x_T
$$
are holomorphic without zeros, where $x_T$ is the private length. At every event of order $l$, all $u_e'/u_e$ vanish to order at least $l$. Use only the triangles that occur on this punctured disk.

If a nonconstant $u_e$ occurs, the growth proof there, applied with $z=1/t$, shows all lengths are meromorphic at infinity in the $z$ variable. Here are the modifications for an exterior disk. Any holomorphic function $f\not\equiv0$ on that disk can, outside a slightly larger disk, be written
$$
 f(z)=F(z) z^k e^{h(1/z)}
$$
with $F$ entire, $k$ integral and $h$ regular at zero. Indeed, choose an entire Weierstrass product for the exterior zeros, divide it out, remove the winding number by a power of $z$, and split the Laurent expansion of the resulting logarithm into its entire and negative parts. The same argument applies to meromorphic functions using a quotient of products. Hence Jensen's formula on the exterior disk holds with an error $O(\log R)$ when counting only zeros and poles outside a fixed circle. Use $T(R)=2+\sum m(R,F_j)$ for the entire factors of the lengths. The circle estimates for logarithmic derivatives of the entire factors apply unchanged, since each factor $z^k e^{h(1/z)}$ contributes bounded logarithmic derivatives there. In the graph argument a vanishing subsum of positive weighted squares is impossible by continuation to the original real interval. The same conclusion $T(R)=O(\log R)$ along arbitrarily large radii makes each entire factor polynomial.

If all $u_e$ are constant, the private lengths again give an algebraic set of dimension at most one. If the image is not a point, pass to the normalization of its irreducible algebraic curve. Conjugation preserves the curve by continuation to the real interval. As in the entire argument, the points removed from the compact normalization are the poles of coordinates, none is real, and there cannot be just one conjugate pair. Otherwise all nonconstant lengths would have poles at both and the identity for $H$ would be impossible. Thus there are at least four punctures. The big Picard theorem for a punctured compact Riemann surface of negative Euler characteristic extends the map from a punctured disk into the compactification. Equivalently, in the hyperbolic metric the images of small circles around zero have lengths tending to zero by Schwarz–Pick. If their free homotopy class is trivial, a lift to the disk extends by boundedness. If nontrivial, those circles must leave every compact set since injectivity radius is bounded below on compacts. The image therefore approaches one puncture and extends in a bounded local coordinate. Thus in this case too the lengths are meromorphic.

## Reduction to three formal rows

The remaining issue is whether the positions themselves can be essential while the lengths are meromorphic. Use the mass metric on the three-dimensional centered label space and a fixed real orthonormal basis there. If $X$ is the position matrix and $V=X'$, then
$$
 X''=-X B,\qquad Q=X^T X,\qquad
 (X^T V-V^T X)'=[B,Q],\qquad
 2V^T V=Q''+BQ+QB .
$$
Here $B$ is the symmetric force operator of [the pole argument](hidden-poles.md). It and $Q$ are meromorphic by the length result. A single-valued primitive of a meromorphic germ is meromorphic, so the entire block Gram matrix of $[X\ V]$ is meromorphic.

We give details of the local linear algebra, using formal Laurent series in some finite root of $t$, also called Puiseux series. Orders are rational, with $\operatorname{ord}0=+\infty$. Differentiation is formal and lowers order by at most one. All changes before the final diagonalization below use convergent germs.

Take the real spatial span of the positions and velocities at an ordinary real time. The equations preserve this span, and its dimension is the row rank of $[X\ V]$ since the linear first-order equation for these rows is invertible under continuation. Work in an orthonormal basis of that span. Factor
$$
 [X\ V]=O R,\qquad O^T O=1,
$$
where $R$ has meromorphic entries after at most finite ramification. For example, choose independent columns and orthogonalize by their Gram products, taking square roots of meromorphic germs. Pivots can be chosen nonzero as germs because the original data are real and the chosen columns can be taken independent at a real point. The resulting orthogonal frame has connection $P=O^{-1}O'$, skew for the constant spatial form. The equation
$$
 R'+P R=R\begin{pmatrix}0&-B\\1&0\end{pmatrix}
$$
shows that $P$ is meromorphic on this finite cover, by inverting a full-rank submatrix of $R$.

If $P$ has order at least $-1$, radial integration of $O'=OP$ bounds the frame by a power of $|t|^{-1}$, uniformly over a finite turn on the cover. This makes the single-valued positions meromorphic. If the span has dimension one there is nothing more to do. In dimension two the skew algebra is diagonal in a null basis. In dimension three, if a leading coefficient of order below $-1$ is not semisimple, we can choose a constant null basis, with form $2xy+h^2$ in the order $x,h,y$, in which
$$
 P=\begin{pmatrix}a&b&0\\ c&0&-b\\0&-c&-a\end{pmatrix},
 \qquad \operatorname{ord} b<\operatorname{ord}a,\operatorname{ord} c .
$$
Indeed a nonzero nilpotent skew matrix kills a null line, which can be made the first axis. Replacing $O$ by $O U$ transforms $P$ to $U^{-1} P U+ U^{-1}U'$. Taking $U=\exp(\xi N)$, with $N$ the coefficient of $c$ in the displayed matrix and $\xi=-a/b$, kills the diagonal and keeps $b$ unchanged. A subsequent $U=\operatorname{diag}(t^d,1,t^{-d})$ balances the orders of $bt^{-d}$ and the new $ct^d$, adding only a simple diagonal pole. If the new $c$ is zero, instead make $bt^{-d}$ of order at least $-1$. This leaves either a connection of order at least $-1$ or a semisimple leading matrix with three distinct eigenvalues.

In the latter case diagonalize the leading matrix in a constant null basis. A formal orthogonal gauge tangent to the identity now diagonalizes the connection to all orders. Explicitly, if the leading matrix is $t^{-m}P_0$ with $m>1$, remove the off-diagonal coefficient at order $-m+\delta$ by $\exp(t^\delta S)$ for a constant off-diagonal skew matrix $S$. The map $[P_0,S]$ is invertible on off-diagonal skew matrices. The derivative term has order $\delta-1>-m+\delta$. Iterating in the discrete order lattice yields a well-defined formal product. No convergence claim for this last gauge is needed.

Thus if the positions are not meromorphic we have formal position rows $x,y,h$ with the same Gram products and derivatives given by
$$
 D_x=\partial_t+\omega,\qquad D_y=\partial_t-\omega,\qquad D_h=\partial_t,
 \qquad \omega\sim\omega_0 t^{-m},\quad m>1.
$$
Each row $u$ satisfies $D_u^2 u=-Bu$ in column notation. In dimension two put $h=0$. The other rows are nonzero since a vanishing position row would also make the velocity row zero. The position Gram is $xy^T+yx^T+hh^T$ in label coordinates. The Wronskian
$$
 \langle x,D_y y\rangle_m-\langle D_x x,y\rangle_m
$$
is constant by differentiation, and the corresponding mixed Wronskians with $h$ vanish, because their covariant derivatives are zero and no nonzero Puiseux series solves $(\partial_t\pm\omega)f=0$. In particular, if the leading labels of $x,y$ are not orthogonal, the sum of their orders is $m$.

## The largest-order graph

Let $r=2m>2$. There must be a zero of a distance, since otherwise the row equation cannot balance the leading $\omega^2$ term. As in [the pole argument](hidden-poles.md), let $L\ge1$ be the largest vanishing order of the lengths, $p=3L$, $G_*$ its graph and $B_0=(t^p B)(0)$. At least two edges belong to $G_*$, and not all six do. We have $r\le p$. The leading labels $a,b$ of $x,y$ lie in the kernel of $B_0$ if $r<p$, and in the eigenspace of $\nu=-\omega_0^2\ne0$ if $r=p$. The leading label of $h$, when present, is in the kernel. Set $s=\operatorname{ord}x+\operatorname{ord}y$.

We use a small graph observation when $r=p$. If
$$
 (a_i-a_j)(b_i-b_j)=0\quad\text{for every edge of }G_*,
 \tag{A}
$$
then $G_*$ must be a four-cycle with the two sets of unequal edges opposite. To verify this, each nonzero eigenlabel has nonempty unequal-edge support and is zero at every vertex outside that support. It cannot be supported on a single edge when a neighboring edge is present, since it would have to be nonzero at both endpoints and equal to zero at the adjacent outside vertex. Two isolated edges do allow disjoint supports, but the two nonzero eigenvalues would have to coincide, impossible since cancellation in $H$ gives opposite real ratios of their signed leading lengths and hence of their two eigenvalues. A triangle forces one label constant there and leaves at most a pendant edge for its support. The complete graph minus one edge has two triangles. If their constant labels differ, each label varies only at one vertex, impossible for a centered eigenlabel since a vertex outside its support has value zero. The remaining graphs with at most three edges are excluded by the same support count. On a four-cycle each support has size two. Adjacent supports would make each label constant on three vertices, one outside its support. Thus the supports are opposite.

In this four-cycle case the leading edge coefficients of the Laplacian are a common complex factor times positive reals. Indeed each support is a matching and the two values across each of its edges are forced by the eigenvalue equation to have opposite mass-weighted sum. The corresponding edge Laplacian weight is $\nu m_i m_j/(m_i+m_j)$. Thus $B_0$ has rank three. Also $\langle a,b\rangle_m=0$ by (A) and the common nonzero eigenvalue. In a planar configuration with $h=0$ and $s\le0$, this is impossible. Dividing $x,y$ by their leading powers, their differences on the two edges of the other support vanish to order at least $2L-s$ by the squared-length equations. Being centered, each normalized row therefore agrees modulo $O(t^{2L-s})$ with a scalar multiple of its leading label. This makes $I=O(t^{2L})$.

These observations already exclude rank three of $B_0$. It requires $h=0,r=p$, and $s\le0$ by the mass trace, so (A) holds.

### Rank two, with $r<p$

All leading labels lie on the same kernel line $v$. If it is nonisotropic, then $s=m>0$ by the Wronskian. The mass trace forces $h$ to have order zero, so $v$ is constant on every edge of $G_*$. The graph must be disconnected with two components. The lengths between them are nonzero at the event, since the two constant labels differ. But the difference of component centers obeys an equation involving only the bounded exterior coefficients. Its $x$ row cannot have leading nonzero center difference because the term $\omega^2$ would dominate there. This is a contradiction.

If $v$ is isotropic the graph is connected. Normalize each row by its projection onto a fixed functional equal to 1 on $v$. Solving the same two projected equations as in the rank-two part of [the pole argument](hidden-poles.md) gives the normalized rows in the form
$$
 v(t)+t^{p-r}b_*+o(t^{p-r})\quad(x,y),\qquad
 v(t)+o(t^{p-r})\quad(h),
$$
where $v(0)=v$ and $B_0 b_*=-\omega_0^2 v$. Only the term $\omega^2$ contributes to that correction. Since the mass trace is nonzero, the smallest order of the pair product and the $h$ square is nonpositive. Some largest-order edge has unequal $v$ labels. Thus these two terms must cancel at that order, forcing $h\ne0$ and $s=2\operatorname{ord}h$. The first Gram correction at order $s+p-r$ has a nonzero multiple of $v b_*^T+b_* v^T$ from the pair only. Exactly as in the pole argument, an earlier nonpositive term proportional to $vv^T$ would violate the vanishing edge condition. The correction must therefore occur at nonpositive order and its coefficient is $vd^T+dv^T$ with $B_0d$ a nonzero multiple of $v$. Summing over the level sets of $v$ contradicts this.

### Rank two, with $r=p$

First suppose $\langle a,b\rangle_m\ne0$. We have $s=m>0$ and the kernel of $B_0$ is nonisotropic if the graph is disconnected. If the graph is connected the leading $h$ label would have to be constant across all edges to supply a nonzero mass trace, impossible. Thus the graph has two components, with all exterior lengths regular and nonzero as above. On the internal space of the components the leading operator is invertible. The internal part of the bounded $h$ row has order at least $p$, by projecting its equation onto that space. Indeed an earlier term of order $k\ge0$ would give an internal force of order $k-p$, lower than either its derivative term or the bounded exterior forces. The pair therefore obeys (A) because $s=m<2L$, impossible.

Otherwise the nonzero eigenvalue $\nu$ has algebraic multiplicity at least two, by self-adjointness for the mass form. Its complementary kernel line is nonisotropic. If $s<0$, the $h$ square cannot enter at that order or earlier because its mass trace would not cancel. Then (A) contradicts rank two. Thus $s\ge0$, and the leading $h$ coefficient $v$ has order zero and square $I$. If $s>0$ the graph must be disconnected since $v$ is constant across every largest-order edge.

A disconnected graph here can only have two edges or a triangle. In the two-edge case the leading weights have opposite real ratio by the potential cancellation. The two independent real edge directions give a real indefinite rank-two form up to a common complex factor, so the nonzero eigenvalue cannot be repeated.

Consider a disconnected triangle, say 123. The two-dimensional internal Gram matrix is $O(t^{2L})$ and the leading operator is invertible there. The pair has leading labels in the internal plane and $h$ has leading label constant on the triangle. Since the symmetric product of two nonzero labels is nonzero, $s=0$ is impossible. Thus $s>0$ and the exterior lengths have equal nonzero limiting squares. The internal part of $h$ is $O(t^p)$ as above, while the difference of centers in each of the pair rows is suppressed relative to its order by $t^p$ by the center equation. Thus necessarily $s=2L$. The leading internal Gram matrix $ab^T+ba^T$ has zero mass trace.

The three internal masses must coincide. If $a,b$ are independent the leading operator is scalar on the internal plane, so the cubed leading lengths are equal. Their reciprocal weighted sum vanishes, forcing equal weights, as a positive linear combination of three cube roots of unity can vanish only with all three directions and equal weights. If instead $a,b$ are dependent, $a$ is null and the three leading lengths are proportional to the three cyclic differences $d_e=a_i-a_j$ up to signs. The differences sum to zero, are noncollinear, and $|d_e|^2$ is proportional to $1/m_i+1/m_j$. Indeed the real and imaginary parts of the null label are an orthogonal equal-length basis of the real internal plane, and the label difference functional has squared norm $1/m_i+1/m_j$. The reciprocal cancellation is now a real linear dependence of the $\bar d_e$ with coefficients $\pm w_e/|d_e|^2$. These must all be equal, so $(m_i m_j)^2/(m_i+m_j)$ is common to the three pairs. Strict increase in each argument gives equal masses.

Write $D$ for the difference of centers of the triangle and particle 4, and $\mu$ for their reduced mass. Vanishing of the leading internal mass trace gives $D^2=I/\mu+o(t^{2L})$. Since the pair contributions to $D^2$ have order at least $2L+2p$, its $h$ coordinate has a nonzero constant term and second derivative tending to zero. But its center equation would then require $\sum_{i=1}^3 m_i m_4/r_{i4}(0)^3=0$, impossible for three equal signed magnitudes. This excludes the disconnected triangle.

In the connected case, the limiting Gram matrix is $Q_0=ab^T+ba^T+vv^T$ with $v$ mass-orthogonal to both $a,b$. Its centered operator has eigenvalue $I$ on $v$, and trace $I$. The connected possibilities are a triangle with a pendant edge, a four-cycle or the complete graph minus one edge. A tree is impossible because its centered weighted Laplacian is invertible by leaf elimination.

* With a pendant edge 34 on triangle 123, the Gram matrix has rank at most two. Indeed its quadratic form on combinations with coefficients summing to zero is supported on the two missing edges, which share vertex 4. Thus $a,b$ are proportional null labels. The internal Gram on 123 is zero, so $a$ is a linear combination of $v$ and the triangle-center difference label. The coefficient of the latter is nonzero. Since $a$ is null and orthogonal to $v$, it is orthogonal to the center difference, giving $a_4=0$. The eigenvalue equation at vertex 4 gives $a_3=0$, impossible for a nonzero centered null label.
* If only one edge has a nonzero limiting square, the Gram operator is a complex scalar times a real symmetric rank-two operator in mass-orthonormal coordinates. It cannot have an eigenvalue equal to its nonzero trace. For a four-cycle with both missing squares nonzero, a singular Gram matrix would also be real up to scale. Indeed on the sum-zero combination space the form is $-r_{13}(0)^2 z_1z_3-r_{24}(0)^2 z_2z_4$. Its determinant vanishes only if the two squared lengths are opposite. The form then has rank two, so the same contradiction applies.
* In the remaining four-cycle case, $Q_0$ has rank three. Thus $a,b$ are independent and $B_0$ is $\nu$ times the projection onto the mass-orthogonal complement of $v$ within centered labels. Normalize the masses to proportions $p_i$ and rescale $v$ to satisfy $\sum p_i v_i^2=1$. The missing edges imply $v_1v_3=v_2v_4=-1$ by the off-diagonal entries of this projection. Write $v_1=x_0,v_2=y_0$. Centering and the square normalization give
$$
 (p_1 v_1+p_3 v_3)(v_1+v_3-v_2-v_4)=0.
$$
The second factor cannot vanish, since two pairs with equal sum and product would coincide, giving an additional missing edge. Thus each missing pair has mass-weighted sum zero. But the Gram eigenvalue equation says $\sum_j m_j r_{ij}(0)^2 v_j=C_0-2 I v_i$ for a common constant $C_0$. Adding the equations on each missing pair gives $v_1+v_3=v_2+v_4$, again impossible.

### Rank one

The graph is a triangle. Use the notation of equations (1) in [the pole argument](hidden-poles.md). In this section write $Y,Z,D$ for the three vector coordinates there, and denote the two internal label triples by $a_i,b_i$, replacing our former use of $a,b$ for leading rows. We have
$$
 Y^2,\ Y\cdot Z,\ Z^2=O(t^{2L}),\qquad D^2=I/\mu+O(t^{2L}).
$$
Here and below the subscripts $x,y,h$ of a vector refer to the corresponding scalar entries of the formal rows. Differentiation in (1) uses the covariant derivatives of the respective rows. The bilinear square of a vector $U$ is $2U_xU_y+U_h^2$.

When $r=p$, the two leading pair labels lie on the same nonisotropic line in the internal plane, since a rank-one operator with a nonzero eigenvalue has such an eigenspace. Thus $s=m>0$. The internal Gram implies that the internal $h$ coordinates have order at least $m/2$, and the center has nonzero constant $h$ coordinate. All exterior lengths have equal nonzero limiting squares. The leading coefficient of the internal $h$ row at order $m/2$, if present, lies in the kernel of the internal operator, by its equation since $m/2<p$. It cannot cancel the outer product from the pair in the nonzero eigenspace at order $m<2L$.

Hence $r<p$. All leading row labels have zero $Z$ coordinate by the leading kernel condition. If the $h$ row is absent, the pair Wronskian alone gives a contradiction. Choose a fixed real mass-orthonormal basis adapted to the triangle and center. Each scalar product of corresponding pair entries is bounded because the internal Gram and center square are bounded. The ordinary derivative terms in the Wronskian therefore have order at least $-1$, while its $\omega$ term is $-I\omega$.

#### A possible exterior zero

Suppose some exterior length $R_i=r_{i4}$ vanishes, let $l<L$ be the greatest exterior order, and set $q=3l$. For the one or two exterior edges of that order put $k_i=\lim t^q w_{i4}/R_i^3$, $K=\sum k_i$, $J=\sum k_i a_i$. These two coefficients cannot both vanish because the $a_i$ are distinct. The leading $h$ row solves $K D_*+J Y_*=0$. The leading pair labels satisfy the following implications of the center equation.
$$
 \begin{array}{ll}
 q>r & K D_*+J Y_*=0,\\
 q=r & (K+\mu\omega_0^2)D_*+J Y_*=0,\\
 q<r & D_*=0 .
 \end{array}
$$
If both pair rows lead in pure $D$ directions, their leading labels are nonisotropic and $s=m>0$. The internal square forces $Y_h\to0$ and the center square forces $D_h$ to have a nonzero constant term. This requires $K=0$. When $q=r$ the pair equation then excludes pure $D$. When $q>r$, the common pure center direction would make all exterior lengths nonzero. Thus at least one pair row leads with a nonzero $Y$ coordinate, say the $x$ row.

If two exterior lengths vanish, all Gram products are bounded by constant inertia. Subtract $(D_x/Y_x)Y$ and $(Z_x/Y_x)Y$ from $D,Z$, respectively. These combinations have zero $x$ coordinate and hence their two-by-two Gram determinant is zero. Since $Z_x/Y_x\to0$, $D_x/Y_x$ is bounded and all internal Gram entries tend to zero, this gives $(D\cdot Z)(0)=0$. Thus $R_i(0)^2=I/\mu+2a_i(Y\cdot D)(0)$, impossible for two zero indices. Write $j$ for the only zero index. Then $K\ne0$ and the $h$ row leads with $Y_h\ne0$ at its leading order and $D_h/Y_h\to-a_j$.

If $q=r$ and $K+\mu\omega_0^2=0$, we must have $a_j=0$, so $A\ne0$ and we may choose the complementary internal label to have $C=0$. Each row of order $k$ satisfies $W=O(t^{p+k-r})$ by the second equation of (1). The first equation on the $h$ row forces $\lambda=o(t^{-r})$ because $F_a$ has no singular coefficient, whereas on the $x$ row it forces $\lambda\sim-A\omega_0^2 t^{-r}$, impossible.

In the other cases the two pair rows lead with a common ratio $D/Y\to d$. If $a_j=0$, all three rows lead purely along the nonisotropic $Y$ direction. This gives $s=m>0$, $Y_h\to0$, contrary to the center square. So $a_j\ne0$. Put $U=D+a_jY+b_jZ$. If $q\le r$, then $d+a_j\ne0$. The products $Y_xY_y$ and $Y_h^2$ must cancel at a nonpositive order by $Y^2\to0$ and $D^2\to I/\mu\ne0$. But $U_h/Y_h\to0$ while $U_x/Y_x,U_y/Y_y\to d+a_j\ne0$, so $U^2$ cannot vanish.

If $q>r$, then $d=-a_j\ne0$ and again the same cancellation is necessary, with $s=2\operatorname{ord}Y_h\le0$. The center equation gives
$$
 U_x/Y_x,\ U_y/Y_y\sim c t^{q-r},\qquad U_h/Y_h=O(t^{q-2}),
$$
for a common $c\ne0$. From $D\cdot U\to I/(2\mu)$ and $\operatorname{ord}(U^2)=2l$ we get $s+q-r=0$, $s+2(q-r)=2l$, hence $r=l$. The singular exterior term therefore has order at least $k-r$ on any one of these rows of order $k$. Equation (1) gives $W=O(t^{k+p-r})$, $\lambda=O(t^{-r})$, so
$$
 H_T=O(t^{2L-r})+O(t^{s+p-2r})=O(t^{2L-l})+O(t^{3L-4l}).
$$
Both orders exceed $-l$, so the sole exterior pole in $H$ cannot cancel.

#### No exterior zero

All exterior force coefficients are now regular. Both pair rows lead in the $Y$ direction, and on them $D/Y=O(t^r)$ by the center equation. On a pair row of order $k$, (1) gives $W=O(t^{p+k-r})$ and the first equation gives $\lambda=O(t^{-r})$.

If $A\ne0$, choose $C=0$. We have $s=m>0$ and $\lambda\sim-A\omega_0^2 t^{-r}$. Then $Y_h$ has order $m/2$ by $Y^2=O(t^{2L})$, and $D_h$ has order zero. The second equation gives $W_h=O(t^{p+\min(m/2-2,0)})$. Indeed $Z_h=-\theta Y_h+W_h$, and differentiating $W_h$ twice then multiplying by $\Lambda^{-1}$ raises its order. The first equation on the $h$ row is impossible, since $\lambda Y_h$ has strictly lower order than any other term.

It remains to take $A=0$, so $C\ne0$. The first pair equation now gives $\lambda=o(t^{-r})$. From bounded $H_T$ we obtain $W^2=o(t^{2L})$, since $p>r$. As in the isotropic part of [the pole argument](hidden-poles.md), it follows that $Y\cdot W$ has exact order $2L$. Indeed if it vanished to higher order, the leading lengths would be proportional up to signs to the differences of $a$. As in the nonisotropic part of the pole argument, the leading force condition gives signed fourth-root directions, and the vanishing cyclic sum makes all three differences collinear over the reals. This would give a real centered label up to scale, contradicting $A=0$.

Define $w=-(C\omega_0^2/\Lambda_0)t^{p-r}$. By the second equation in (1),
$$
 W_x/Y_x\sim W_y/Y_y\sim w.
$$
If $Y_h$ has order $k$, the ordinary row obeys $W_h=O(t^{p+\min(k-2,0)})$, with the convention $k=+\infty$ if $Y_h=0$. This follows by using $Z_h=-\theta Y_h+W_h$ as above and the center equation, which gives $D_h=O(t^{\min(k,0)})$. If $s\ge2L$, then $k\ge L$ and the product $Y\cdot W$ vanishes to higher order than $2L$, impossible. Hence $s=2k<2L$ by cancellation in $Y^2$. The term $Y_hW_h$ has order greater than $s+p-r$ when $k\le2$, and greater than $2L$ when $k>2$. Consequently
$$
 s=r-L,\qquad Y\cdot W\sim 2Y_xY_y w,\qquad
 W^2\sim 2Y_xY_y w^2,\qquad
 H_T\sim 2\Lambda Y_xY_y w^2 .
$$
The last expression has order $2L-r$, so $r\le2L$.

The normalized force form $\Phi$ from [the pole argument](hidden-poles.md) now gives a numerical coefficient that is needed below. Its derivative in $\theta$ at zero is the nonzero limit of $2Y\cdot Z/(3\sigma^2)$, with $\sigma=\Lambda^{-1/3}$. Since $\Phi=\sigma H_T$ has order $p-r$ and $\epsilon=\lambda/\Lambda=o(t^{p-r})$, we have $\theta\sim (3/2)w$. This follows by substituting the two leading expressions for $Y\cdot W$ and $H_T$, using $Y\cdot Z\sim Y\cdot W$. In particular
$$
 Z_x/Y_x\sim Z_y/Y_y\sim -w/2.
$$

Put $\delta_x=D_x/Y_x,\delta_y=D_y/Y_y$, both $O(t^r)$. In the constant pair Wronskian the internal contribution now has leading term
$$
 -2\omega Y_xY_y(-C w),
$$
of exact positive order $2L-m$. The ordinary derivative terms are of higher order since $m>1$. If $r>L$, even the center term has higher order since $2r>p-r$, a contradiction. If $r=L$, then $k=0$, $D_h$ has nonzero constant term and $Z_h=O(t^{p-r})$. The vanishing mixed Wronskian of the $x,h$ rows requires $\delta_x=O(t^{p-r})$. Otherwise its leading term would be $-\mu\omega D_x D_h$, since every internal term contains a $Z$ factor or its derivative. The same holds for $\delta_y$, so again the center term cannot cancel the leading internal term of the pair Wronskian.

Finally, if $r<L$, then $k<0$ and $H_T\to0$. The product $\eta=Y\cdot D$ is bounded. Indeed if it had a pole, subtracting multiples of $Y$ to annul the $x$ coordinate as in [the pole argument](hidden-poles.md) gives $D\cdot Z=o(\eta)$, so all three exterior lengths would have poles because all $a_i\ne0$. This would give $H=0$. Boundedness of $\eta$ gives
$$
 (D_h-\delta_x Y_h)^2\to I/\mu,\qquad
 D_h-\tfrac12(\delta_x+\delta_y)Y_h\to0.
$$
The first follows from the square of $D-\delta_xY$, the second from expanding $Y\cdot D$ using $2Y_xY_y=Y^2-Y_h^2$. Thus $\delta_x-\delta_y$ has exact order $-k$. If one of these two ratios has order at most $-k$, the center equations force both to have the same such order $d$ and leading coefficient. Indeed the terms with $K_b Z_i/Y_i$ are $O(t^{p-r})$, and $p-r>-k-r$, so $\mu\omega^2\delta_i$ must be balanced by the common coefficient $-K_a$. But the center contribution to the pair Wronskian now has exact order $2k-m+2d\le-m<0$, while the internal contribution tends to zero. This final contradiction excludes the formal irregular case.

## Consequence

The frame reduction must therefore have reached at most a simple pole, and the single-valued positions are meromorphic. The local pole argument removes the singularity. For a single-valued holomorphic continuation outside a closed countable set, take the residual closed set of nonremovable points. The preceding argument precludes any isolated point of this set. A nonempty closed subset of the plane without isolated points is uncountable by the nested-disks construction. Thus the positions are entire, and [the entire trajectory argument](entire.md) applies.
