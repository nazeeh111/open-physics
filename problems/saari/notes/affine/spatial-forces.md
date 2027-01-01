# Force cancellation at a complex collision in space

## The estimate

Can all the forces remain small when some distances become small in complex three-space? A nonzero complex vector can have square zero. Square roots can also have different signs after continuation. Thus a small signed distance need not indicate a short displacement in the ordinary norm.

The following is a proposed local estimate for review. The positions need not solve a differential equation. Write $m_i>0$, $w_{ij}=m_i m_j$, $p_i\in\mathbb C^3$, $r_{ij}=r_{ji}$ and use the **bilinear** dot product in
$$
 r_{ij}^2=(p_i-p_j)\cdot(p_i-p_j)\ne0,\qquad
 I=\frac{\sum_{i<j} w_{ij}r_{ij}^2}{\sum_i m_i}.
$$
Either square root may be taken on every edge. Use the ordinary Hermitian norm for bounds. Set
$$
 F_i=\sum_{j\ne i} w_{ij}\frac{p_i-p_j}{r_{ij}^3},\qquad
 U_{ij}=\frac{w_{ij}}{r_{ij}},\qquad S_U=\sum_{i<j}|U_{ij}|.
$$
The physical force when gravity is normalized to one is $-F_i$.

**Theorem.** For $2\le N\le6$ there is a nonzero real polynomial in the masses such that the following holds off its zero set. For any $B<\infty$ and $\eta>0$ there are constants $c,\delta>0$ for which
$$
 \max_i\|p_i\|\le B,\quad |I|\ge\eta,\quad \min_{i<j}|r_{ij}|<\delta
 \quad\Longrightarrow\quad
 \max_i\|F_i\|\ge c S_U.                                      \tag{1}
$$
The constants can be taken uniformly on compact sets of positive masses outside the exceptional algebraic set. For $N\le5$ the lower bound on $|I|$ is unnecessary.

The low-rank reduction below has no bound on $N$. The case analysis that completes the proof uses $N\le6$. This estimate and its consequence for entire motions are independent of the four-body classification. The planar input is the [force bound across cuts](../continuation/force-cuts.md), which uses the valuation argument of Liu and Liu. A factorization of squared lengths into two scalar differences is available in a plane. In space we recover it to high accuracy when a certain matrix of edge coefficients has enough independent rows.

## 1. A limiting force matrix

Suppose (1) fails along a sequence with bounded positions, a positive lower bound on $|I|$ when required, and masses tending to strictly positive limits. Thus the shortest absolute length and $\max_i\|F_i\|/S_U$ both tend to zero. For now assume the limiting masses are algebraically independent over $\mathbb Q$. All conditions here are semialgebraic in real and imaginary parts. Curve selection, with the two quantities tending to zero included as coordinates, gives an arc with the same limits. After a power substitution we can use convergent Laurent series in a positive real parameter $t$ near zero. The positions and lengths are bounded and have no negative powers. We write $m_i$ for the limiting masses and $m_i(t)$ when their variation matters.

Let $k>0$ be the largest order of a vanishing length. Let $E$ be the graph of edges of order exactly $k$, and call the incident labels active. The following limits exist, with $u_{ij}\ne0$ exactly on $E$:
$$
 u_{ij}=\lim_{t\to0} t^k U_{ij},\qquad
 \lambda_{ij}=\lim_{t\to0}t^{3k}w_{ij}/r_{ij}^3
             =u_{ij}^3/(m_i^2m_j^2).
$$

**Each row of $u$ sums to zero.** Indeed $F_i=o(t^{-k})$ and
$\sum_{i<j} U_{ij}=\sum_i p_i\cdot F_i=o(t^{-k})$. On the field of coefficients choose a derivation that sends one limiting mass $m_a$ to 1 and the others to 0. This exists by extending the independent masses to a transcendence basis, assigning zero to the other basis elements and using separability. Apply it coefficientwise to formal series, fixing $t$. Orders cannot decrease and no analytic dependence of the arc on the masses is needed. Differentiate the potential:
$$
 D\sum_{i<j} U_{ij}=
 \sum_{i<j}U_{ij}\left(\frac{Dm_i(t)}{m_i(t)}+\frac{Dm_j(t)}{m_j(t)}\right)
                   -\sum_i F_i\cdot Dp_i .
$$
The left side and last sum have order greater than $-k$. Taking the coefficient at $-k$ gives $\sum_{j\ne a}u_{aj}=0$. In particular each active component has at least four labels. A degree-one vertex is impossible, and on a triangle the three row sums force all entries to vanish. For $N\le6$ there is only one active component.

Let $L(t)$ be the graph Laplacian with weights $t^{3k} w_{ij}/r_{ij}^3$, meaning minus the weights off the diagonal and zero row sums. Let $L$ be its limit. Let $P$ have rows $p_i^{\mathsf T}$ and $S$ be the hollow matrix with entries $r_{ij}^2$ off the diagonal. We have
$$
 L(t)P=o(t^{2k}),\qquad L(t)S=o(t^{2k}).                         \tag{2}
$$
The first assertion is the force bound assumed in the contradiction. For the second, entry $ij$ is
$$
 t^{3k}\left(2(p_i-p_j)\cdot F_i-\sum_{\ell\ne i}U_{i\ell}\right).
$$
Use the row sums just proved. These two estimates are complementary. The first preserves spatial information even on null lines. The second records all squared distances without any choice of frame.

### When the matrix has high rank

We claim
$$
                         \operatorname{rank} L\le N-4.           \tag{3}
$$
Otherwise, solve $N-3$ independent rows of $L(t)$ for that many pivot variables using a minor nonzero at the limit. For $N\ge3$ this puts each of the three coordinate columns of $P$ within $o(t^{2k})$ of a common three-dimensional subspace containing the constant list. The approximating positions $\tilde p_i$ thus lie in a complex affine plane, with a plane of larger dimension than their span allowed. For $N=2$ one can simply use the original positions in a plane.

On its direction plane factor the bilinear square as $z(v)w(v)$ with two bounded linear functionals. To see the uniform bound, choose a Hermitian orthonormal basis of the plane. The resulting binary quadratic has bounded coefficients. It factors over $\mathbb C$, and the product of two coefficient-unit linear forms has coefficient norm bounded away from zero by compactness. Rescale the factors and extend them by Hermitian orthogonal projection. The restricted form cannot be identically zero on a two-plane in complex three-space. Write $z_{ij},w^*_{ij}$ for these scalar differences on the approximate positions, with the star distinguishing the second coordinate from the mass product. Then
$$
 \tilde r_{ij}^2=z_{ij} w^*_{ij}=r_{ij}^2+o(t^{2k}),\qquad
 \tilde r_{ij}/r_{ij}\longrightarrow1
$$
by choosing the closer root on each edge.

For any cut $D$ of the labels put $d_z=\min_{i\in D,j\notin D}|z_{ij}|$. Summing the original forces on one side and projecting by the second functional gives
$$
 d_z\left|\sum_{i\in D,j\notin D} w_{ij}\frac{w^*_{ij}}{\tilde r_{ij}^3}\right|
                      =o(t^{-k}).                                \tag{4}
$$
Indeed $d_z$ is bounded. Replacing positions in the numerator costs $o(t^{2k}) O(t^{-3k})$ per edge. For the denominator change, the relative error is $o(1)$ and the crucial estimate is $d_z|w^*_{ij}|\le|\tilde r_{ij}|^2$ on every crossing edge. It absorbs large forces from nearly null directions. The reversed test interchanges the two coordinates. But the planar force estimate makes the largest test at least a positive constant times $\sum w_{ij}/|\tilde r_{ij}|$, of order $t^{-k}$. It applies uniformly near the algebraically independent limiting masses by its proof for varying masses. This proves (3).

## 2. Low ranks and the mass parameters

$L$ has nonzero off-diagonal entries on $E$. If its rank is $r=1$ or $2$, write $L=-XX^{\mathsf T}$ over $\mathbb C$, with $X$ of full column rank. Use $X_i$ for the transpose of row $i$. All inactive rows vanish, and all active rows are nonzero. The row sums imply $\sum_i X_i=0$.

Choose projective representatives $v_i$ for the active rows, so $X_i=s_i v_i$ with $s_i\ne0$. Choose $y_i$ with $y_i^3=m_i^2 s_i$. On active labels form the hollow symmetric matrix $T$ with entries $T_{ij}=u_{ij}/(y_i y_j)$ for $i\ne j$. Then
$$
 T_{ij}^3=v_i\cdot v_j\quad (i\ne j),\qquad
 Ty=0,\qquad \sum_i m_i^{-2}y_i^3 v_i=0 .                         \tag{5}
$$
Thus the directions and the projective list $[y]$ together require **at least $r$ algebraically independent parameters**. More precisely, normalize one $y_i$ to one. Over the field generated by the representatives and the normalized $y$, the last equation solves for $r$ inverse squared masses in terms of the others. The coefficient rank is $r$. The inverse squared masses are algebraically independent. Adjoining cube roots does not change transcendence degree. These observations prove the lower bound, including when the directions depend on the masses.

For rank one take every $v_i=1$. Then all off-diagonal entries of $T$ are cube roots of unity. Every principal triple is invertible. For four labels the nullity is at most one. For five or six labels the determinant is nonzero. Indeed reduction of the cube roots to 1 in characteristic three, by sending a primitive cube root to 1, gives the all-ones matrix minus the identity. Its determinant is $(-1)^{n-1}(n-1)$ on $n$ labels. Thus $[y]$, whenever it exists, is algebraic, contrary to (5). This excludes rank one. Together with (3) it proves the theorem for up to five labels, even without any use of $I$.

The only case left is $N=6$, rank two. We record two exclusions about the directions of the active rows. Two active labels fail to be joined in $E$ exactly when their directions are perpendicular for the complex bilinear form on $\mathbb C^2$. A direction with zero square will be called isotropic. Its perpendicular line is itself.

* A class of at least $n-2$ labels in one isotropic direction is impossible, where $n$ is the number of active labels. Each member needs at least two neighbors, so there must be exactly two labels outside that class. Its two nonzero $u$ entries are opposite. Its diagonal entry of $L$ vanishes, so the corresponding $\lambda$ entries must also be opposite. This forces equality of the squares of the two outside masses.
* On five active labels two perpendicular nonisotropic directions cannot have multiplicities at least two and one. On six active labels they cannot both have multiplicity at least two. We prove this next.

### Counting parameters for a perpendicular pair

Take representatives $e_1,e_2$ for the two directions after an orthogonal change of basis. Let $a,b$ be their full multiplicities in decreasing order. At least one label is outside both classes by connectedness. Every degree is at least two. Hence the cases for $(n,a,b)$ are
$$
 (5,2,1),\quad(5,2,2),\quad(6,2,2),\quad(6,3,2).
$$
There are one or two other labels, with representatives $(1,t^3)$, and $(1,s^3)$ when present, for nonzero $t,s$. The block of $T$ on either axial class of size two or three is invertible. For size two this is immediate and for size three the determinant is twice the product of its off-diagonal entries. The block between the two classes is zero.

With a single other label the invertible blocks determine $[y]$ from $t$ alone, violating (5). With two others and both axial classes of size two, eliminate the two invertible blocks. The Schur complement on the last two labels has the form
$$
 \begin{pmatrix}
 A+B t^2 & h+D+E_0ts\\
 h+D+E_0ts & A'+B's^2
 \end{pmatrix},\qquad h^3=1+t^3s^3 .                             \tag{6}
$$
Here all capital letters are algebraic constants from choices of cube roots, and $A,B,A',B'$ are nonzero. Indeed the inverse of a two-label block is a nonzero multiple of the exchange matrix. Its quadratic form on a column with both entries nonzero is a nonzero multiple of their product. The entries from the first class are cube roots of unity and those from the second are such roots times $t$ or $s$.

If $t,s$ are algebraically independent, $h$ has degree three over $\overline{\mathbb Q}(t,s)$ since $1+t^3s^3$ has a simple zero along $1+ts=0$ and cannot be a cube. The determinant of (6) cannot vanish since its quadratic coefficient in $h$ is $-1$. Thus $t,s$ have at most one independent parameter. When (6) has rank one the kernel determines $[y]$. When it has rank zero the diagonal fixes $t,s$ up to finite choices and $[y]$ has at most one parameter. Either contradicts (5).

For $(5,2,1)$ eliminate just the first class. The remaining matrix is
$$
 \begin{pmatrix}
  0 & \epsilon t & \epsilon' s\\
  \epsilon t & A & h+D\\
  \epsilon' s & h+D & A'
 \end{pmatrix}
$$
with nonzero cube roots $\epsilon,\epsilon'$ and the same rule for $h$. The determinant has a nonzero linear coefficient in $h$, excluding independent $t,s$. The first two rows have an invertible principal minor, so $[y]$ is determined whenever it exists. Again (5) is impossible.

## 3. Six active labels

Put $S_0=S(0)$. Its nonzero entries lie on missing edges of $E$. Since $I$ stays away from zero, $S_0$ is nonzero. By (2), $L S_0=0$, or $X^{\mathsf T} S_0=0$. Thus every label incident to a nonzero entry needs at least two such neighbors, since every $X_i$ is nonzero.

If a nonzero entry links two perpendicular nonisotropic classes, both classes have size at least two. This is excluded by Section 2. If the entry is within an isotropic class, the corresponding block of $S_0$ annihilates a vector with every entry nonzero, namely the proportionality coefficients of the rows of $X$ in that class. On two or three vertices a hollow symmetric matrix with this property must vanish. To see it multiply each row and the corresponding column by the associated vector entry. The resulting row sums vanish, which is impossible on any nonempty graph on at most three labels. A class of size at least four is excluded by Section 2. This finishes the six-active case.

## 4. Five active labels and one outside

Use $A$ for the five active labels, $a$ for the remaining label. In this section $L,X$ denote their restrictions to $A$ after taking the limit. Set
$$
 R=\max_{i,j\in A}|r_{ij}|,\qquad
 S_*=\lim S_{AA}/R^2 .
$$
The limit exists by the series expansions and $S_*\ne0$. In taking limits below, $R$ is bounded below by a positive constant times $t^k$.

**One external column.** From (2) we have
$$
 L S_*=\lim b(t)h(t)^{\mathsf T},\quad
 b_i(t)=t^{3k}w_{ia}/r_{ia}^3,\quad h_j(t)=r_{aj}^2/R^2.           \tag{7}
$$
Indeed this is the $A,A$ block of the product, divided by $R^2$, with the exterior column moved to the right. In particular $L S_*$ has rank at most one. If it is nonzero, $R$ must tend to zero since $b(t)\to0$. In that event some exterior squared distance has nonzero limit by inertia, and the row direction on the right is the nonzero vector $h_0=(r_{aj}(0)^2)_{j\in A}$. Applying (2) to column $a$ shows $L h_0=0$. In all cases we have
$$
                            L S_* L=0.                           \tag{8}
$$

**A missing internal edge.** If $E$ is incomplete on $A$, $R/t^k\to\infty$, so $S_*$ is supported on missing edges. These edges form a matching. Otherwise two neighbors of a common label lie in one direction perpendicular to that label's direction. This gives either a forbidden pair of classes or an isotropic class of at least three. For any nonzero entry $ij$ of $S_*$ the corresponding two columns of $L S_*$ are therefore nonzero multiples of $L_{\cdot j}$ and $L_{\cdot i}$. Rank at most one forces these columns proportional. The corresponding two directions are both proportional and perpendicular, hence isotropic. No further pair can give nonzero entries, since it would belong to the same isotropic class. But then
$$
 L S_* L=(S_*)_{ij}\left(L_{\cdot i}L_{\cdot j}^{\mathsf T}
                         +L_{\cdot j}L_{\cdot i}^{\mathsf T}\right)
$$
is nonzero for proportional nonzero columns. This contradicts (8).

**The complete graph on $A$.** We can now replace $R$ in (7) by $t^k$, changing $S_*$ by a nonzero constant factor. Then all off-diagonal entries are nonzero and
$$
                 (S_*)_{ij}=(m_i m_j/u_{ij})^2 .
$$
We first show that $L S_*=0$. Suppose it is nonzero. Write it as $b h_0^{\mathsf T}$, and put $H=\{i:(h_0)_i\ne0\}$. We know $X^{\mathsf T}h_0=0$, so $|H|\ge2$. The diagonal of $L S_*$ is zero since each row of $u$ sums to zero. Thus $b$ vanishes on $H$. Since $b$ is a nonzero vector in the column space of $X$, all $X_i$ with $i\in H$ have one projective direction. This direction is nonisotropic by completeness. Rotate that line to $e_1$ and write $J$ for the set of labels with $(X_i)_2\ne0$. Then $1\le |J|\le3$ by the rank and the size of $H$. In fact $|J|\ge2$ by $\sum X_i=0$.

Every column $j\in J$ of $L S_*$ vanishes, so $(X^{\mathsf T} S_*)_{\cdot j}=0$. Take its second coordinate:
$$
                \sum_{i\in J}(X_i)_2(S_*)_{ij}=0,\qquad j\in J .
$$
The principal matrix on $J$ is hollow with every off-diagonal entry nonzero and size two or three. It is invertible. This contradiction proves $L S_*=0$.

It remains to interpret this vanishing. The kernel of $L$ has dimension three. Since $S_*$ has an invertible principal triple, its column space is exactly that kernel and contains the constant list. Write $P_c$ for ordinary centering on the five labels. The centered Gram matrix $-P_c S_* P_c/2$ has rank at most two. It realizes $S_*$ as the squared distances of a complex planar configuration. Indeed factor the symmetric matrix over $\mathbb C$ with as many independent columns as its rank, and recover each squared distance by evaluating on a coordinate difference. The constant row sums of $L$ are zero, so this factor's columns are also annihilated by $L$. Take the signed lengths $m_i m_j/u_{ij}$. All planar forces vanish, contrary to the planar estimate for these five algebraically independent masses. This completes Section 4.

## 5. Four active labels and two outside

On four active labels the row sums determine opposite entries:
$$
 u_{12}=u_{34}=a,\quad u_{13}=u_{24}=b,\quad
 u_{14}=u_{23}=c,\qquad a+b+c=0.                                \tag{9}
$$
If one is zero the active graph is a four-cycle and the other two are nonzero and opposite. The restricted Laplacian would have rank three. In fact a kernel vector with nonconstant entries requires the sum of the four reciprocal weights on the cycle to vanish. This follows by following the common current $\lambda_{ij}(x_i-x_j)$ on its cyclic edges. Up to a fixed factor the sum is a signed sum of four distinct monomials $m_i^2m_j^2$, impossible by mass independence. Thus $abc\ne0$. Again use $L$ for the limiting restricted Laplacian of rank two and write $A$ for the four labels.

### Two generic properties of the limiting tetrahedron

First, the column space of $L$ contains no nonzero vector supported on at most two labels. If it did, that vector would be proportional to a coordinate difference, since its sum is zero. Relabel to make the two indices 1 and 2. A nonconstant vector $x$ in the kernel of $L$ would satisfy $x_1=x_2$, which can be set to zero by translation. Rows 1 and 2 give an invertible system for $x_3,x_4$ unless $b^6=c^6$. In that exceptional case the ratios $a:b:c$ are fixed up to finitely many algebraic choices by (9). For any such choice the three-by-three principal minor of $L$ is a nonzero polynomial in $m_i^{-2}$. In the minor omitting label 4 the monomial with exponent three on $m_4^{-2}$ comes only from choosing all three edges to 4 on the diagonal. Its coefficient is nonzero. Thus rank two is again impossible.

Second, set
$$
 D_{ij}=(m_i m_j/u_{ij})^2\quad (i\ne j),\qquad D_{ii}=0 .
$$
The three-by-three Gram matrix of the tetrahedron of limiting squares $D$ based at any one vertex is invertible. So is the corresponding two-by-two Gram matrix of every face. Here the squares are complex. These are polynomial statements after clearing denominators.

Here are full details of a small [integer certificate](check_stress.py) for the second assertion. Normalize $a=1,\ b=x,\ c=-1-x$. Multiply each weight of $L$ by $\prod_i m_i^2$ and take the principal three-row minor omitting 4. Call this polynomial $f(x)$ of degree at most nine. Multiply all limiting squares by $x^2(1+x)^2$. For the tetrahedron and each face form the determinant $g(x)$ of twice the Gram matrix from these new squares. Its entries based at $b_0$ are the scaled versions of $D_{i b_0}+D_{j b_0}-D_{ij}$. Use degree bounds $d=12$ and $8$, respectively. A different choice of base gives the same determinant by a change of basis of determinant $\pm1$.

For each $g$, evaluate the $d+9$ polynomials
$$
       x^i f\ (0\le i<d),\qquad x^j g\ (0\le j<9)
$$
on the integers $0,\ldots,d+8$ at masses $(2,3,5,7)$ modulo the prime 1009. The five ranks are $21,17,17,17,17$ by exact elimination. The same ranks result at $(1,2,3,5)$ modulo 1013. One choice suffices. Each determinant of evaluations is therefore a nonzero integer polynomial in the masses and stays nonzero for independent masses. If $f$ and $g$ had a common root the polynomials of degree below $9+d$ in the display would all vanish there, precluding this full rank. Rank two gives $f(x)=0$, so every required $g(x)$ is nonzero. The denominator clearing is harmless since $abc\ne0$.

### Two exterior columns cannot supply rank two

The $A,A$ block of (2) divided by $t^{2k}$ now gives
$$
 L D=\lim\sum_{\alpha=5,6} b_\alpha(t) h_\alpha(t)^{\mathsf T},\qquad
 (b_\alpha)_i=t^{3k}w_{i\alpha}/r_{i\alpha}^3,\qquad
 (h_\alpha)_j=r_{\alpha j}^2/t^{2k}.                              \tag{10}
$$
The centered Gram test shows that $LD$ has rank two, because the centered $D$ maps the sum-zero subspace onto itself, and $L$ kills constants. For small $t$ the sum on the right of (10) thus has rank two. Its column space converges to that of $L$ by continuity of a nonzero two-row minor. In particular both normalized vectors $b_\alpha/\|b_\alpha\|$ have limits in that column space. This conclusion allows cancellation between terms that individually diverge. The limits exist by the series expansions.

Each limiting direction is supported precisely on the indices with the largest order of $r_{i\alpha}$. The first generic property therefore gives at least three such indices. If all four orders agree, say they are $\ell<k$, this term in (10) is $O(t^{k-\ell})$ and tends to zero. The remaining term alone cannot have a rank-two limit. Thus for each exterior label there are three tied orders and a fourth, strictly smaller order.

Choose one of the tied labels as origin. Divide position differences by $t^k$ and let $Y$ be the three-by-three matrix of the remaining active columns. Its bilinear Gram matrix $G=Y^{\mathsf T}Y$ tends to an invertible matrix $G_0$ by the second generic property. Write $Z$ for the exterior difference from the origin divided by $t^k$, and $j$ for the exceptional active column. Put $T_0=r_{\alpha j}^2/t^{2k}$, which tends to infinity in modulus. Then
$$
            Z^2=o(T_0),\qquad
            Y^{\mathsf T}Z/T_0\longrightarrow -e_j/2
$$
by polarization and the strict order gap. Since $Y$ is square and invertible,
$$
       Z^2/T_0^2=(Y^{\mathsf T}Z/T_0)^{\mathsf T}G^{-1}(Y^{\mathsf T}Z/T_0).
$$
The limit forces $(G_0^{-1})_{jj}=0$, contradicting the nonzero Gram determinant of the opposite face. This excludes four active labels.

## 6. Exceptional masses and entire motion

Take the set of limiting positive mass vectors admitting the sequences used at the start, with finite position bound and a positive lower bound on $|I|$ for six labels. It is semialgebraic by closure and projection. To keep the bounds when taking closure one can include the limiting positions themselves as coordinates and require $I(0)\ne0$ in the six-label case. The proof excludes algebraically independent mass vectors. Thus the bad set has empty interior and is contained in the zero set of a nonzero real polynomial. Equivalently, write a finite semialgebraic description in sign conditions. Every nonempty sign cell it contains must have some nontrivial polynomial equality. A convergent subsequence gives uniformity on every indicated compact mass set at fixed $B,\eta$. This proves (1).

**Corollary.** For these generic masses with $2\le N\le6$, suppose a real collision-free Newtonian solution in three dimensions has constant scalar inertia and all its centered Cartesian positions extend to entire functions of complex time. It is a relative equilibrium.

Use units with $G=1$. In the center-of-mass frame let $T$ denote the kinetic energy, $U=\sum_{i<j}U_{ij}$ the positive potential and $E=T-U$ the conserved energy. The virial identity $0=I''=4E+2U$ makes $U$ constant. The signed lengths starting positive on the real interval are single-valued. A loop avoiding the discrete zeros of the squared lengths that reversed any signs would change the constant positive potential at the base point by a strictly negative number. Thus the square roots extend holomorphically across their zeros. If any length vanished, (1) would force unbounded accelerations there, since the positions are bounded locally and inertia remains the same positive constant. The force formula holds off the zeros by analytic continuation. This contradicts entireness.

Finally all $r_{ij}^2$ are zero-free entire functions and their positively weighted sum is a nonzero constant. Borel's theorem for zero-free entire functions makes the terms proportional within groups whose weighted sums vanish, after bringing the constant to the left. No group omitting the constant can sum to zero, by positivity at a real instant. Thus the distances are constant. See the [Cartan argument](../continuation/radius.md) for a direct disk version and the [mechanical conclusion](../continuation/entire.md) for rigid rotation in three-space.

This argument supplies no entire extension from the real equations. It also leaves exceptional masses and the low-rank force graphs at larger body counts untreated.
