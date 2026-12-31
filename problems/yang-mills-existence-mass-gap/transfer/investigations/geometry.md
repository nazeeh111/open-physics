# What a local gauge measurement can recover

Theorem 3G gives two sharp thresholds for the **unmodified four-dimensional Wilson dynamics**. Let $P_k$ be the two-layer law in the lattice vacuum, $Q$ the independent product of its marginals, and $V$ the number of spatial sites. A likelihood ratio raised to a power tests the cost of rare fields. The logarithmic cost per site is bounded uniformly in the inverse coupling $\beta$ through Rényi order two for $P_k$ relative to $Q$, and only through order one in reverse. Beyond those thresholds it grows at least as $c_\alpha\beta/k^3$ up to $k=c'_\alpha\beta^{1/4}$ steps. A coherent color field costs more to reach than to repeat. This prevents one precise route from averaged information to uniform contraction. At logarithmic tuning the entire range tested still shrinks to zero in physical time.

Sections 1–3 develop local gauge-invariant coordinates, sharp weak-coupling bounds on their derivatives and the price of retaining crossing links at cell boundaries. Theorem 3H removes nearly singular frames from the actual transfer with a smaller error than any inverse polynomial in the spatial side on logarithmic tuning. Theorem 3I gives a separate exact representation with small spatial links and unchanged physical spectrum. The global form of the group enters through flat central twists and the cost of joining local gauges. Sections 4–6 construct a different, smooth link action with a gapless sector invisible to specified Wilson data. Proposition 4 identifies exactly why that construction requires care about the reflection period. All results concern regulators and inference rules. **The continuum existence and physical mass-gap problem remains open here.**

## 1. Setting and results on the Wilson measure

Let $G$ be any compact connected Lie group with nonabelian simple Lie algebra $\mathfrak g$. Write $Z=Z(G)$, $m=\dim\mathfrak g$ and use a bi-invariant Riemannian metric. Use the torus $(\mathbb Z/n)^d$, $d=3,4$, with one positive orientation per link. The gauge convention is $(gU)_{xy}=g_x U_{xy}g_y^{-1}$. For a fixed faithful unitary representation $\pi$, put
```math
 W(u)=1-\frac{\operatorname{Re}\operatorname{tr}\pi(u)}{\dim\pi},
 \qquad d\mu=Z_\mu^{-1}\exp\left[-\sum_p\beta_p W(U_p)\right]\prod_e dU_e,
 \quad 0\le\beta_p\le\beta,\qquad b=1+\beta .
```
The estimates of Theorems 1 and 2 apply also to a spatial slice in four dimensions, conditional on any fixed off-slice links. Indeed the probabilistic input below is only a bound $C b$ on the Hessian of the one-link negative log density with all other links fixed. Finite-neighbor Wilson interactions give this directly. The geometry allows arbitrary global forms of the group. It makes no identification of independently tuned quotient actions.

For a pair of fields define
```math
 D^2(U,V)=\min_{g,\,z:\,\delta z=1}\sum_{e=xy}
      d_G(V_e,z_e g_x U_e g_y^{-1})^2 .
```
Here $z_e\in Z$, and $\delta z$ is the oriented product around a face. We include every flat central twist, including winding classes. Contractible local gauge observations are insensitive to them. In a box each is a center-valued vertex gauge.

**Theorem 1.** Fix any finite $p\ge1$. There are finitely many types of bounded local real gauge invariants, translated around the lattice, collectively $\Phi$, with these properties. Their radius, number per site and constants may depend on $G,\pi,d,p$, independently of $\beta,n$. Take $n$ larger than twice a fixed support diameter.

* They are smooth on an open set of full measure. The $L^p(\mu)$ norm of the pointwise derivative of each component there is at most $C_p\sqrt b$. The singular-value bound in the proof holds even conditional on the links outside a fixed patch.
* For every field in that set and every tangent $X$,
```math
    \inf_{v}\sum_{e=xy}|X_e-v_x+\operatorname{Ad}(U_e)v_y|^2
          \le C\sum_i |d\Phi_i(X)|^2 .                         \tag{1}
```
  Here $\dot U_e=X_e U_e$. The left side is the squared length after subtracting the best infinitesimal gauge motion.
* For two fields in the set,
```math
    D^2(U,V)\le C n\,\|\Phi(U)-\Phi(V)\|_2^2 .                 \tag{2}
```
  One may drop $n$ if $Z$ is trivial or the squared difference is below a fixed small constant. Equality of measurements determines the orbit modulo flat central twists. Restricted to a contractible box, the measurements on its vertices, edges and faces determine the gauge orbit of its links exactly. The measurement patches can protrude a bounded distance beyond the box.

The derivative bounds also hold for the weak derivatives, as shown below. Every scalar test here is invariant under all vertex gauges.

**Theorem 2.** If $Z\ne1$, the factor $n$ in (2) is necessary in general for any uniformly bounded number of uniformly bounded gauge-invariant measurements of fixed radius per site. More quantitatively, for even $n\ge C\sqrt b$ there is a fixed center cochain $z$ such that
```math
 \begin{split}
  \sum_i|\Phi_i(U)-\Phi_i(zU)|^2&\le Cn^{d-2},\\
  D^2(U,zU)&\ge c\, n^{d-1}/\sqrt b
 \end{split}                                                  \tag{3}
```
with probability at least $1-C n^d\exp(-c b^{d/2})$. The first bound holds for every such family whenever defined. The second depends only on the Wilson law. For a deterministic sequence one obtains $c n^{d-1}$ on the right. On $\beta\asymp\log n$ the probability tends to one. Only the original field is sampled from $\mu$. The twisted partner can be rare.

## 2. Building the measurements and proving Theorem 1

### An equivariant rectangular frame

Use the injective linear map $\operatorname{ad}:\mathfrak g\to\mathfrak{so}(\mathfrak g)$. Let $Y(g)$ be the inverse of this map on the orthogonal projection of $\operatorname{Ad}(g)-I$ onto its image. Then $Y$ is invariant under center multiplication, transforms by the adjoint action under conjugation, and has derivative the identity at the identity.

At each site choose a list of based square loops with stems in a fixed plane. Each loop has one private edge, called its chord, absent from all other loops in this list. For example use the straight first-axis stem to a square at coordinate $3j$ and its far parallel edge as chord. The loop returns along its stem. Increasing the list increases the fixed radius. For that site, if all except one chord are fixed then its based holonomy varies by an isometry of the group and the other holonomies are fixed.

Split the list into $K$ batches, each with $m$ groups of $J$ loops. Let $A_x$ be the matrix with columns
```math
                  Y(H_i H_j^{-1})
```
for all distinct pairs within each group. All columns are vectors in the same copy of $\mathfrak g$. Choose $J$ large enough that every group has a pair with $H_i H_j^{-1}$ in a fixed small coordinate ball about the identity. Compactness gives such a $J$. Write $s_x$ for the smallest row singular value of $A_x$.

**Uniform estimate.** For $0<t\le1$,
```math
       \Pr\{s_x\le t/\sqrt b\mid\text{off-patch links}\}
                \le (C t)^K .                                 \tag{4}
```
Here $C$ can be fixed before choosing $K$. A batch has fixed size even when $K$ changes.

To see this, first suppose $u$ has density proportional to $e^{-V}$ on $G$ with $\|\nabla^2 V\|\le C_0 b$. For every unit $v\in\mathfrak g$ the event that $u$ is in the small coordinate ball and $|\langle v,Y(u)\rangle|\le\eta$ has probability at most $C\sqrt b\,\eta$. In a uniform flow box use the geodesic lines $\exp(t v)w$, with $w$ in a small transverse disk. The directional derivative is at least $1/2$ after shrinking the ball. Haar density in these coordinates is uniformly comparable to ordinary volume. At any parameter in the inner box, on one of the two adjacent intervals of length $c/\sqrt b$ inside the larger box the potential increases by at most a constant. Choose the sign making the first derivative nonpositive and use the Hessian bound. Hence the density anywhere in the inner box is bounded by $C\sqrt b$ times the integral on the extended line. The permitted parameter length is at most $4\eta$. Integrate over the transverse disk. Compactness of the unit sphere gives uniform choices.

In one batch select one close pair per group and form the square matrix of the resulting columns. Deleting columns can only reduce the smallest row singular value. If that value is at most $t/\sqrt b$, some selected column is within $\sqrt m\,t/\sqrt b$ of the span of the others. This follows by taking a right unit vector with small image and using a largest coordinate. For each fixed selection and exceptional column, freeze all except its first chord and take a measurable unit normal to the span of the others. The event implies the preceding one-dimensional bound, since the selected pair is close and the conditional chord change is an isometry. Sum over the finitely many selections and columns. The resulting $Ct$ bound holds given all links outside that batch of chords. The other batches' events do not use those chords, so conditioning successively gives (4). No independence or typical-boundary assumption is required.

Take $K>p$. Then $s_x>0$ almost surely and $\|s_x^{-1}\|_p\le C_p\sqrt b$. Define the rectangular coisometry
```math
            F_x=(A_xA_x^*)^{-1/2}A_x,\qquad F_xF_x^*=I .
```
It transforms by left multiplication by $\operatorname{Ad}(g_x)$ and is unchanged by any center cochain. For $A=BF$ with $B=(AA^*)^{1/2}$, $Q=\dot F F^*$ is skew and
```math
 BQ+QB=\dot A F^*-F\dot A^*,\qquad B\dot F(I-F^*F)=\dot A(I-F^*F).
```
Diagonalize $B$ to get $\|\dot F\|_{\rm HS}\le C\|\dot A\|_{\rm HS}/s_x$. Derivatives of the unnormalized list are bounded by its fixed lengths. This proves the needed derivative control without choosing an eigenbasis of a random holonomy.

### Scalar invariant coordinates

For each edge record every entry of
```math
                R_e=F_x^*\operatorname{Ad}(U_e)F_y .
```
At a vertex record the orbit of the pair consisting of $F_x$ and all positively oriented elementary plaquettes based there. The acting group is $G/Z$, acting on the frame by the adjoint action and on each plaquette by conjugation. It acts freely since $F_x$ is onto. This last record can be made by finitely many smooth real functions with a Lipschitz inverse for the orbit distance.

Here are details of that assertion. The full space of possible pairs is the product of a compact Stiefel manifold with a fixed power of $G$. The group acts isometrically. A small disk normal to any orbit gives a chart on the quotient by the inverse function theorem applied to the action on the disk. Shrinking gives uniqueness since the stabilizer is trivial and the group compact. In finitely many such charts take cutoffs equal to one on smaller open sets that cover, and record the cutoff and its products with all chart coordinates, extended by zero. This is a smooth injective immersion of the compact quotient. Nearby pairs have a common chart with bounded inverse derivative on a smaller compact region. Separated pairs have a positive minimum image distance by compactness. These two bounds give the Lipschitz inverse. We use the actual acting group, so a Lie-algebra outer automorphism need not be silently accepted as a gauge. Include all these functions in $\Phi$. Set exceptional records to a fixed value for measurability, using zero frames at deficient sites. The derivative bound follows from (4) on the regular set. For the weak derivative, multiply each component by a Lipschitz cutoff at every frame it uses. Take the cutoff zero for $s_x<\lambda$, one above $2\lambda$, and of slope $O(1/\lambda)$. The singular value is Lipschitz, and the cut-off functions extend as Lipschitz functions across deficient frames. At fixed regulator the $p$-th power of the norm of the term differentiating a cutoff costs $O(\lambda^{K-p})$ by (4). This vanishes as $\lambda$ goes to zero. The other terms converge by the established $L^p$ bound.

Let $\epsilon^2=\|\Phi(U)-\Phi(V)\|_2^2$. The vertex records give choices of $g_x$ aligning frames and based plaquettes with total squared error $\le C\epsilon^2$. Multiplying $R_e$ on the left and right by the two aligned frames and using $F_xF_x^*=I$ aligns the adjoint link matrices with total squared error $\le C\epsilon^2$. Because the adjoint map embeds $G/Z$ smoothly and injectively into a matrix space, there are central $z_e$ with
```math
       \sum_e d_G(V_e,z_e(gU)_e)^2\le C\epsilon^2 .
```
The number of faces with $(\delta z)_p\ne1$ is at most $C\epsilon^2$. Indeed compare the aligned vertex plaquette record with the product of four aligned links, use the triangle inequality, bounded multiplicity and the fixed positive separation of distinct central elements. In particular there are no such faces for sufficiently small $\epsilon$.

If $\epsilon=0$ these arguments work on a box with the available records alone. A flat center cochain there is removed by integrating it from a basepoint, proving local determination. For (1), take a smooth curve $V(t)$ starting at $U$. The aligning group elements modulo $Z$ are within $O(|t|)$ of the identity for fixed configuration and volume, by surjectivity of the frames and their differentiability. Lift them near the identity. For small $t$ the nearest central link labels are all trivial. Divide the edge estimate by $t^2$ and pass to a convergent subsequence of the rescaled gauge logarithms. This proves (1) with the uniform constant of the edge estimate.

### Repairing a center cochain

A central cochain with $D_0$ defective faces differs on at most $C_d nD_0$ links from a flat one. Here is a direct proof on the torus. Gauge the first direction to one except for a single seam next to a chosen reference slice. The seam carries the winding product $h$ on each first-coordinate circle. Its transverse differences can be nontrivial on at most as many bonds as there are defective faces involving direction one, by multiplying the intervening strip. Replace $h$ by a single constant with at most $C n D_0$ changes. To see the bound, compare values at a uniformly random pair of base sites along a coordinate path. Translation symmetry of these random paths makes the expected number of bad edges encountered at most $n$ times the bad edge count divided by the number of sites. Average over the second site.

Replace every transverse edge by the value on the reference slice. Outside the seam each change along the first-coordinate line requires a defective face, so copying costs at most $nD_0$. Choose the reference slice to have at most $D_0/n$ transverse defects. The preceding bounds were uniform in its choice. Repair this slice inductively in one fewer dimension and copy it to all $n$ slices. The induction starts with the trivial one-dimensional statement. The result is flat, and undoing the gauge preserves the number of changes. This proves (2).

## 3. A lower bound from center twists

Choose $z_*\ne1$ in the center. Set $z_e=z_*$ on the first-direction links with $x_1=0$ and $0\le x_2<n/2$, and one elsewhere. Only $2n^{d-2}$ faces have nontrivial coboundary. Away from a fixed neighborhood of these faces the twist is a local gauge, proving the first line of (3).

For any vertex gauge $g$ and flat center cochain $w$, set
```math
  \eta_e=d_G(z_e U_e,w_e(gU)_e),\quad E=\sum_e\eta_e^2,
  \qquad q_x=d_G(g_x,Z).
```
Bi-invariance gives $|q_x-q_y|\le\eta_{xy}$. Since the unnormalized list $A_x$ is unchanged by *all* central links and transforms equivariantly under vertex gauges, its bounded derivative gives
```math
       s_x^2 q_x^2\le C\sum_{e\in\mathrm{patch}(x)}\eta_e^2 . \tag{5}
```
Indeed $d_G(g,Z)\le C\|\operatorname{Ad}(g)-I\|_{\rm HS}$ by the smooth embedding above.

Partition the torus into rectangular blocks with side lengths between $L=\lceil\sqrt b\rceil$ and $2L$. With probability at least $1-Cn^d e^{-cL^d}$ each block has at least half of its sites satisfying $s_x\ge c_0/\sqrt b$. To prove this, a set containing half a block has a subcollection of at least a fixed fraction of the block size with disjoint fixed-radius patches. For each fixed subcollection condition successively as in (4). Sum over at most $2^{\#\mathrm{block}}$ choices, taking $c_0$ sufficiently small. This choice is independent of $b,n$. On this event
```math
                     \sum_x q_x^2\le C b E .                  \tag{6}
```
Use (5) and bounded overlap on the good sites. The rest follows block by block from the discrete Poincaré estimate around the mean, with constant $C L^2$, and control of the mean by the values on at least half the sites plus the same fluctuation. The Poincaré estimate follows by telescoping along one coordinate at a time, applying Cauchy–Schwarz on each line and averaging the endpoints.

At least half of the first-coordinate circles have different winding products of $z$ and $w$, since the latter is constant. On each such circle either some $\eta_e$ or some $q_x$ is at least a fixed $c_1>0$. Otherwise round every $g_x$ to its nearest center element. The rounded labels would satisfy the exact edge equality by central separation, contradicting the winding. If $q_x\ge c_1$, either it stays above $c_1/2$ along the next $L$ sites, or the sum of squared differences along those links is at least $c_1^2/(4L)$. Thus each of these circles contributes at least $c/L$ to $E+b^{-1}\sum_x q_x^2$. Sum and use (6). This is simultaneous in $g,w$, proving (3).

For the deterministic sharpness assertion take a field with every frame full on one fixed sufficiently large even torus. Such a field exists by (4). Repeat it periodically on larger multiples. The positive minimum $s_x$ is unchanged and (5) gives (6) with a fixed constant. The circle argument uses $L=1$. This gives the claimed linear obstruction for squared distances. The logarithm of the original Wilson density ratio of a twisted pair has absolute value at most $4\beta n^{d-2}$, since only the defective faces change. A uniform geometric comparison must handle such pairs. Their effect on an averaged spectral estimate needs a separate argument.

### 3A. Sharp scales under the actual isotropic Wilson weight

The following estimates use the dynamics of the unmodified finite Wilson law. They distinguish lengths of order $\sqrt\beta$ in lattice units from the physical scales in the question. Take $\beta$ large and the torus side $n\ge C\sqrt\beta$. Work in dimension $d=3,4$ with its isotropic Wilson law, or take a spatial slice of the four-dimensional law and use $d=3$. In this subsection we average over the entire law.

**Proposition 3A.** Write $D_U v=(v_x-\operatorname{Ad}(U_{xy})v_y)_{xy}$ and $\mathcal L_U=D_U^*D_U$ on vertex colors.

1. On any open dyadic cube of side $\ell\le C_0\sqrt\beta$, provided $n\ge 4\ell$, there is a measurable gauge on its vertices with
```math
        \sup_{xy\text{ internal}}\|d_G((gU)_{xy},1)\|_{L^p}
                        \le C_p/\sqrt\beta                       \tag{6a}
```
   for each fixed finite $p\ge1$. The supremum is outside the expectation.
2. For any family of local invariant records of uniformly bounded radius and number per site, differentiable almost surely and satisfying (1) with a fixed constant, every finite $p\ge 2$ satisfies
```math
        \left(n^{-d}\sum_i\mathbb E|\nabla\Phi_i|^p\right)^{1/p}
                          \ge c_p\sqrt\beta .                    \tag{6b}
```
   Thus the cost in Theorem 1 has the correct power of $\beta$, even allowing the records themselves to depend on $\beta,n$. In addition $\max_i\Pr\{|\nabla\Phi_i|\ge c\sqrt\beta\}\ge c'$ for fixed positive constants. For translates of finitely many types this extends (6b) to every finite $p\ge1$.
3. For some fixed $C_1$,
```math
      \mathbb E\,\operatorname{Tr}\mathbf 1_{[0,C_1/\beta]}(\mathcal L_U)
                     \asymp n^d\beta^{-d/2}.
                                                                    \tag{6c}
```
   The least eigenvalue is at least $c/\beta$ except with probability $C n^d e^{-c\beta^{d/2}}$.
4. For the half-seam twist in (3),
```math
        \mathbb E\,D^2(U,zU)\le
            C\bigl(n^{d-1}/\sqrt\beta+\sqrt\beta\,n^{d-2}\bigr). \tag{6d}
```
   Together with (3) this gives exact order $n^{d-1}/\sqrt\beta$ in expectation on logarithmic tuning.

The next argument uses two ideas from the earlier project, a Gaussian comparison for path averages and dyadic subdivision. We include the needed versions, particularly the projection needed for open paths and the location of the supremum in (6a).

### 3B. A Wilson square estimate with one spare axis

Realify the given representation as orthogonal matrices with normalized Frobenius inner product. We use the same letters for group elements and their matrices. In one transverse slice take an average $F=\sum_i p_i P_i$ of transporters over paths with common endpoints, probability weights $p_i$, no repeated edge within a path, and length at most $C_2\beta$. Put $m_e=\sum_{i:e\in P_i}p_i$. Let $F_w$ be its translate by $w$ normal steps, transported back at each endpoint along the two straight normal lines, $1\le w<n$. Then
```math
        \|\,|F-F_w|\,\|_{L^p}
            \le C_p \sqrt{\frac{w}{\beta}\sum_e m_e^2}.         \tag{6e}
```

Here is a proof specialized from the [averaged estimate in Gaussian concentration for Wilson strips](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/gaussian-strips.tex). Up to constants the one-cut unprojected transfer kernel is
$K(X,Y)=M(X)M(Y)\exp(\beta\sum_e(X_e,Y_e))$
where $M$ is the square root of the transverse Boltzmann weight. Let $\Pi$ be vertex gauge averaging. Then $K$ commutes with $\Pi$, and $Z=\operatorname{Tr}(\Pi K^n)$ is the corresponding periodic normalization. The kernel $K$ is positive by the Gaussian factorization below. Integrating normal links on the complement of the marked interval inserts $\Pi K$ there. On the marked interval their gauges can instead be absorbed into successive transverse slices, which puts $F_w$ in the transported frames.

For a fixed orthogonal matrix $Y_e$, take the orthogonal polar factor of $Y_e+\xi_e/\sqrt\beta$, with $\xi_e$ independent standard Gaussian matrices in this normalization. Its mean is $c_\beta Y_e$ by orthogonal invariance and $|1-c_\beta|\le C/\beta$. Indeed its distance to $Y_e$ is at most $2|\xi_e|/\sqrt\beta$ and the trace deficit is half the squared chord. Divide by $c_\beta$, using large $\beta$. For either orientation first take the orthogonal word with the transpose for reverse traversal and then multiply it by $c_\beta^{-|P_i|}$. One must transpose, not invert, a normalized factor. Replacing each edge by this normalized polar factor gives an unbiased estimator $\widehat F$ since no path repeats an edge. Its operator norm is bounded by $\max_i c_\beta^{-|P_i|}\le C$. Changing one polar factor has Lipschitz cost $C m_e$. For any bounded matrix $D$, exposure of the independent factors gives
```math
     \mathbb E\exp(\lambda(D,\widehat F-F))
             \le e^{C\lambda^2\sum m_e^2/\beta}.
```
In fact each martingale difference after division by $m_e$ is a centered Lipschitz function of that factor, with a uniform exponential moment for a small constant times $\beta$ times its square by the distance estimate. The Gaussian moment-generating bound follows by the centered Taylor remainder for $|\lambda|\le\sqrt\beta$ and completing the square above it.

For independent standard Gaussian matrices $Z_e'$ write $q_X=\exp\big(\sum_e[\sqrt\beta(X_e,Z'_e)-\beta|X_e|^2/2]\big)$, with both terms summed over $e$. The integral of $M(X)q_X M(Y)q_Y$ is $K(X,Y)$. Under its normalized density $Z'/\sqrt\beta-X=Y+\xi/\sqrt\beta$. Put $f(X)=\lambda(D,F(X))$, $b_X=f(X)-\lambda(D,\widehat F(Z'/\sqrt\beta-X))$, and $A_\pm(Z',X)=M(X)q_X e^{\pm b_X/2}$. Jensen's inequality and then Cauchy–Schwarz for the shared noises give the pointwise kernel bounds
```math
    K(X,Y)e^{f(X)-f(Y)}\le (A_+^*A_-)(X,Y),
    \qquad (A_\pm^*A_\pm)(X,Y)\le e^{C u}K(X,Y),
    \quad u=\lambda^2\sum_e m_e^2/\beta .
```

To keep the gauge projection for an open path, introduce one auxiliary group variable with half-step symmetric probability kernel $Q(g,h)$ proportional to $\exp(Bw\,\chi(g^{-1}h))$, where $\chi$ is normalized real trace and $B$ a large constant. Its mean increment matrix $R$ commutes with $G$, is symmetric and satisfies $\|I-R\|\le C/(Bw)$ by the quadratic defect near the identity and compactness away from it. Hence $\sup_{j\le2w}\|R^{-j}\|\le C$. Also $\|Q^{2n}\|_\infty\le C$ as a density. In a product of $2n$ increments changing the final endpoint by $\exp(tV)$, translate vertex $j$ on the right by $\exp(jtV/(2n))$. Conjugation invariance distributes the tilt equally. For $|V|=1$ the log density of the convolution has second derivative at least $-CBw/(2n)$, since the variance term is nonnegative. Integrating on a fixed ball at its maximum proves the bound.

Start this chain at a Haar variable $\theta_0$ and use its intermediate value $h$ after $2j+1$ half-steps for the coefficient $D=h R^{-(2j+1)}$ on marked cut $j$. Its conditional mean given $\theta_0$ equals $\theta_0$. Jensen and telescoping therefore bound the moment of $\lambda(\theta_0,F-F_w)$ by the integral of the product of these cut tilts. In the trace this uses two $Q$ factors per marked cut, and the projection on constants in the auxiliary variable on the complement. Average simultaneously over the vertex gauges and their left and right endpoint actions on the auxiliary variable, writing $P$ for this projection. Each marked kernel commutes with $P$, since the intermediate variable transforms the same way, and the complementary kernels already project into that space. Thus one can insert $P$ on both sides of every marked kernel.

Include $Q(g,h)$ in each factor $A_\pm$, with $g$ the input auxiliary variable and $h$ the integration variable. The preceding pointwise estimates and Schatten Hölder give a kernel majorant $PA_+^*A_-P$ of Schatten $n$-norm at most $e^{Cu}\|P(K\otimes Q^2)P\|_n$. Indeed bound the two $2n$-norms of $A_\pm P$ by taking traces of the $n$-th powers of the two positive same-sign kernels. Their entries are nonnegative, so the pointwise bounds apply in the cyclic integrals. The $n$-th power of the remaining norm equals $\operatorname{Tr}P(K^n\otimes Q^{2n})\le C Z$ by integrating the single projection and bounding the auxiliary density. Each complementary cut has norm $Z^{1/n}$. A final Schatten Hölder bound on the cyclic product after pointwise replacement and division by $Z$ gives $C e^{Cwu}$. The finite-dimensional span of matrix differences has the property that every unit vector $D'$ in it satisfies $\Pr_{\theta_0}\{(\theta_0,D')\ge c\}\ge c$. This follows by compactness since the pairing has zero mean and is not identically zero. The difference $F-F_w$ belongs to that span. Exponential Markov and integration of the resulting Gaussian tail prove (6e).

For a square of side $s\le C_0\sqrt\beta$, translate one straight side in a spare transverse direction by a uniformly chosen number of steps from $0$ through $\lceil\sqrt s\rceil-1$, joining both ends by straight connectors. Let $F$ be this average. Each translated path differs from the original in $L^p$ by at most $C_p s^{3/4}/\sqrt\beta$ by (6e) for a single straight path, applied with the spare axis as normal. The average has $\sum m_e^2\le 2\lceil\sqrt s\rceil+s/\lceil\sqrt s\rceil$. Apply (6e) to it in the square's other direction over $s$ steps and use the same single-path bound on the opposite side. Consequently
```math
           \|\,|U_{\square_s}-1|\,\|_p
                            \le C_p s^{3/4}/\sqrt\beta .        \tag{6f}
```
This estimate suffices below. Only two ordinary translations and a third axis are needed.

### 3C. Local gauges in moment norms

Use the subdivision principle from the [initial small frames argument](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/conditional-thermal.tex). In the given dyadic cube require every aligned square on the nested grids to have chord below a fixed small $\eta$. The probability of failure is $O_P(\beta^{-P})$ for every fixed $P$, meaning bounded by $C_P\beta^{-P}$. Indeed there are $O(\ell^d)$ squares in total and the largest right side of (6f) is $O_p(\beta^{-1/8})$. Use a sufficiently high moment. On failure use the identity gauge.

At the top grid use frames transported to the corners from one corner along coordinate paths. Commuting coordinate segments bounds each resulting chord by a constant times the sum of the top square chords. Going from spacing $2s$ to $s$, extend each new vertex frame by transporting the frames at the corners of its smallest old face to the new vertex along shortest grid paths, averaging the matrices and projecting to the nearest group matrix. This is uniquely smooth in a fixed tubular neighborhood. At any sufficiently small diameter the projection between two such averages in the same small ball is Lipschitz with constant $1+\delta$ for any preassigned $\delta>0$, since the derivative on the group is orthogonal projection.

For a child edge, compare the two endpoint averages after transport along it. The corners contributing at one end are half the corners at the other. Pair each shared corner with its old neighbor in the edge direction. For the shared corners, differences of routes cost only the sum of a bounded number of spacing-$s$ square chords, by interchanging steps and cancelling backtracks. For the other corners add the corresponding old edge chord. Projection is equivariant under group multiplication. Thus the child chord is bounded by $(1+\delta)/2$ times an **average** of parallel parent chords plus a fixed constant times a sum of nearby square chords. The transported frames used in any one average have diameter at most a constant times the largest parent chord and largest small square chord combined, by the same path comparison. Choose $(1+\delta)/2=\alpha<2^{-3/4}$. Then choose $\eta$ small enough that the maximum recurrence remains in the projection neighborhood throughout.

Take the $L^p$ norm on the common good event and then maximize over the individual edges of each grid. The bound is $a_s\le\alpha a_{2s}+C_p s^{3/4}/\sqrt\beta$, with $a_\ell\le C_p\ell^{3/4}/\sqrt\beta$. Summation gives $a_1\le C_p/\sqrt\beta$. The complementary event costs an arbitrarily high inverse power by bounded diameter. Compactness and faithfulness compare the chord with $d_G$. This proves (6a). The argument controls the norm of each edge separately.

### 3D. Necessity of large derivatives and size of the vertex spectrum

First compare with the auxiliary law $\nu$ of independent links uniform on the geodesic ball of radius $\beta^{-1/2}$ around one. For any nonnegative gauge-invariant measurable function $F$ of links in a fixed-radius patch,
```math
                            \mathbb E_\mu F\ge c\,\mathbb E_\nu F .    \tag{6g}
```
The constant depends only on the radius and group data. For a spatial patch take the full Wilson law in the argument. With probability at least $1/2$ all links of the patch and the incident plaquettes lie in a cube admitting a common gauge with link distances at most $C/\sqrt\beta$, by (6a) on a fixed cube. In fact the elementary plaquette moment in (6e) and a fixed spanning tree suffice. On this event independently left multiply the links of the patch by Haar displacements uniform on balls of radius $(C+1)/\sqrt\beta$. In that common gauge the displacements still have the same distributions by conjugation invariance. Each displaced link law dominates a fixed positive multiple of its $\nu$ law, since the larger translated ball contains the smaller ball and their volume ratio is bounded. Gauge invariance allows us to use this for $F$. Conversely, holding the displacements fixed, the change of variables preserves product Haar. Both the old and the new plaquettes touching the patch have defects $O(1/\beta)$, so the density ratio is bounded by a fixed constant on the event. Integrating the two estimates proves (6g), including for arbitrarily concentrated tests.

The same proof gives a lower bound $e^{-Ck}$ in place of $c$ for a jointly invariant function of $k$ patches in vertex-disjoint fixed cubes. Here is how to avoid requiring $k$ separate good events. The expected sum of squared local gauged link distances plus the sum of defects of all incident plaquettes is $O(k/\beta)$ by (6a) and (6e). With probability at least $1/2$ this sum is at most $Ck/\beta$. Use independent Haar displacements with density proportional to $\exp(-\beta d_G(h,1)^2)$. When the final links all lie in the target balls in the chosen gauges, the sum of squared displacement distances is at most $C'k/\beta$. Restrict to this last bound in the displacement integral, a condition independent of the field for fixed displacements. The Gaussian density there dominates $e^{-C''k}$ times the product density required to reach the target balls, by the $O(\beta^{-m/2})$ one-link normalizer. The new incident defects still sum to $O(k/\beta)$ by bounded multiplicity and the triangle inequality. The density comparison in the change of variables therefore costs only $e^{O(k)}$. This is a one-sided estimate and provides no decorrelation between distant patches.

Now work under $\nu$, which is absolutely continuous relative to the Wilson law at finite volume. Take an open dyadic cube of side $\ell\asymp c_*\sqrt\beta$ with $c_*$ small. For mean-zero vertex fields the discrete Poincaré bound used in (6) gives
```math
   \|(D_U-D_0)v\|_2\le C\beta^{-1/2}\|v\|_2
                         \le C c_*\|D_0v\|_2
```
where $D_0$ is the ordinary difference and all norms use counting measure.

Take two disjoint compactly supported smooth stream functions in the interior of the unit cube with nonzero derivative in the first two axes. Sample $\ell f(x/\ell)$, and apply the backward differences in directions two and one, with opposite signs, to produce first and second link components. The ordinary divergence is exactly zero by commutation. Tensoring with constant Lie colors gives a $2m$-dimensional space for large $\ell$. Unit coefficient vectors give fields with norm comparable to $\ell^{d/2}$, bounded components and first differences $O(1/\ell)$, by the Riemann sum limit. Their projections onto the image of $D_U$ on mean-zero fields have norm at most $C c_*$ times their norm, by the last inequality and orthogonality to ordinary gradients. The orthogonal remainder of $\operatorname{im}D_U$ has dimension at most $m$. Choose a unit coefficient vector orthogonal to that remainder and extend its field $X$ by zero. Thus the left side of (1) is at least $c\ell^d$, since ignoring all exterior links only lowers the distance.

On the support of any local record meeting $X$, subtract the infinitesimal gauge given by the linear vertex function whose ordinary differences equal the value of $X$ at the center of the patch. Choose that function to vanish at the center, so its values are uniformly bounded on the fixed patch. The remainder on every relevant link has magnitude $O(\ell^{-1}+\beta^{-1/2})$. The record's derivative annihilates the gauge. With $G_i=|\nabla\Phi_i|$, we obtain
```math
               c\ell^d\le C\ell^{-2}\sum_{i\text{ near cube}} G_i^2 .
```
Sum over disjoint interior test cubes of positive volume fraction and bounded overlap of their neighborhoods. Then $\sum_i G_i^2\ge c n^d\beta$ almost surely under $\nu$. The square of the gradient norm of each local invariant is an invariant of the same patch by isometry, so integrating and using (6g) proves (6b) at $p=2$. Hölder gives all larger exponents.

For the probability statement at least one event $G_i\ge c_0\sqrt\beta$ must occur almost surely under $\nu$, with $c_0$ small by the last sum. The intersection graph of supports has bounded degree $D_*$. If all these events had probabilities at most $t(1-t)^{D_*}$ for some fixed $0<t<1$, a positive probability of avoiding all would follow. Indeed condition each event on nonoccurrence of any others. Removing conditions on its at most $D_*$ neighbors bounds the numerator by its unconditional probability times the probability of avoiding its nonneighbors, by independence. The denominator is at least that avoidance probability times $(1-t)^{D_*}$ by induction on the number of conditions, exposing the neighbors one by one. This proves the conditional upper bound $t$ and hence strict positivity of the full avoidance probability. Therefore some individual event has fixed positive $\nu$-probability. Apply (6g) again. Translation invariance gives the claim for all homogeneous finite-type families.

For the lower edge in (6c) repeat (5)–(6) with $q_x=|v_x|$ and $\eta_e=|(D_Uv)_e|$. Indeed differentiating the equivariance of $A_x$ gives $\operatorname{ad}(v_x)A_x$ along the gauge motion. Its norm dominates $c s_x |v_x|$, and the derivative of $A_x$ is uniformly bounded. The same good-site argument applies. To get enough modes at the matching scale, take disjoint separated cubes of side $\ell\asymp\sqrt\beta$. In the local gauges of (6a) a smoothly sampled scalar bump times a constant color has norm squared comparable to $\ell^d$ and expected covariant energy at most $C\ell^d/\beta$. With probability at least $1/2$ in each cube this supplies a vector of Rayleigh quotient at most $C_1/\beta$. The vectors in distinct successful cubes have disjoint supports even after taking differences, so min–max and linearity of expectation suffice. Conversely, the trace of $e^{-\beta\mathcal L_U}$ is bounded by $m$ times the scalar heat trace by expanding in closed walks and bounding the trace of each orthogonal product by $m$. The scalar trace is $\big(\sum_{k=0}^{n-1}e^{-4\beta\sin^2(\pi k/n)}\big)^d\le C(1+n/\sqrt\beta)^d$. This proves (6c).

### 3E. A matching upper cost for the center seam

Let $\ell\asymp\sqrt\beta$ be dyadic, $n\ge 8\ell$. Cover the torus by cubes of side $\ell$ with bounded multiplicity and cutoffs $f_j$ supported inside them, so $\sum_j f_j^2=1$ and adjacent values differ by at most $C/\ell$. Equally spaced centers up to rounding with gaps at most $\ell/3$, tensor tent functions and pointwise normalization give one such cover. In each chosen local gauge $g^j$ take an independent standard Gaussian Lie vector $Z_j$, independent also of the links, and let
```math
             B_x=\sum_j f_j(x)\operatorname{Ad}(g_x^j)^{-1} Z_j .
```
For each fixed field these are individually standard and jointly Gaussian. Equation (6a) gives
$\mathbb E_{U,Z}|B_x-\operatorname{Ad}(U_{xy})B_y|^2\le C/\beta$
by summing the bounded number of squared coefficient differences.

Fix $H$ in a Cartan algebra with $\exp H=z_*^{-1}$, possible by compact connectedness. For a regular Lie vector $B=\operatorname{Ad}(g)h$ with $h$ in a fixed open Weyl chamber set $J(B)=\operatorname{Ad}(g)H$. This is well defined since the centralizer of $h$ is the maximal torus. It is equivariant. Write $r(B)$ for the singular value of $\operatorname{ad}B$ at rank $m-\operatorname{rank}G$ in decreasing order. It is Lipschitz, positive at regular points, zero elsewhere. The derivative of $J$ is bounded by $C/r(B)$, as one sees by inverting $\operatorname{ad}h$ in the orbit directions and using constancy in the Cartan directions. Integrating on a segment of length below $c r(B)$, and using boundedness for larger separations, gives
```math
                |J(B')-J(B)|\le C |B'-B|/r(B)
```
for regular endpoints.

For standard Gaussian $B$, $\mathbb E[(1+|B|^2)/r(B)^2]<\infty$. Indeed in Cartan coordinates the Jacobian is a constant times the product of the squares of positive roots, since each real root plane contributes the determinant of its bracket with $h$. Dividing by the square of the smallest absolute root is locally bounded on compact sets and of polynomial growth at infinity. For a jointly standard-marginal Gaussian pair $B,B'$ with mean squared difference $v$, linear regression gives $\mathbb E[|B'-B|^2\mid B]\le v(1+|B|^2)$, by bounding the squared Frobenius norm of the regression difference matrix and the residual variance separately by $v$. Hence $\mathbb E|J(B')-J(B)|^2\le Cv$. Applying this conditionally on the Wilson field and using equivariance gives colors $H_x=J(B_x)$ with $\exp H_x=z_*^{-1}$ and
$\mathbb E_{U,Z}|H_x-\operatorname{Ad}(U_{xy})H_y|^2\le C/\beta$.

In the strip $1\le x_1\le\ell$, $0\le x_2<n/2$, take the vertex gauge
$g_x=\exp((1-(x_1-1)/\ell)H_x)$
and use the identity elsewhere. The jump across $x_1=0$ matches the prescribed twist exactly. Inside and at the far end of the strip each link contributes expected squared error at most $C(\ell^{-2}+\beta^{-1})$ by smoothness on a bounded ball. Only $O(\ell n^{d-2})$ links at the two transverse ends need the diameter bound. There are $O(\ell n^{d-1})$ remaining affected links. The minimum is bounded by the mean over these choices of gauge, proving (6d).

### 3F. Global link control and entropy at a partition

Here the Wilson law is isotropic on the full $d$-torus, $d=3,4$, with $\beta$ large and $n\ge 8\lceil\beta\rceil$. Split each coordinate circle into at least two nonempty intervals, possibly of different lengths, and take their Cartesian products as cells. Let $B$ count the cells, $N$ the links crossing between them, $P_c$ the plaquettes meeting more than one cell, $m=\dim G$ and $w_0=\int_G W\,dg>0$. Denote the full law by $\mu$ and its marginal on internal links by $P$. Write $Q$ for the product of the separate internal cell marginals, and $\widetilde Q$ for the product of the marginals on **all** positive links assigned by their initial vertex. Let $\operatorname{KL}$ denote relative entropy in natural logarithms.

**Theorem 3F.** Uniformly over these choices,
```math
 \begin{aligned}
 \operatorname{KL}(P\|Q)+\operatorname{KL}(Q\|P)&\le C N,\\
 \operatorname{KL}(\mu\|\widetilde Q)
             &=\tfrac m2(N-B+1)\log\beta+O(N),\\
 \operatorname{KL}(\widetilde Q\|\mu)
             &=\beta w_0 P_c-\tfrac m2(N-B+1)\log\beta+O(N).
 \end{aligned}                                                   \tag{6h}
```
Thus reading just the internal links changes the order of the comparison. The first line also applies to independent internal draws followed by **exact conditional refilling** of the crossing links, by the chain rule for entropy in both directions. Here $N$ counts microscopic links. At a fixed physical cut in four dimensions this count grows like $a^{-3}$.

#### Joining local gauges

We first show that auxiliary randomness and the Wilson field can produce a vertex gauge $h$ on the whole torus with
```math
          \sup_{xy}\mathbb E\,d_G(h_x U_{xy} h_y^{-1},1)^2
                               \le C/\beta .                     \tag{6i}
```
The supremum is again outside the expectation. This estimate also implies a deterministic choice with the corresponding bound on the mean sum of costs, by minimizing the sum. The scale cannot be improved in general. Around each face the squared holonomy distance is at most four times the sum of squared link distances in any gauge. Conversely for one plaquette, freezing all but one link gives probability at most $C t^m$ of distance below $t/\sqrt\beta$. Indeed the conditional log density has Hessian bounded by $C\beta$, so at the maximum integration over a radius $1/\sqrt\beta$ ball bounds the density by $C\beta^{m/2}$.

Here is the interpolation on the simply connected compact covering group $\widetilde G$, with its lifted metric. There is a bounded measurable logarithm $L_0$ on it satisfying
```math
           \mathbb E_H|L_0(HA)-L_0(HB')|^2
                          \le C d_{\widetilde G}(A,B')^2          \tag{6j}
```
for any two group elements and a Haar variable $H$. On the regular set, write $u=k\exp X\,k^{-1}$ with $X$ in a fixed open Weyl alcove and put $L_0(u)=\operatorname{Ad}(k) X$. For the simply connected group the alcove representative is unique and the regular centralizer is the torus. The singular set has zero Haar measure and one can choose a shortest measurable logarithm there. Let $r(u)$ be the singular value in position $m-\operatorname{rank}G$ of $I-\operatorname{Ad}(u)$ in decreasing order. This is Lipschitz. The derivative of $L_0$ has norm at most $C/r(u)$, by differentiating conjugation in the orbit directions and the exponential on the torus directions. Along a geodesic of length at most $c r(u)$ the same bound holds with a larger constant. For larger separations boundedness gives the estimate with the same inverse-power factor. Finally $\int r(u)^{-2}\,du<\infty$. In Weyl integration the density is proportional to $\prod_{\alpha>0}|1-\exp(i\alpha(X))|^2$ in the convention of real roots, and the denominator cancels the smallest of these factors. This proves (6j).

Partition the torus independently of the links into boxes of side between $\lceil\beta\rceil$ and $2\lceil\beta\rceil$ in each coordinate, with a uniform translation of the partition. Each link crosses a box boundary with probability $O(1/\beta)$. Inside each box cover the vertices by patches of dyadic side $\ell\asymp\sqrt\beta$ with bounded overlap and cutoffs $0\le f_j\le1$ changing by $O(1/\ell)$ per step. Every vertex has at least one cutoff equal to one. One may take tensor products of grid tents with a flat middle half and centers at gaps at most $\ell/3$, restricting them at the outer boundary. Use the local gauges (6a) on the whole patches before restriction. With probability $1-O(\beta^{-2})$ per box all the transformed links on all its patches have distance less than a fixed small constant, by a high moment and the polynomial number of links. In particular each elementary face in the box has small holonomy, since the covering by middle halves puts each such face inside some patch for large $\ell$. On failure take the identity gauge on that box.

On success lift the box links to $\widetilde G$ so every face has its near-identity lift. To verify this step, start with arbitrary lifts and compare each face with its unique small lift. The discrepancies belong to the finite central kernel of the cover. They form a closed two-cochain. In the ordered boundary product of the six faces of a cube, transported to a common base and oriented so that links cancel, the discrepancy of the small lifts is central and lies within six times the small-face radius of one. Taking this radius below the central separation divided by six forces that product to be one. On a contractible box the two-cochain is exact. Correct the link lifts by a central cochain. Next lift each local gauge on its patch intersected with the box. The small lifts of that gauge's transformed links differ from the transformed lifts only by a flat central cochain, since the products around each face are both near one and project to the same element. The patch intersection is contractible. Adjust the lifted vertex gauges by central elements to make the transformed links the small lifts. These are finite choices and can be made measurably.

Start with any gauge $g$ on the lifted box. For each patch $j$ in turn, take a fresh independent Haar $H_j$ and use its local lifted gauge $g^j$ to replace
```math
            g_x\ \longleftarrow\
  \exp\!\big(f_j(x)L_0(H_jg_x^j g_x^{-1})\big)\,g_x .
```
Only sites where the cutoff is positive need updating. For a link with both endpoints updated compare the two formulas after transporting the first frame along the link. The formula is equivariant under simultaneous right multiplication of both frames at a site. The arguments of the two logarithms before multiplication by $H_j$ thus differ by at most the old edge error plus the local gauge edge error. By (6j), smoothness of the exponential on a bounded ball and the cutoff variation, the conditional expected new squared error is bounded by $C$ times the sum of the two squared errors and $\ell^{-2}$. If just one endpoint is updated, its cutoff is $O(1/\ell)$ and boundedness suffices. When $f_j(x)=1$, the new gauge at $x$ equals $H_jg_x^j$ and at $y$ it is within $C/\ell$ of $H_jg_y^j$. This step eliminates the old error entirely. There are only boundedly many updates touching the edge. Starting at that eliminating step and iterating the expected estimates gives expected squared error $O(1/\beta)$ by (6a), using the estimates with the indicator of the success event. Project back to $G$. Across the partition boundaries and on failed boxes use bounded diameter. This proves (6i), including for nontrivial quotients.

#### The integral over crossing links

Write $X$ for the internal links. Integrate the factors of the $P_c$ crossing plaquettes over the crossing links with product Haar and call the result $K(X)$. Let $A(X)$ be the sum over cells of the minimum, over gauges of each cell, of the sum of squared distances to one on internal links appearing in crossing plaquettes. By (6i) and bounded multiplicity,
$\mathbb E_P A=\mathbb E_Q A\le CN/\beta$.
Put $z_\beta=\int_G e^{-\beta W(h)}\,dh\asymp\beta^{-m/2}$ by compactness and the nondegenerate minimum. We claim
```math
 z_\beta^{\,N-B+1}\exp[-C(N+\beta A(X))]
              \ \le K(X)\le\ z_\beta^{\,N-B+1-d}.              \tag{6k}
```

For the lower bound put $X$ in the minimizing gauges, which does not change the integral. The cells form a coarse product of circles, allowing parallel edges for two intervals. Take a coarse spanning tree and choose one crossing link of each of its $B-1$ edges. Integrate these links freely. Their values determine coarse vertex orientations $u_a$ with the chosen link on $ab$ equal to $u_a u_b^{-1}$, by recursion along the tree. Restrict every other crossing link on that face or any other face $ab$ to a radius $1/\sqrt\beta$ ball around $u_a u_b^{-1}$. The volume is at least $e^{-CN}z_\beta^{N-B+1}$. Each crossing plaquette is close to a telescoping product of coarse orientations, with errors from the balls and its internal links. Thus the sum of crossing defects is bounded by $C(N/\beta+A(X))$.

For the upper bound, a coarse face contains one crossing link at each site of its transverse grid. Choose one representative and a spanning tree of that grid. Each tree step corresponds to a plaquette with just two crossing links. Keep these factors, ignoring the other plaquettes of the same type. Change variables on that face to the representative link and the holonomies of the tree plaquettes. This preserves product Haar by successive translations and inversions. Every other crossing link on that face becomes a left and right translate of the representative for fixed tree holonomies. There are $dB$ coarse faces and $N-dB$ tree plaquettes.

It remains to keep $dB-B+1-d$ plaquettes with four crossing links. The following triangular choice deals explicitly with the periodic topology. Index a coarse positive $j$-edge by its starting cell $x$, with coordinates $0\le x_i<n_i$ on the coarse circles. Call the edge wrapping if $x_j=n_j-1$. Scan the coordinates in order. An index $i\ne j$ is eligible when $x_i\ne0$, and $i=j$ is eligible for a nonwrapping edge. If no index is eligible this is one of the $d$ bare winding edges. If the first eligible index is $j$, leave the edge unpaired. These latter edges number $\sum_j(n_j-1)\prod_{k>j}n_k=B-1$. Otherwise the first eligible index $i\ne j$ pairs this edge with the coarse $ij$-plaquette starting at $x-e_i$. Keep one fine four-crossing plaquette at that corner.

Order the paired edges, nonwrapping before wrapping, then by increasing sum of coordinates other than the edge direction. Every other edge of the chosen plaquette is unpaired, a bare winding, or earlier in this order. Indeed the opposite $j$-edge has one smaller transverse sum. The two $i$-edges do not wrap in direction $i$. If $j>i$ their first eligible index is $i$, and if $j<i$ the paired $j$-edge must wrap. This proves triangularity, including distinctness of all the chosen plaquettes. For fixed tree holonomies each corner factor uses its paired representative exactly once up to translations and inversion. Integrate the paired representatives from last to first, gaining $z_\beta$ each time. Integrate the remaining tree holonomies. Dropping only factors at most one proves the upper bound in (6k).

#### Relative entropies

The internal marginal density consists of the cell-internal factors times $K(X)$, divided by a constant. In the sum of the two internal relative entropies all single-cell functions cancel because $P,Q$ have the same cell marginals. The result is $(\mathbb E_P-\mathbb E_Q)\log K$. By (6k), for both measures the expected log is
$(N-B+1)\log z_\beta+O(N)$,
using $\log\beta=O(N)$. This proves the first line of (6h).

Each cell's outgoing links end at distinct exterior vertices because the cells are products of intervals, with at least two intervals per axis. Gauge averaging at those vertices makes these links independent Haar even given the internal links of that cell. Hence $\widetilde Q$ is the product of $Q$ and independent Haar laws on the crossing links. Their conditional density under $\mu$ is the exponential of minus $\beta$ times the sum of crossing defects, divided by $K(X)$. The expected sum of defects is $O(N/\beta)$ under $\mu$ by the elementary square estimate, and exactly $w_0 P_c$ under $\widetilde Q$ because each crossing plaquette contains an independent Haar link. The relative entropy chain rule and the two log estimates prove the remaining lines of (6h).

This computation concerns the microscopic Wilson action. The earlier [surface preparation problem](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/surface-entropy.tex) concerns observed block fields after integrating many finer scales. Passing to that setting with a constant measured per **observed** boundary link would require additional estimates. In particular an entropy cost proportional to microscopic area gives no strict contraction at a fixed physical distance.

### 3G. Rare fields and two different Rényi thresholds

This subsection uses the actual Wilson transfer in its vacuum at fixed spatial side $n\ge8\lceil\beta\rceil$, with infinite time. Put $V=n^3$. Let $\mu_0$ be the vacuum law of the spatial links, $P_k$ the law of two complete spatial configurations $k$ time steps apart, and $Q=\mu_0\otimes\mu_0$. For $\alpha>1$ put
```math
       D_\alpha(P\|Q)=\frac{1}{\alpha-1}
         \log\int \left(\frac{dP}{dQ}\right)^\alpha\,dQ,
       \qquad D_1=\operatorname{KL}.
```
Increasing the order weights the tail of a likelihood ratio more heavily.

**Theorem 3G.** There are constants independent of $n,\beta$ at large $\beta$ such that for all integers $k\ge1$,
```math
 \begin{aligned}
             D_\alpha(P_k\|Q)&\le C V             &&(1\le\alpha\le2),\\
             D_1(Q\|P_k)&\le C V .
 \end{aligned}                                                  \tag{6l}
```
For each fixed order in the indicated open ranges there are $c_\alpha,c'_\alpha>0$ such that for $1\le k\le c'_\alpha\beta^{1/4}$,
```math
 \begin{aligned}
             D_\alpha(P_k\|Q)&\ge c_\alpha\beta V/k^3 &&(\alpha>2),\\
             D_\alpha(Q\|P_k)&\ge c_\alpha\beta V/k^3 &&(\alpha>1).
 \end{aligned}                                                  \tag{6m}
```
At any fixed $k$ both large-order quantities have exact order $\beta V$. In particular a bound per site uniform in weak coupling stops at order two in the forward direction and at order one in the reverse direction. For any $k=o(\beta^{1/4})$ the large-order quantities per site diverge. The estimates do not assert boundedness at longer lags. All likelihood ratios here are separately gauge invariant in both endpoint configurations, so passage to the complete gauge orbits preserves the assertions.

#### Transfer normalization and short-order bounds

Set $D=3V$, use product spatial Haar $dX$, let $S(X)$ be the sum of spatial defects and $M(X)=\exp(-\beta S(X)/2)$. The normalized **kinetic** kernel before gauge averaging is
```math
              J(X,Y)=z_\beta^{-D}
                \exp[-\beta|X-Y|^2/2] ,
```
where the squared chord sums over the spatial links. It is Markov. Write
```math
       T=M J M\Pi,\qquad \lambda=\|T\|,\qquad
       T\psi=\lambda\psi,\quad\psi>0,\quad\|\psi\|_2=1 .
```
The projection $\Pi$ averages vertex gauges. The kernel $T$ is continuous, strictly positive and nonnegative as an operator. The positive top eigenfunction agrees with that of $MJM$, since the latter commutes with gauges and has a simple top eigenvalue. Periodic temporal limits at this fixed $n,\beta$ give
```math
   d\mu_0=\psi^2\,dX,\qquad
   dP_k=\lambda^{-k}\psi(X)T^k(X,Y)\psi(Y)\,dX\,dY .
```
These formulas follow by the spectral theorem on the complementary part of the periodic cylinder. In particular
```math
                  D_2(P_k\|Q)=\log\operatorname{Tr}(T/\lambda)^{2k}.
```

Put $h=D-V+1$. For the time crossing integral
$K(X,Y)=z_\beta^D(J\Pi)(X,Y)$,
integrating only the factors on a spatial spanning tree gives $K\le z_\beta^{V-1}$. If both fields have gauges with summed squared distances to one $\mathcal A(X),\mathcal A(Y)$, the ball argument of (6k) on this one tree gives
```math
       K(X,Y)\ge z_\beta^{V-1}
                \exp[-C(V+\beta \mathcal A(X)+\beta \mathcal A(Y))].
```
Here $\mathcal A$ will denote the minimum of the sum over gauges. The set with each link within $1/\sqrt\beta$ of one in some gauge has Haar volume at least $e^{-CV} z_\beta^h$. To see this, gauge all tree links to one, leaving the $h$ other links independent Haar. On that set $M\ge e^{-CV}$. Testing $T$ on its indicator gives $e^{-CV}\le\lambda\le1$. On the full spatial torus
$\int M^2\,dX\le z_\beta^{h-3}$
by the triangular plaquette elimination of (6k) with singleton cells in dimension three. The number $V$ grows at least as a constant times $\beta^3$, so powers of $z_\beta^{-1}$ with constant exponents cost at most $e^{CV}$. Therefore
$\operatorname{Tr}T^2\le z_\beta^{-2h}(\int M^2)^2\le z_\beta^{-6}$.
This proves the forward estimate by monotonicity of the Rényi order and of the heat trace in $k$.

For $k=1$ the log likelihood ratio differs from $\log K$ only by single-endpoint functions. They cancel in the symmetrized entropy. The preceding two bounds and $\mathbb E_{\mu_0}\mathcal A(X)\le CV/\beta$ prove the reverse estimate. The last fact follows from (6i) on spatial slices using (6a), uniformly before sending the temporal period to infinity. The argument of (6e) works on rectangular tori with the period in the normal direction in place of $n$. One can use just the three spatial directions for (6a). Minima of the distance cost are continuous at fixed spatial volume. Finally the ground-state Markov transition on the second coordinate takes $P_k,Q$ to $P_{k+1},Q$, so the data-processing inequality gives the reverse bound at every lag.

#### A tail estimate for a specified set of faces

For any finite list $\mathcal P$ of distinct plaquettes in spacetime,
```math
        \mathbb E\exp\left(c\beta\sum_{p\in\mathcal P}W(U_p)\right)
                           \le e^{C|\mathcal P|}.                \tag{6n}
```
Here is the elementary Gaussian comparison, a weaker form of the earlier [plaquette domination estimate](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/plane-covers.tex). Work first on finite tori. Assign each face to one of its directions and use ordinary Hölder over four directions. For one assigned set, using its direction as time, the moment at coefficient $\beta/2$ halves the coupling on just those crossing bonds. In the real Euclidean embedding of dimension $d_0$, the integral kernel with exponent $-\beta |X-Y|^2/4$ is bounded above in quadratic form by $2^{d_0/2}$ times the one with exponent $-\beta |X-Y|^2/2$. Compare their Gaussian Fourier densities and then restrict to the group. The order persists under tensor products of the positive kernels, multiplication on both sides by the spatial factors and orthogonal gauge compression. Keep the same normalization in both kernels. Apply Schatten Hölder over the cuts with exponent the temporal period and eigenvalue monotonicity of each positive cut. The ratio of traces is at most $2^{d_0/2}$ per changed plaquette. This proves (6n), for example with $c=1/8$, and it passes to the temporal limit.

#### A field expensive to reach and inexpensive to repeat

Choose $A_1,A_2\in\mathfrak g$ with noncommuting exponentials. For an integer $l\ge2$ use the coherent spatial field $X^{(l)}$ with constant links $\exp(A_i/l)$ in the first two axes and identity in the third. Each elementary defect is at most $C/l^4$ by the commutator expansion. Every $l$-square in the first two axes has a fixed nonidentity commutator as its holonomy. This example also appears in the earlier [deterministic gauge comparison](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/gaussian-frames.tex). Let $A$ be the event of being within $1/\sqrt\beta$ on **each** link of $X^{(l)}$ in some gauge. Let $B$ be the corresponding event for the identity field. Use $l\le\beta^{1/4}$ and large $\beta$. The $l$-square holonomy distances on $A$ exceed a fixed $\eta>0$, and on $B$ are below $\eta/4$, by the triangle inequality and $l/\sqrt\beta=o(1)$.

Let $p_A=\mu_0(A)$, $p_B=\mu_0(B)$. We will use
```math
 \begin{aligned}
  -\log p_A &\ge c\beta V/l^3-C lV,\\
  -\log p_A,\ -\log p_B &\le C(\beta V/l^3+lV),\\
  -\log P_k(A\times B)&\ge c\beta V/(k l^2)-C kV.            \tag{6o}
 \end{aligned}
```
To prove the first line, follow the coherent layer for $l$ further slices. If at every slice at least half of the $V$ translated squares have distance at least $\eta/2$, allowing the set of squares to vary from slice to slice, then at each slice each such square costs at least $c/l^2$ in the sum of elementary defects filling it by Cauchy–Schwarz and nonabelian telescoping. Each elementary face is used at most $l^2$ times in the layer. Summing the layers costs at least $cV/l^3$. Otherwise, at a common time $1\le j\le l$, at least half the loops have changed their distance by at least $\eta/2$. The temporal strip of a loop has $4lj$ elementary faces. Its holonomies at the ends, after transport to a common base, differ in distance by at most the sum of the face distances. This follows by replacing one edge and its temporal connectors at a time. Each temporal face enters at most $2l$ of the translated strips. The cost is therefore at least $cV/(l^2j)$. Apply (6n) to all faces of this slab. For $A\times B$, use just the strips over $k$ steps, giving the last line.

Here are details of the probability lower bounds, where a spurious factor of $\log\beta$ in each intermediate step would shorten the range. The ground law gives probability at least $1/2$ to $\mathcal A(X)\le CV/\beta$, with $\mathcal A(X)$ the minimized distance cost above. We denote this set by $\mathcal G$. Also
$\psi(X)^2\le T(X,X)/\lambda\le e^{CV}z_\beta^{-h}$
by positivity after subtracting the top eigenspace kernel. For $X\in\mathcal G$ and $Y\in A$ or $B$, take the input and output gauges indicated by their definitions. First step to the identity, then use $l$ steps of the linear ramp in the exponents from zero to $A_i/l$ or remain at the identity. End at the actual gauged $Y$. The sum of kinetic and spatial defects on this path is at most $C(V/l^3+V/\beta)$. Indeed consecutive ramp links differ by $O(l^{-2})$, spatial commutators have chord $O(l^{-2})$, and the endpoint discrepancies are bounded in summed squares by $CV/\beta$.

In the kernel $T^{l+1}$ commute all the gauge projections to the final end. Integrate each intermediate spatial link in a ball of radius $1/\sqrt\beta$ around the specified path, and each of the final $V$ gauge variables in a ball of the same radius around the prescribed endpoint gauge. The action increases to at most $C(V/l^3+lV/\beta)$ by the squared triangle inequality and bounded incidence. Intermediate ball volumes cancel the corresponding $z_\beta^{-D}$ normalizations up to $e^{O(lV)}$. The final integration leaves $z_\beta^{-D+V}=z_\beta^{-h+1}$. One extra factor $z_\beta$ costs only $e^{-CV}$. Consequently
```math
    T^{l+1}(X,Y)\ge z_\beta^{-h}\exp[-C(\beta V/l^3+lV)] .
```
Since $\int_{\mathcal G}\psi\,dX\ge(2\|\psi\|_\infty)^{-1}$ and $\lambda\le1$, this gives
```math
      \inf_{A\cup B}\psi
            \ge z_\beta^{-h/2}\exp[-C(\beta V/l^3+lV)] .          \tag{6p}
```
Both events have Haar volume at least $e^{-CV}z_\beta^h$ by the tree argument. For the coherent field, after fixing the tree links, choose the unique vertex gauge with prescribed root that transforms those links into the target tree values. All other link values remain independent Haar. This proves the second line of (6o).

To estimate repetitions, for all $X,Y\in A$ take gauges close to the same coherent field. Integrate a constant path near it with the same final gauge balls. Thus
```math
             T^k(X,Y)\ge z_\beta^{-h}
                 \exp[-C(kV+k\beta V/l^4)].                    \tag{6q}
```
We need the cost relative to $p_A$ itself. For any $0<\xi<1/2$, in these gauges the one-step eigenfunction equation implies
```math
             \psi(X)\le e^{C_\xi V}
                     \psi(Y)^{1-\xi}\|\psi\|_\infty^\xi .
```
Indeed $|X-Y|^2\le CV/\beta$. In the unprojected eigenfunction equation use
```math
 |X-Z|^2\ge (1-\xi)|Y-Z|^2+
                     (\xi/2)|X-Z|^2-C_\xi|X-Y|^2
```
and $S(X)\ge(1-\xi)S(Y)-C_\xi|X-Y|^2$, the latter by telescoping plaquette products. The kinetic integrand is bounded by the geometric mean with weights $1-\xi,\xi$ of the $Y$ kernel and the $X$ kernel at coupling $\beta/2$ times $e^{C_\xi V}$, including the ratio of normalizers. Keep the spatial weights to power $1-\xi$ and bound the remainder by one. Apply Hölder, the Markov normalization at $\beta/2$, and $\lambda\ge e^{-CV}$. By (6p),
$\sup_A\psi/\inf_A\psi\le\exp[C_\xi V+C\xi(\beta V/l^3+lV)]$.
Now
$(\int_A\psi)^2\ge\operatorname{Haar}(A)\,p_A\inf_A\psi/\sup_A\psi$,
since $\int_A\psi\ge p_A/\sup_A\psi$ and $\int_A\psi\ge\operatorname{Haar}(A)\inf_A\psi$. With (6q) this gives
```math
       P_k(A\times A)\ge p_A
       \exp[-C_\xi V-C(kV+k\beta V/l^4)-C\xi(\beta V/l^3+lV)]. \tag{6r}
```

#### Extracting the two thresholds

For any event $E$, Hölder gives
$D_\alpha(L\|R)\ge-\log R(E)+ \alpha(\alpha-1)^{-1}\log L(E).$
Use $l=L_* k$ with a large integer $L_*$ independent of the regulator. For reverse divergence take $E=A\times B$. The gain in (6o) is $c\beta V/(k l^2)$, and the cost is at most $C_\alpha(\beta V/l^3+lV)$. First choose $L_*$ large to absorb the inverse cubic term. Then take $k\le c'_\alpha\beta^{1/4}$ with a sufficiently small constant so the linear term is absorbed and $l\le\beta^{1/4}$.

For forward divergence use $A\times A$ and (6r). The main term is
$(\alpha-2)(\alpha-1)^{-1}(-\log p_A)$.
For $\alpha>2$ take $\xi$ sufficiently small, then $L_*$ large, then $c'_\alpha$ small. The terms in $\xi\beta V/l^3$, $k\beta V/l^4$ and $C_\xi lV$ are successively absorbed by (6o). This proves (6m). For the upper bound at fixed lag, the maximum to minimum ratio of the one-step kernel is at most $e^{C\beta V}$ by boundedness of the local action. The same bound holds for the ratio of eigenfunction values by the eigenfunction equation, and hence with modified constant for the two-sided likelihood ratio of $P_1,Q$. Data processing gives the stated upper order.

A direct implication for the ground-state transition $P_k(X,dY)$ is that no uniform lower domination $P_k(X,dY)\ge e^{-CV}\mu_0(dY)$ is possible for $k=o(\beta^{1/4})$. The ordinary entropy bound (6l) can hide the exact configurations that obstruct that inference. Neither (6m) nor this domination test is a statement that the physical spectrum is gapless. On logarithmic tuning $a\beta^{1/4}\to0$.

### 3H. Removing nearly singular orbits in operator norm

The uniformity in the exterior in (4) gives an estimate for **all states** of the physical transfer. It survives times of order $1/a$ on a logarithmic trajectory. We give the quantifiers, including what one loses if the global labels are omitted.

**Theorem 3H.** On the same spatial torus let $\beta\asymp\log n$, $b=1+\beta$, and write $B=T/\lambda$ for the normalized physical transfer of 3G. There is a closed gauge-invariant set $\mathcal G_n$ of spatial fields and a family of real invariant measurements with the following properties.

* Each ordinary record uses only a patch of radius $C\sqrt b$. The number of components per site is bounded by a fixed power of $b$, and the Euclidean norm of the entire record at a site is bounded by a constant. On $\mathcal G_n$ these records determine the field modulo vertex gauges and flat central twists. Three extra records of winding holonomies, one for each direction, recover the full orbit. These records can be omitted for the sector invariant under flat twists.
* On $\mathcal G_n$ the ordinary records satisfy (1) and (2) with fixed constants, including the improvement of (2) for close pairs. Their joint derivative has operator norm at most $C b^{3/2}$ in the sum metrics. The spatial adjoint vertex Laplacian is at least $c/b$ there.
* Let $P$ multiply by $\mathbf1_{\mathcal G_n}$, put $B_0=P B P$, and set
  $\varepsilon_n=C n^3\exp(-c b^{3/2})$.
  For large $n$,
```math
   \begin{aligned}
     \|(I-P)B\| &\le\sqrt{\varepsilon_n},\\
     \|B-B_0\| &\le 2\sqrt{\varepsilon_n},\\
     \|B^j-(B_0/\|B_0\|)^j\| &\le 4j\sqrt{\varepsilon_n}
                                        &&(j\ge1),\\
     1-j\varepsilon_n\le
          \operatorname{Tr}B_0^j/\operatorname{Tr}B^j&\le1
                                        &&(j\ge2).
   \end{aligned}                                                  \tag{6s}
```
  The nonzero transfer of $B_0$ can be represented exactly on the measured coordinates and their actual induced measure.

#### Quantitative regularity

Use the batches in Section 2 with $K=\lceil b^{3/2}\rceil$, taking a fixed $J$ as there. Pack the $mJK$ square loops in a cube of radius $r=O(K^{1/3})$. In coordinates based at $x$, put their corners at distinct sites $3(a_1,a_2,a_3)$ with nonnegative integers $a_i=O(K^{1/3})$. Use first–second axis squares, the far first-axis link as each private chord, and coordinate-order stems starting with the first direction. No such chord lies on any stem, since first-direction stem links have second coordinate zero. The box fits without identification for large $n$.

A batch has conditional probability at most $1/16$ of smallest singular value below $t_0/\sqrt b$ for a small fixed $t_0>0$, even given all links except its own chords. At each site the probability of at least $K/2$ failed batches is at most $2^K(1/16)^{K/2}$, by the same successive conditioning as in (4). Otherwise
$A_x A_x^*\ge (K t_0^2/(2b))I$.
Require this last matrix inequality at every site, and require the vertex Laplacian bound from (6c), forming $\mathcal G_n$. That lower-edge proof used separate fixed-radius tests and only the uniform one-link Hessian. Thus the two failures together have probability at most $\varepsilon_n$ even when **both neighboring time layers and the intervening temporal links are prescribed arbitrarily**. Their union bound is over spatial sites. No estimate for a typical pair of time layers is substituted for this uniform statement.

For the large list, the number of columns per frame is $O(K)$, and each path uses $O(r)$ links of bounded individual multiplicity, so
$\|\dot A_x\|_{\rm HS}\le C\sqrt{K r}\|X\|_{\mathrm{patch}(x)}$.
The polar derivative bound now gives $\|\dot F_x\|_{\rm HS}\le C\sqrt{br}\|X\|_{\mathrm{patch}(x)}$.
The translated overlap is $O(r^3)$, giving $O(\sqrt b\,r^2)=O(b^{3/2})$ for the full frame derivative.

#### Constants independent of the number of columns

For these growing frames use the following explicit alternative to the finite chart embedding. Put $V_0=\mathfrak g$ and $H=\operatorname{Ad}(G)\subset O(V_0)$. There is a finite list of tensors $T_i\in V_0^{\otimes l_i}$ whose common stabilizer in $O(V_0)$ equals $H$. Indeed, if an orthogonal $u$ fixed all invariant tensors, the tensor moments of Haar on $H$ and its left translate to $uH$ would agree, since $\int_H h^{\otimes l}\,dh$ has invariant image. Polynomial approximation separates disjoint compact cosets. Thus the full stabilizer equals $H$. Taking bases through successively larger degrees gives descending compact Lie subgroups, which eventually stabilize. Their dimensions eventually agree, then their identity components agree, then the finite component count stabilizes.

There is also a fixed smooth conjugation-equivariant embedding
$J:G\to\bigoplus_j V_0^{\otimes d_j}$
with a Lipschitz inverse on its image. For clarity, decompose the faithful representation into unitary irreducibles. In the real sum of their endomorphism spaces the conjugation action descends to $H$, since each central element acts by a scalar on each irreducible block. Map $g$ to the list of its matrices there. Its inverse on its image is Lipschitz by compactness and injectivity of the differential. To realize this representation space inside tensor powers, use the entries of the defining orthogonal action of $H$ on $V_0$. Their polynomial algebra separates points of $H$, contains constants, and is dense in continuous real functions. By orthogonality of inequivalent irreducible matrix coefficients, every needed irreducible must therefore occur in some tensor power, since monomials are coefficients of those powers. Equivalently one can complexify, then take the underlying real representation and allow repeated copies. Average inner products to take isometric inclusions.

In addition to $R_e$, record the entries of
```math
   F_x^*F_x,\qquad (F_x^*)^{\otimes l_i}T_i,\qquad
   (F_x^*)^{\otimes d_j}J_j(U_p)
```
for each vertex $x$ and its based plaquettes, with $J_j$ the components of $J$. All tensor degrees are fixed. Since $F_x^*$ is an isometry, record norms and the Lipschitz constants in the frame and holonomy arguments are bounded independently of the number of columns by telescoping the tensor slots.

For two coisometries $F,F'$, the minimum of $\|F'-uF\|_{\rm HS}^2$ over orthogonal $u$ is $2\sum_i(1-\sigma_i)$, with $\sigma_i\le1$ the singular values of $F'F^*$. This follows by singular value decomposition. It is bounded above by $2\sum_i(1-\sigma_i^2)=\|F'^*F'-F^*F\|_{\rm HS}^2$. The invariant tensors then control the distance of that minimizer to $H$. Indeed the orbit of the fixed list is a smooth embedded copy of $O(V_0)/H$, with Lipschitz inverse by compactness and the stabilizer condition. Comparing the tensor records after replacing $F'$ by $uF$ therefore costs at most a constant times the already measured difference. The $J_j$ records now align the actual plaquettes, exactly as in Section 2. This proves the uniform inverse estimates, and the derivative calculation above proves the asserted upper bound.

To determine the remaining flat twist use the $J_j$ records with the frame at a single base site and three generating loops of the torus. Once the frames and plaquettes have been aligned, equality of these records forces trivial center holonomy on every generator by injectivity of $J$. The three extra records are global and are excluded from the local derivative estimate.

#### Passing to the transfer

Set $D_0=I-P$. The integral kernel of $B D_0 B$ conditions precisely on the exterior of the intervening layer. Given its two endpoints and the two arrays of temporal links, the intermediate density is the Wilson spatial weight times the two adjacent temporal weights. Thus the uniform failure bound gives the pointwise kernel inequality
```math
                    0\le (B D_0 B)(X,Y)\le
                                      \varepsilon_n B^2(X,Y).
```
For a signed or complex vector take absolute values inside this integral. Since $\|B\|=1$, one obtains $\|D_0 B\|^2=\|B D_0 B\|\le\varepsilon_n$. The second bound in (6s) follows by subtraction and the third by normalization and telescoping contractions. The ratio of traces is exactly the periodic probability that all $j$ layers are good. A union bound using the same conditionals works also for $j=2$. This proves (6s).

The good set is compact and gauge invariant. Its continuous records with the three winding records separate its gauge orbits. Compactness gives a homeomorphism from the orbit quotient to the image. The compressed kernel is separately invariant under vertex gauges at each endpoint and so descends to that space. Pullback is unitary from $L^2$ of the pushed-forward restricted Haar measure onto functions of the good gauge orbits. All nonzero eigenvectors of the compression lie there. For the center-invariant sector alone one can average over the finite flat twists at both ends instead, since $B$ commutes with simultaneous twisting and the good set is invariant.

For example, if $Q_E=\mathbf1_{[\exp(-aE),1]}(B)$, then
$\|D_0 Q_E\|\le e^{aE}\sqrt{\varepsilon_n}$
by inverting $B$ on that band. At $n=P_{\rm phys}/a$ with a fixed physical period $P_{\rm phys}>0$, (6s) costs less than any prescribed power of $a$ over a polynomial number of steps. This includes rounded physical time triples on families with polynomially growing norms and controlled coefficients. Each ordered eigenvalue changes by at most $4\sqrt{\varepsilon_n}$ after normalization, by min–max. The logarithmic energies of eigenvalues bounded away from zero thus change by $O(\sqrt{\varepsilon_n}/a)$. This gives no eigenvector convergence near a possibly degenerate ground state, nor uniformity as $n\to\infty$ at fixed $a$. The induced law still retains every interaction between the recorded variables. A positive estimate for its physical transfer remains necessary.

### 3I. A spatial gauge that keeps the entire physical spectrum

One can also avoid any spectral truncation and obtain a representation where each spatial link is small in mean square. We use the same vacuum and geometric assumptions as 3G. The new variables can be taken independent before tilting each layer. No choice of a globally continuous slice of the gauge action is needed.

**Theorem 3I.** There is a spatially translation-invariant representation of the Wilson transfer with one independent auxiliary scalar seed per spatial vertex per layer before weighting. The Euclidean action adds only within-layer terms of spatial radius $O(\beta)$, smooth in the links at fixed seeds. The represented transfer is nonnegative, preserving the full positive-transfer spectrum, the vacuum and all gauge-invariant link correlations. Every individual spatial link in the represented vacuum has
```math
                         \mathbb E\,d_G(U_e,1)^2\le C/\beta .    \tag{6t}
```
The added terms depend on the seeds by finite comparisons. This assertion requires no smoothness in those auxiliary variables. For a fixed deterministic partition the representation needs no seeds and the estimate holds averaged over edges if the crossing fraction is $O(1/\beta)$.

#### Local partitions and normalized weights

Let $R=\lceil\beta\rceil$. Choose independent uniform real labels in $[0,1]$ at the vertices of a layer, collectively $\eta$. Assign each vertex to the site with largest label in its cube of radius $R$ in the maximum norm. Ties have zero probability. Split each class into connected components $C$, keeping all internal links in each component. Every component lies within radius $R$ of its winning site, and all components of that site can be read within radius $2R$ there. An adjacent pair has different winners only if the maximum over the union of its two cubes lies in the symmetric difference. Its probability is $O(1/R)$ by counting. Adjacent vertices with the same winner are connected in the same component.

For a configuration $X$ let
```math
 A_C(X)=\sum_{e\subset C} W(X_e),\qquad
 Z_C(t,X)=\int_{G^C}\exp[-t A_C(gX)]\,dg,\qquad
 w_\eta(X)=\prod_C \frac{\exp[-\beta A_C(X)]}{Z_C(\beta,X)} .
```
These factors are positive smooth functions of the links. Their log gives a finite-range action depending only on the links and seeds in the specified neighborhoods. Components have disjoint vertex sets, so $\Pi w_\eta=1$ pointwise for each partition. This last identity also proves the invariance of **every** gauge-invariant spacetime expectation under multiplication by the product of these weights on all time slices. Average over independent vertex gauges of the full Wilson law.

Define $Jf(X,\eta)=\sqrt{w_\eta(X)}\,f(X)$ on invariant functions with product Haar as the original spatial reference. The enlarged reference adds independent uniform seed measures. Then $J$ is an isometry and the integral kernel
```math
               \sqrt{w_\eta(X)}\, B(X,Y)\,\sqrt{w_\zeta(Y)}
```
is exactly $J B J^*$, since the original transfer is projected on the invariant subspace at both ends. It vanishes on the orthogonal complement of the image. This proves the spectral assertion, including equality of multiplicities and the absence of extra positive eigenvalues. The original invariant multiplication operators intertwine under $J$. The original one-step reflection construction also persists, since the slice factors at positive and negative times pair and those on a fixed plane can be split into square roots.

#### Link sizes and the indispensable normalization

Put $v_C=|C|$ and $A_C^*=\min_g A_C(gX)$. Integrating along a spanning tree gives $Z_C(\beta/2,X)\le z_{\beta/2}^{v_C-1}$. Conversely, about a minimizing gauge let its common left multiplier be free and constrain its other $v_C-1$ relative rotations to balls of radius $1/\sqrt\beta$. The triangle inequality and bounded degree give
```math
             Z_C(\beta,X)\ge z_\beta^{v_C-1}
                               \exp[-C(v_C+\beta A_C^*)].
```
Consequently, under the normalized conditional gauge weight on the component, Jensen gives
```math
  \mathbb E[A_C(gX)\mid X,\eta]\le
            (2/\beta)\log\frac{Z_C(\beta/2,X)}{Z_C(\beta,X)}
                  \le C(v_C/\beta+A_C^*).
```
This conditional gauge integration computes the represented expectation, because the original vacuum law is gauge invariant. After summing the right side, (6i) on spatial layers bounds the mean of $\sum_C A_C^*$ by $CV/\beta$. The omitted links contribute at most twice their number in defect, whose mean is $O(V/\beta)$ by the random partition. Translation and coordinate-permutation symmetry give (6t) from the summed estimate and the chord comparison.

The mechanism also gives an exact check on a proposed mass argument. For any smooth fixed curve of fields $X(t)$ and each fixed seed array, put $F_g(t)=-\log w_\eta(gX(t))$. Differentiating $\int e^{-F_g(t)}dg=1$ twice gives
```math
                   \mathbb E_{w_\eta}F_g''(t)
                          =\mathbb E_{w_\eta}(F_g'(t))^2 .
```
Thus a favorable added Hessian in the tilted coordinates is accompanied by a force fluctuation of exactly the same size after orbit integration. Dropping the orbit normalizers would change the dynamics. The link scale in (6t) concerns gauge representatives. Only a bound on propagation of the resulting invariant fluctuations could establish a physical gap.

### Why this does not give a mass

Take the frame construction using only spatial chords. The scalar coordinates on a layer generate all bounded gauge-invariant observables of a contractible inner box up to null sets. For example, on each compact subset where every relevant singular value exceeds $1/j$, a continuous observable on the inner gauge orbit factors continuously through the records by compactness. Taking the union gives measurable factorization, and polynomials in the bounded coordinates are dense in the corresponding $L^2$ space. This treats arbitrary products, with no uniform bound on their number or degree. On a finite spatial torus include winding information if the intended space includes those sectors.

In (1) the controlled object is a metric in configuration space. The physical transfer also depends on the weight and the correlations between layers. Even a large pointwise metric lower bound cannot supply the sign of the weighted second variation or a lower bound on the physical energy of a scalar invariant. Neither subdivision of space into boxes nor the above frame normalization establishes such an inequality.

## 4. A gapless action that reproduces Wilson data

We next test whether local geometry, positivity, finite observations and accurate one-link conditionals force a gap. The test allows the range and period of the alternative action to increase. That freedom matters.

**Theorem 3.** Start with the actual isotropic four-dimensional Wilson law at any fixed finite $\beta\ge0$, for any of the groups above. Prescribe finite integers $q,D,r\ge1$ and $\varepsilon>0$. There are an even integer $L$ and a smooth strictly positive finite-range gauge-invariant weight on the **same links**, with the following properties.

1. The weight is invariant under translations by $L$ and all signed coordinate permutations about a cell center. It is reflection positive in every coordinate through the planes $x_i=kL/2$. Take tori of side $Ln$ for even $n\ge4$, or weak limits along such tori.
2. Choose **any** union of at most $q$ coordinate hyperplanes of link midpoints. Every bounded observation of the links on the union has exactly its Wilson expectation, even after multiplication by any polynomial in the other links of degree at most $D$ *per link*. Here polynomials use the entries of $\pi$ and their conjugates. There is no bound on the number of links in the polynomial. In infinite volume take cylinder tests, or the bounded measurable extension on the chosen planes by equality of measures. Thus all joint marginals of $q$ links at arbitrary positions agree. One can prescribe complete laws on arbitrarily many full time slices by first choosing $q$ large enough.
3. For each link and **every** fixed exterior, the log ratio of its normalized conditional density to the corresponding Wilson conditional has $C^r$ norm in that link at most $\varepsilon$. The bound is entry by entry. It does not sum influences over the enlarged neighborhood.
4. In a periodic thermodynamic limit the gauge-invariant time transfer, restricted to its strictly positive spectral subspace, is unitarily equivalent to
```math
                         T_W^L\otimes T_I .                     \tag{7}
```
   Here $T_W$ is the one-step transfer of the corresponding Wilson subsequential limit and $T_I$ the one-step transfer of the nearest-neighbor critical ferromagnetic Ising model on $\mathbb Z^4$. Both factors on the right are restricted to strictly positive transfer spectrum, meaning the orthogonal complement of the kernel. The unitary carries vacuum to product vacuum. If the Wilson vacuum is simple, so is the new one. In every case there is a local scalar test with no zero-energy atom and positive spectral weight arbitrarily close to zero.

All statements about agreement in finite volumes refer to the same torus and $\beta$. For the $C^r$ assertion the period can depend strongly on $\beta,D,q,r,\varepsilon$. We do not take a continuum limit of these modified actions. The time step for (7) is $L a$ at fine spacing $a$. A step with transfer eigenvalue $\lambda>0$ corresponds to physical energy $-\log(\lambda)/(La)$. No finite strictly positive choice of $a$ removes accumulation at zero.

### A smooth local angle

Select a sparse set of oriented links called chords. No two share a plaquette, and even their one-plaquette neighborhoods are disjoint. Let $\mathcal E$ denote the unselected links. Given $\mathcal E$, the Wilson chord laws are independent. For a chord $e$, complete it to a specified square by the other three links $P_e$, and write $X=U_eP_e$. Its conditional density $w_E(X)$ relative to Haar depends smoothly on the finitely many surrounding links $E$, has a positive uniform minimum for fixed $\beta$, and transforms by conjugation at the base vertex. Take the real space $\mathcal P_D$ of real and imaginary components of the indicated single-link polynomials. It contains constants, is stable under translations, inversion and conjugation, and has a Haar-orthonormal basis $p_j$.

For each fixed integer $M$ there is a smooth real gauge-invariant angle $\theta(X,E)$ such that
```math
    \int p(X)\exp(i k\theta(X,E))\, w_E(X)\,dX=0,
       \qquad p\in\mathcal P_D,\quad 1\le |k|\le M.            \tag{8}
```
To prove this, put $h(X)=\operatorname{Re}\operatorname{tr}\pi(X)/\dim\pi$, a nonconstant real analytic class function. Its critical set has Haar measure zero, since the squared gradient is analytic and not identically zero on this connected group. Off that set $h$ is locally a coordinate, so its pushforward of each integrable density is absolutely continuous. The Riemann–Lebesgue lemma gives vanishing oscillatory integrals with phase $k B h$ as $B\to\infty$ for fixed nonzero $k$. This is uniform over $E$ for the densities $p_j w_E,p_i p_j w_E$ by compactness in $L^1$.

Start at $\theta=B h$ and add
```math
    \sum_{\ell=1}^M\sum_j p_j(X)
       \bigl[a_{\ell j}\sin(\ell B h(X))
               + b_{\ell j}\cos(\ell B h(X))\bigr].
```
Consider real and imaginary parts of the moments in (8) with $k>0$. At the origin the moment vector tends uniformly to zero. Its derivative tends uniformly to the block matrix with diagonal blocks $-k G_E/2$ for real parts against $a_k$ and $k G_E/2$ for imaginary parts against $b_k$, where
$G_E=(\int p_i p_j w_E)$. All other blocks tend to zero. The Gram matrices are uniformly invertible by the positive minimum. Second derivatives in the coefficients are uniformly bounded since the trigonometric factors have absolute value at most one. Thus for one large fixed $B$ a unique small root exists for every $E$. Explicitly, subtract the moment vector multiplied by the inverse derivative at zero from the coefficient vector. This is a contraction of a fixed sufficiently small closed ball into itself. The implicit function theorem gives smooth dependence on $E$. Conjugation acts orthogonally on the basis and preserves that ball. Uniqueness makes the resulting angle gauge invariant. Fixed exterior multiplication by $P_e$ preserves the degree space, so (8) applies also to polynomials of the original chord. This argument permits all centers and needs no gauge choice.

### A bounded statistic with small individual derivatives

Make a bundle of $q+1$ chords with distinct midpoint coordinates along **each** of the four axes. At least one chord in every bundle is off the observed planes. Choose a real trigonometric polynomial $f$ of degree $k_0$, bounded in absolute value by one, with circle mean zero and second moment $v_0$ arbitrarily close to one. For example the Fejér means of the sign of the cosine have these properties in the limit. Use (8) with $M=2k_0$ and put
```math
                         Y=f\left(\sum_{e\text{ in bundle}}\theta_e\right).
```
For fixed $\mathcal E$ and fixed values of all observed chords, even with an individual degree-$D$ polynomial weight on each unobserved chord, the first two moments of $Y$ equal $0,v_0$ times the integral of the weights. Expand in Fourier modes. Every nonconstant mode integrates to zero on just one unobserved chord by (8). This is a linear integration identity, also for signed weights.

Use $N$ disjoint bundles per statistic. Define the multilinear polynomial
```math
 S(Y_1,\ldots,Y_N)=
  \sum_{\sigma\in\{-1,1\}^N}\tanh\left(\frac{A}{\sqrt N}\sum_j\sigma_j\right)
                          \prod_j\frac{1+\sigma_jY_j}{2}.        \tag{9}
```
Its absolute value is at most one and each first partial derivative is bounded by $A/\sqrt N$, by changing one sign. For each bundle it is affine, so the same exact moment comparison gives mean zero and second moment $v_N$, including under the stated observations and polynomial weights. These constants refer to integration before any action modification.

The value $v_N$ can be made larger than any prescribed number below one for all sufficiently large $N$. To see this, draw two conditionally independent sign lists with conditional means $Y_j$. Their unconditional pairs are independent over $j$, each with centered signs and correlation $v_0$. The second moment of (9) is the mean product of the two hyperbolic tangents. The bivariate central limit theorem gives its limit with a pair of standard Gaussians of correlation $v_0$. For fixed $A$, take $v_0$ close to one to approach $\mathbb E\tanh^2(AZ_0)$ with $Z_0$ standard normal. This last number tends to one as $A$ increases. Thus one first fixes $A$, then $f,B$, and finally takes $N$ as large as needed. Write $v=v_N$ below.

A single fine link affects at most one underlying chord neighborhood. Consequently its derivatives of orders $1,\ldots,r$ in any statistic are bounded by $C(\beta,D,q,r,A,f,B)/\sqrt N$, uniformly in the other links. This uses affinity in the affected bundle and fixes the oscillation frequency before increasing $N$.

## 5. Coupling the statistics without adding physical variables

Put coarse sites at $L\mathbb Z^4$. Around each site divide the open cell into the $2^4 4!$ chambers of the signed permutation group, starting from $0<x_1<x_2<x_3<x_4<L/2$. Put five separate statistics (9) in the starting chamber, a marker and four half-bond statistics. Leave at least three lattice spacings to each chamber wall. Every finite list fits for large enough even $L$. For instance place parallel chords at successive well-separated points along a line of strictly increasing positive coordinates and positive distinct slopes, inside a larger and larger chamber. Replicate this pattern by signed permutations, carrying all paths, chord orientations and labels with it. Each chamber therefore has one marker and a half-bond for each direction pointing into its orthant. Repeat by translations. There is no need to orient a reversed chord canonically.

Pair each half-bond at a site $x$ with its mirror in the adjoining site $y$ across the intervening face in its designated direction. Each coarse edge has
$m_0=2^3 4!$ such pairs. Denote markers by $M_{xj}$ and half-bonds by $B_{xh}$. Put $K_c$ equal to the nearest-neighbor Ising critical coupling in the convention $\exp(K\sum_{\{x,y\}} s_xs_y)$ with each edge counted once. Choose
```math
 t=\tanh(K_c/m_0),\qquad v^2>t,\qquad
 u=(t/v^2)^{1/3}<1,\qquad 0<d_0<1 .
```
Multiply the Wilson density by the following function of its links alone and normalize.
```math
 \prod_x\left[
 \frac12\sum_{s=\pm1}
       \prod_j (1+d_0 s M_{xj})\prod_h (1+u s B_{xh})\right]
 \prod_{\mathrm{paired}\ (xh,yh')} (1+u B_{xh}B_{yh'}).       \tag{10}
```
The sums in the first product are separate two-term sums. Their notation introduces no new link variables. All factors are smooth, positive, local and invariant. Take $N$ large enough that $u$ stays bounded away from one. Each link then participates in a bounded number of factors with a fixed number of bounded arguments. All its derivatives of orders $1,\ldots,r$ of the log modification are $O(N^{-1/2})$. The oscillation bound from the first derivative and the diameter of $G$ controls the log conditional normalizer relative to any one value of that link. Normalization does not affect higher derivatives in the link. Increasing $N$ proves the asserted $C^r$ estimate. In particular the one-link Hessian bound used in (4) survives with a bounded additive change.

Temporarily retain the summation signs as spins $s_x$. Conditional on $\mathcal E$ under the original Wilson law, all statistics are independent. Marker factors integrate to one. For one paired bond with statistics $B,B'$ the integral is
```math
 \mathbb E[(1+u s B)(1+u s' B')(1+u BB')]
                =1+u^3v^2 ss'=1+t ss'.                        \tag{11}
```
The product of $m_0$ such factors is proportional to $\exp(K_c ss')$. Therefore the joint marginal of $\mathcal E$ and the summation spins is exactly the original Wilson marginal on $\mathcal E$ times critical Ising. Given these variables, the chord groups in distinct markers and distinct paired bonds are independent with explicitly reweighted conditional laws. Their normalizing constants in (11) are positive and independent of the surrounding Wilson links.

The very same integration works with the observed-plane tests and per-link polynomial weights. Fix the unselected links and observed chords first. Each statistic occurs with exponent at most two in every monomial of the expanded weight (10). Equations (8)–(9) and the independence of the original chord laws yield (11) times the integrals of the original unobserved polynomial factors. Now integrate the fixed variables. This proves exact agreement even for mixed tests, without dividing by any polynomial integral. It also proves the agreement of any fixed finite list of Wilson integration-by-parts equations on polynomial tests, by choosing the degree to include their action derivatives. It does not impose the complete equations for the new action.

For reflection through a coarse site plane, each star centered on that plane splits, for each fixed sign $s$, into a function of one half and its reflection. Other stars occur in reflected pairs. Paired bonds in the plane have both statistics off the plane on the same side, with a mirrored copy, by the chamber construction. Bonds normal to this plane run out to neighbors on one side and have a reflected partner. At a coarse midplane, the crossing bonds are exactly $1+uB\,\theta B$ with $\theta$ the reflection. These are positive sums of reflected products. Every other factor pairs with its reflection. This argument applies at both fixed planes on an even torus. At these integer fine-coordinate planes the Wilson measure itself has reflection positivity by conditioning on the spatial links of the reflecting planes. The two complementary interiors then have reflected independent densities. Finite sums and products of reflected squares preserve the inequality. The construction hence has all the claimed reflection symmetries and positivity. We have not asserted one-fine-step translation symmetry or positivity through every fine plane.

## 6. Why the additional spectrum is exact

Take any subsequence of compatible tori along which the Wilson law converges locally. The critical Ising marginal converges to its unique infinite-volume state by continuity of magnetization and the ferromagnetic plus and minus bounds. The explicit local conditional laws above show convergence of the modified cylinders too. Write $T_D$ for the new transfer by $L$, $T_P=T_W^L\otimes T_I$ for the product transfer, and $\tau$ for the coarse time shift. Form the reflection space of bounded gauge-invariant positive-time cylinders with inner product $\mathbb E[(\theta\overline F)H]$, taking the Hilbert completion after quotienting null vectors. For the product include ordinary Ising cylinders. Reflection through time zero and $L/2$ gives a symmetric nonnegative contraction in each case. In detail, symmetry follows from $\theta\tau=\tau^{-1}\theta$, positivity from the midplane, and contraction from
$\|[\tau F]\|^2\le\|[F]\|\|[\tau^2 F]\|$
iterated at doubling steps with $\|[\tau^j F]\|\le\|F\|_\infty$.

For a new link cylinder $A$, let $RA$ be its conditional mean given $\mathcal E,s$ in the augmented law of (10), regarded as a cylinder of the product process. It remains gauge invariant and depends only on a fixed enlargement of the support, since the conditional laws consist of independent marker and paired-bond groups with local normalizers. It commutes with coarse translations and reflections. There is a fixed integer $k$ such that for positive-time cylinders $A,B$, after $k$ shifts the reflected and unreflected supports share no conditional groups, and their conditional means are supported in the respective half-spaces. It follows for every $j\ge0$ that
```math
  \langle T_D^k[A],T_D^{k+j}[B]\rangle
       =\langle[\tau^k RA],T_P^j[\tau^k RB]\rangle.            \tag{12}
```
For $j=0$ this defines an isometry on the closure of the range of $T_D^k$, the orthogonal complement of its kernel. It intertwines transfers since $R$ commutes with the shift. Its image lies in the strictly positive spectral subspace of $T_P$, because the domain is the closure of the range of one further power.

To see surjectivity, a product cylinder generated by Wilson $P$ and a monomial $\prod_{x\in J}s_x$ with distinct sites suffices after a fixed large time shift. Under the original Wilson law put $P_0=\mathbb E_W[P\mid\mathcal E]$. The cylinder $P_0$ has local support enlarged by a bounded distance. Replacing $P$ by $P_0$ after the shift leaves its product reflection vector unchanged. Indeed the squared norm of the difference vanishes by conditional independence of the distant original chords and zero conditional means. Each spin can now be restored under $R$ by a distinct marker $M_{xj}/(d_0 v)$, whose conditional mean equals $s_x$. Thus
```math
               R\left(P_0\prod_{x\in J}\frac{M_{xj}}{d_0 v}\right)
                           =P_0\prod_{x\in J}s_x .
```
Apply an extra fixed shift before using (12) to move this cylinder wholly into positive time. Hence the image contains a fixed transfer power of a dense family of product cylinders. It is closed and equals the strictly positive product subspace, proving (7). The constant vector is preserved. Uniqueness of the critical Ising Gibbs state implies tail triviality, hence clustering by the reverse martingale theorem applied to a fixed local observable against a receding bounded one. Its transfer vacuum is therefore simple.

One can detect the failure of a gap without the isometry. Use a marker $M$ at the origin supported strictly above the reflecting plane. The reflected marker occupies a separate chamber. Conditional independence gives
```math
   \langle[M],T_D^j[M]\rangle
      =d_0^2 v^2\langle s_0 s_{j e_4}\rangle_{K_c},
               \qquad j\ge0 .                                 \tag{13}
```
The mean of $M$ is zero. The right side tends to zero and is between $c/(j^2\log j)$ and $C/j^2$ for $j\ge2$. Thus the spectral measure of this vector has no atom at transfer one and has positive mass in $(r,1)$ for every $0<r<1$. For any such $r$ and any fixed positive integer delay $s$, the quadratic form of $T_D^s(I-T_D)(rI-T_D)$ on $T_D^k[M]$ is strictly negative for all sufficiently large $k$. The positive part is bounded by $C r^{2k}$. A closed subinterval of $(r,1)$ carrying positive mass contributes at most $-c(r')^{2k}$ for some $r'>r$. This supplies a local witness missed by the prescribed observations. Equivalently (7) yields positive spectral mass arbitrarily close to zero for the logarithmic Hamiltonian, which defeats every positive physical time triple on its full dense span.

The construction can reveal where a putative proof has used the wrong direction of a deduction. Arbitrarily accurate one-link conditionals with growing dependence range, complete data on a finite number of slices, polynomial loop equations to a finite degree on each link, reflection positivity and quantitative control of local frames can coexist with a critical sector. The new weight changes the exact action and its Markov range. The result leaves open a proof exploiting that fixed range, the exact Wilson conditional laws at all links, or a summable influence estimate with correct scale dependence. It gives no counterexample to the Clay problem.

### Which additional hypothesis detects the hidden sector?

**Proposition 4.** Suppose a stationary reference process on full time slices $X_j$ and intervening temporal links $Y_j$ is reflection symmetric about integer slices. Suppose the conditional distribution of $C_j=(X_j,Y_j,X_{j+1})$ given the entire past up to $X_j$ depends only on $X_j$. A second stationary process, reflection positive at the same spacing through every slice for the full link algebra, agrees with the reference process on all times if it agrees on the joint law of $C_{-1},C_0$. Reflection acts on temporal links by reversal. Both processes are assumed reflection invariant.

Indeed let $F$ be any bounded test of $C_0$ of absolute value at most one, put $f(X_0)=\mathbb E_{\rm ref}[F\mid X_0]$ with $|f|\le 1$, and let $R=F-f$. For the reference,
```math
                  \mathbb E_{\rm ref}[(\theta\overline R)R]=0
```
by the conditional independence assumption. The expectation uses just the two cells in the statement. Under the second law the same zero norm and reflection Cauchy–Schwarz give $\mathbb E[HR]=0$ for every bounded past test $H$. Thus the second process has the same one-cell transition given the whole past. Iteration and equality of the single-slice law prove the assertion. The proof extends from finite cylinders to the indicated sigma fields by bounded approximation. If instead the two-cell total variation in the convention $\sup_{|A|\le1}|\mathbb E A-\mathbb E_{\rm ref}A|$ is $\delta$, the same argument gives
```math
                     |\mathbb E[HR]|\le 2\sqrt\delta\,\|H\|_2 .
```
The approximation alone gives no spectral exclusion as time tends to infinity.

For the original Wilson law with fixed finite spatial volume in the infinite-time vacuum, the required Markov property follows by splitting the spatial plaquette weights equally between adjacent cells. Integrating the temporal links gives a continuous strictly positive symmetric kernel on the compact spatial configuration space. Its strictly positive leading eigenfunction gives a stationary transition by the ground-state transform. More explicitly, if $K(X,dY,dX')$ is the unnormalized cell weight and $\psi,\lambda$ its integrated top eigenfunction and eigenvalue, the transition is
$K(X,dY,dX')\psi(X')/(\lambda\psi(X))$
with invariant marginal proportional to $\psi^2$ times Haar. The positive compact kernel has a simple top eigenvalue with no other eigenvalue of equal modulus, so periodic temporal limits give exactly this law. No infinite-spatial-volume Markov property is assumed here. A complete pair of cells uses just five fine time coordinates of link midpoints. The construction of Theorem 3 agrees on these if $q\ge5$, but only furnishes the stated reflections at a larger period. At that period the necessary conditional data cover much thicker cells. In particular, the counterexample does not defeat an argument that genuinely uses the fine Markov structure and complete two-cell laws.

## 7. Sources and scope of verification

* The earlier project studied group-valued holonomy derivatives and their second-variation obstruction in [The adjoint Laplacian and the differential of plaquette holonomy](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/adjoint-laplacian.tex). The local frame and cochain arguments above use their own proofs. The earlier [rectangular-loop comparison](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/forest-gauge.tex) motivates testing a larger observation class against the unmodified Wilson marginals.
* The lattice model and transfer framework originate in [Wilson, *Confinement of quarks*](https://doi.org/10.1103/PhysRevD.10.2445) and [Osterwalder and Seiler, *Gauge field theories on a lattice*](https://doi.org/10.1016/0003-4916%2878%2990039-8). The reflection and transfer argument above is included to specify the period, plane, kernel and observable algebra.
* For the compact-group facts in the interpolation, see [Meinrenken on Weyl alcoves, §2](https://www.intlpress.com/site/pub/files/_fulltext/journals/mrl/2017/0024/0006/MRL-2017-0024-0006-a012.pdf#page=6), with trivial twisting, and [Knapp, Theorems 3.11 and 3.14](https://www.math.stonybrook.edu/~aknapp/pdf-files/1-27.pdf#page=20) on the Weyl integral formula.
* For the critical Ising input see [Aizenman, Duminil-Copin and Sidoravicius, Corollary 1.5](https://arxiv.org/pdf/1311.1937#page=9) on continuity, and [Duminil-Copin and Panis, version 2](https://arxiv.org/pdf/2404.05700v2) equation (1.6), Definition 1.1 and Theorem 1.4 for the bounds in (13).
* The target is [Jaffe and Witten, §§3–4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf). These arguments concern regulators and spectral tests. They supply no Wilson estimate at fixed physical separation in the joint continuum and infinite-volume problem. No formal verification of these full analytic arguments is claimed.


### Replay and falsification targets

Run `python3 -B checks/geometry.py` from the transfer directory. The test draws a three-dimensional side-four $\mathrm{SU}(2)$ lattice by Haar rejection at $\beta=0.004$. It checks the covariance of a small regular coisometric frame, the special horizontal differential inequality for the Wilson action gradient, and the loss of information about a central seam. In the quaternion convention the infinitesimal adjoint has squared Hilbert–Schmidt norm $8|X|^2$. For $\mathrm{SU}(2)$, $\dot F F^*$ is skew and every three-dimensional skew matrix is an infinitesimal adjoint. Contracting the derivative of each $R_e$ by its endpoint frames therefore gives an adjoint of the link variation minus a gauge motion. The lower ratio in the test is one.

A separate weighted quadrature solves a degree-one instance of (8) at a noncentral Wilson exterior and checks it on a finer independent grid. The four-dimensional one-link test takes five staples equal to the identity and the last along an imaginary quaternion, so the weight on the first two quaternion coordinates is proportional to $\exp(2x+0.4y)$. The remaining coordinate moments vanish by symmetry. Exact arithmetic checks exposed-bundle first and second moments on a cyclic toy input, (9) for three bundles, the paired-bond integral and a four-spin marker correlation. The combinatorial check covers all 108 product tori with three or four axes of lengths two through four. It checks 20,844 corner pivots of (6k). Omitting the wrap bit produces 2,118 invalid dependencies. A sampled Haar average tests (6j) on $\mathrm{SU}(2)$ and a near-antipodal pair rejects a uniform pointwise bound. The noncommuting field and its linear ramp from Theorem 3G are evaluated on $\mathrm{SU}(2)$ for square sides 2 to 64. The test checks the large loop, the elementary commutator, the inverse cubic ramp cost, and the inverse quartic cost of one repeat. A commuting field is a negative control. For (6s) the test rejects the incorrect substitution of quadratic-form order for pointwise kernel domination and verifies the absolute-value repair on 343 signed inputs. A packed family of 64 loops is checked for private chords. Finally 32,768 quaternion gauge choices test orbit normalization. In this last check the positive weight on one link is $2+\operatorname{Re}(U)$ in quaternion coordinates. The four-cycle product has degree at most two in each vertex quaternion separately, so the eight-element quaternion group integrates the Haar moments needed for that test exactly. The unnormalized orbit integrals take three distinct values. These are diagnostics of the indicated formulas only.

Useful independent challenges are to remove the growth of the period in Theorem 3 while keeping all its data and fine reflection positivity, to extend (6g) to a quantitative comparison between separated conditional laws, and to control a physical Wilson transfer at logarithmic tuning. Proposition 4 specifies an obstruction to the first challenge at fixed finite spatial volume. The latter two questions remain open here.
