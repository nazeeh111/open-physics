# How many time derivatives can detect the physical spectral edge?

## Scope

Fix a vacuum representation in four spacetime dimensions. The main three-time results are in §§9–11. They distinguish a finite field test from a test capable of detecting physical energies.

* For each fixed finite degree $D\ge4$ the sharp short-time factor for **all** the registered fields through that degree is given by a polynomial problem in one variable. The answer is the same for the November Wilson hierarchy and gapless free Maxwell fields. Just the first $D-4$ time derivatives and the field $T_{01}$ attain the limiting obstruction.
* When the derivative order $n$ grows and the physical time $t$ shrinks, $nt$ is the controlling length. If $nt\to0$, the test still has the free leading answer. If $nt$ tends to a finite positive length, the limiting problem is a weighted Dirichlet variational problem on a ball. If $nt\to\infty$, the test yields the momentum-density spectral edge. The auxiliary dimension 18 comes from the radial measure and has no spacetime interpretation.
* A logarithmically small improvement over the Maxwell coefficient at all sufficiently large integer lengths would prove a gap under the Ward hypotheses. Theorem 14 in §11 treats ordinary arithmetic triples at times $nT,2nT,3nT$. The missing estimate is this improvement for the actual interacting dynamics.

* One smooth, compactly supported measurement of **the momentum density itself** can force a gap on the whole physical Hilbert space. Its support reaches the time-reflection plane at one point, with every derivative zero there. A finite truncation is a legal separated Wilson test and has a rigorous omitted-tail bound once a short-distance estimate is available at a specified radius.
* Two simple-vacuum stress theories can agree to every algebraic order at simultaneous short distances and agree **exactly** on any prescribed finite list of separated Euclidean stress correlations, including the three times in the question. One theory can have a prescribed positive lower bound on its gap. The other has continuous positive spectrum down to zero. Both use canonical translation charges. Their ultraviolet stress normalization diverges, which prevents using them as counterexamples to Yang–Mills theory.
* In the November Wilson hierarchy, the degree of a registered label is detectable in its ultraviolet vacuum norm. A two-point rotation argument forces exactly one spatial vector in degree at most four. This excludes a nontrivial spectral splitting of the momentum density into registered local fields, even if the putative splitting fields are offered at arbitrarily high finite degree. See §6 for the exact quantifier.
* Every fixed registered label has a precise high-energy scaling law up to a slowly varying factor. Even if labels are allowed to change with the resolution, a fixed finite degree cannot miss a whole open timelike band at high energy. The argument uses ratios of matrices, followed by a recurrence in the scale.

The first result is a sufficient test with a converse at large scales. I do not establish its strict upper bound for the interacting Wilson trajectory. The estimates below are mathematical arguments. The accompanying computation checks specific algebraic and numerical consequences.

The starting references are the local manuscripts on [local energy](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/local-energy.tex), [angular charges](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/curl-weight.tex), [field comparison](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/stress-heat.tex), [phase attachment](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/ordered-fields.tex) and [finite scalar multiplets](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/stress-jets.tex). They are unrefereed. I give the bounds used here from the hypotheses below, without using a gap theorem from these papers. The first construction borrows from multiresolution analysis. The second uses interpolation with sparse positive spectra. No priority claim is made.

## 1. A source that measures every energy scale

Use units with $\hbar=c=1$. Write $H$ for the energy, $\Omega$ for the vacuum, $P_s=\mathbf 1_{[0,s)}(H)$ and $m=\inf\operatorname{spec}(H|_{\Omega^\perp})$. A length $\ell$ is in physical units. Assume the following facts in this one theory.

1. There is a positive-metric bosonic Wightman system with the forward spectrum condition, a simple vacuum, a nonzero orthogonal complement, and a total family of compactly smeared words. Joint Schwartz word tests and the formal adjoints are available on the common domain. The spatially invariant vectors are multiples of the vacuum. The last property follows from strong continuity of boosts. A nonzero vector at rest in a bounded positive energy interval would be orthogonal to each of its nonzero boosts, however small.
2. The Hermitian momentum densities $J_i=T_{0i}$ transform as a spatial vector and implement translations and rotations of the words by the usual compact local charges. Explicitly, time profiles are smooth, real, compact, of integral one. The spatial cutoff is one on a ball covering the causal shadow of the word for all these times. The integrands are $J_i$ and $x_iJ_j-x_jJ_i$. Signs of the generators can be reversed consistently. Rotating a spatially radial smear of $J_i$ in the $ij$ plane gives $\pm J_j$ as infinitesimal variation. In particular $\langle J_i\rangle=0$.
3. Each $J_i(0)$ is a compatible point form on bounded energy intervals. Its translates smear to the field there, with $M(s)=\max_i\|P_sJ_i(0)P_s\|\le C(1+s)^p$ for some finite $C,p$. A real compact smooth smear has a closed symmetric realization on a domain containing all bounded-energy vectors, consistent with the word action. The spectral projections of its absolute value are local in any double cone containing the test. Use a local, isotonic, translation covariant net of von Neumann algebras with globally cyclic vacuum. The statement about projections matters for unbounded fields.
4. The continued reflected $J_i$ pair at positive separation agrees with its positive vacuum spectral measure $d\mu_i(E,\mathbf p)$, supported in $|\mathbf p|\le E$. Thus $\mu_i(E<s)=\|P_sJ_i(0)\Omega\|^2$. The notation on the right means restriction of the point form. For the Euclidean tensor the mixed component is odd under reflection. With the November convention the continued Hermitian label is $iT^{\mathrm E}_{0i}$, so the reflected real mixed pair carries a minus sign. No disconnected subtraction is required.

Choose nonnegative smooth probability densities $h$ on $(1/2,1)$ and $g$ on the three-dimensional ball of radius $1/4$, both of compact support, with $g$ radial. Write $\check g(x)=g(-x)$ and $u(t,x)=h(t)(g*\check g)(x)$. Set

```math
b_n=\exp\!\left[-\tfrac12\big((n-1)_+\log 2\big)^{3/2}\right],\qquad
f(z)=\sum_{n\ge0} b_n 2^{4n}u(2^nz),\qquad
f_\ell(z)=\ell^{-4}f(z/\ell).
```

Every fixed derivative series converges uniformly since $b_n$ decays faster than every geometric sequence. The support has $0\le t\le1$ and $|x|\le t$. It touches the plane only at the origin. Every derivative is zero on the plane. For the Laplace and spatial Fourier transform use

```math
D(y,q)=\int f(t,x)e^{-ty+iq\cdot x}\,dt\,d^3x,\qquad
Q(\ell)=\ell^8\int |D(\ell E,\ell\mathbf p)|^2\,d\mu_1(E,\mathbf p).
```

The subscript 1 chooses a single spatial axis. All three values agree by rotations. The factor $\ell^8$ makes $Q$ dimensionless. It is the squared reflection norm of the one smeared momentum density multiplied by this factor. Every summand in $D$ is nonnegative, since the spatial factor is $|\widehat g|^2$. For $y\ge0$, $|q|\le y$, take the least $n\ge0$ with $2^{-n}y\le1$. On this summand the temporal factor is at least $e^{-1}$ and the spatial factor is at least $\cos^2(1/4)>3/4$. Thus with $W(y)=\exp[-(\log^+y)^{3/2}]$, $\log^+y=\log\max(1,y)$,

```math
|D(y,q)|^2\ge d_0 W(y),\qquad d_0=\frac9{16e^2}.
\tag{1}
```

Also $D(y,q)=O_k((1+y)^{-k})$ uniformly in $q$ for every $k$. This follows by summing $b_n\exp(-2^{-n-1}y)$ and using $\sum b_n2^{kn}<\infty$. In particular $Q$ is finite by the polynomial bound.

**Theorem 1.** There is a universal $\eta>0$, given below, such that $Q(\ell)<\eta$ implies $m\ge1/\ell$. If $m>0$ then $Q(\ell)\to0$ as $\ell\to\infty$. In particular a sufficiently small measurement at one scale forces the requested three-time matrix inequality at every $s,h>0$ with $r=e^{-h/\ell}$.

The last assertion uses the functional calculus. At a positive spectral energy $E\ge1/\ell$ the scalar $e^{-sE}(1-e^{-hE})(r-e^{-hE})$ is nonnegative. At $E=0$ it vanishes. Conversely, if $m>0$ then $\mu_1$ is supported in $[m,\infty)$ by the zero one-point function. The decay of $D$ proves the asserted limit by taking $k>\max(p,4)$ and summing energy bands. It remains to prove the universal lower bound when $m<1/\ell$.

## 2. The charge argument

I record quantitative details to separate the use of local dynamics from spectral inference. Change units to $1/\ell$ so that the test energy is one. Momenta are divided by $1/\ell$, coordinates by $\ell$, and $J_i$ multiplied by $\ell^4$. All constants in the next two sections are dimensionless.

**Lemma 2.** If

```math
d=\sup_{x>0}e^{-2\sqrt x}M(x)\le 2^{-108},
```

then $m\ge1$ in these units.

*A time cutoff.* Let $\rho$ be the convolution of uniform probabilities on intervals of radii $1/(2j^2)$ for positive integers $j$. Their radii sum to less than one. Differentiating the first $k$ factors once, and retaining two further factors for continuity, gives a smooth compact probability with $\|\rho^{(k)}\|_1\le2^k(k!)^2$. For $\rho_R(t)=R^{-1}\rho(t/R)$, conjugating a bounded operator block between two energy intervals separated by $v>0$ and averaging in time gains the norm factor

```math
4e^{-(2/5)\sqrt{Rv}} .
\tag{2}
```

Indeed the inverse of $Y\mapsto H_+Y-YH_-$ is $Z\mapsto\int_0^\infty e^{-tH_+}Ze^{tH_-}dt$ on cuts with the indicated ordering. Its norm is at most $1/v$. Integrate by parts $k=\lfloor\sqrt{Rv/8}\rfloor$ times for the bound $4^{-k}$, and take adjoints in the opposite order.

*Nested cuts.* Put $v_l=1+2^{-l}$, $m_l=M(v_l)$, $R=2^{20}4^l$. In the angular charge use $\rho_R$ and a radial cutoff between zero and one, equal to one up to $3R/2$ and zero from $2R$ on. Commute it with $J_i$ smeared by a radial-in-space compact probability near the origin, then compress both external energies to $[0,v_{l+1})$. In either product the intermediate cut $[0,v_l)$ costs at most $m_l^2$ before spatial integration of the charge. Above it split into bands $[v_l+j,v_l+j+1)$, $j\ge0$. The two blocks cost at most $d^2e^{4\sqrt{j+3}}$ by definition of $d$. Apply (2) to the charge block with $v=2^{-l-1}+j$. The sum of the high-band costs is bounded by $d^2 2^{-40l}$, since

```math
4\sum_{j\ge0}\exp\!\left(4\sqrt{j+3}-
\tfrac25\sqrt{R(2^{-l-1}+j)}\right)\le 2^{-40l}.
```

For instance the exponent is at most $-280\,2^{l/2}\sqrt{1+j}$, $2^{l/2}\ge1+l/3$, and the remaining series is bounded by comparing groups $k\le\sqrt{1+j}<k+1$ to $(2k+1)e^{-280k}$. The spatial integral of $|x_i|+|x_j|$ over the cutoff is at most $256R^4$. Including both products and shrinking the smear to zero gives

```math
m_{l+1}\le 512 R^4(m_l^2+d^2 2^{-40l}).
\tag{3}
```

Here the rotation acts on the field index while the orbital derivative of the test vanishes. For the block calculation one can first use word vectors cut by smooth compact functions of energy, realized by Schwartz averages of common time translations. They are dense in every open upper energy cut. The absolutely summable intermediate estimates split inner products of two smeared vectors and require no invariance of the word domain under sharp projections. The point limit on the compressed right side of the commutator is in norm by boundedness of both energy and spatial momentum there.

Since $m_0\le32d$, (3) gives $m_l\le32d\,2^{-12l}$ by induction. Indeed the next upper bound is at most $2^{100}d^2 2^{-16l}$. Thus $M(1)=0$.

*Excluding all states.* For $0<c<1$ choose a real Schwartz time test of integral one with Fourier support in $(-(1-c),1-c)$. Multiply it by a spatial cutoff equal to one up to radius $L$ and zero from $2L$ on. The resulting linear translation charge annihilates the vectors of energy below $c$, including the vacuum. Its time multiplier restricts the output to energies below one, where the point blocks vanish. On bounded bands this multiplier statement follows by step approximation to the spectral integrals, then exhaustion of the output. For any fixed compact word the vacuum commutator tends to its spatial derivative acting on the vacuum. To apply the compact charge law, first truncate time smoothly to $(-L/2,L/2)$ leaving it unchanged through $L/4$. The omitted test tends to zero in Schwartz topology despite the growing spatial cutoff. Pair the untruncated commutator with bounded-energy word vectors below $c$. The derivative therefore vanishes in that cut. The spatial generators are bounded there, and totality and spatial uniqueness give $P_c\mathcal H=\mathbb C\Omega$. Let $c\uparrow1$.

## 3. Paying for rare configurations

The following estimates prevent a large charge block from being carried entirely by a local event of arbitrarily small vacuum probability. This is where locality in three spatial dimensions enters.

**Lemma 3.** Set $\epsilon=2^{-32}$. Let $A$ be a projection in a double cone $|t|+|x|<\epsilon/s$. If a unit vector $\psi\in P_s\mathcal H$ sees it with probability at least $p_0>0$, then

```math
\omega(A)>\exp[-(8\pi/\epsilon)\log^2(4/p_0)] .
\tag{4}
```

*A local contraction estimate.* For any self-adjoint contraction $B$ in a double cone of radius $R$, smooth its translate by a compact probability supported in the radius $R$ cone. Use the convolution of the uniform law on $[-R/8,R/8]^4$ and a smooth probability of radius $R/4$. The result $B'$ lies in the radius $2R$ cone, with commutators against $K=H\pm P_i^{\rm sp}$ bounded by $16/R$, where $P_i^{\rm sp}$ denotes a spatial momentum generator. Smoothing changes expectations in a unit vector in $P_b\mathcal H$ by at most $2bR$. For $X=\int g(x)\alpha_x(B')\,d^3x$, where $g$ is real smooth compact and $\alpha_x$ is spatial translation, locality gives

```math
\|[X,[K,X]]\|\le 2^{14}R^2\|g\|_2^2 .
```

Only pairs at distance at most $4R$ contribute. Integrate their common translates by Cauchy–Schwarz and use $(8R)^3$ for the displacement volume. In a unit vector $\xi\in P_b\mathcal H$, the expectation of $e^{iuX}K e^{-iuX}$ is nonnegative with second derivative bounded in absolute value by the displayed bound. The quadratic upper estimate at zero therefore bounds the square of its first derivative by twice that bound times $\langle K\rangle_\xi$. Norm smoothness of $X$ under conjugation by the translations ensures that $e^{iuX}$ preserves the domain of $K$. Taking half the difference for the two signs and using $L^2$ duality gives

```math
\|\nabla F\|_2\le512R\sqrt b,\qquad F(x)=\langle\xi,\alpha_x(B')\xi\rangle .
```

The spherical mean at radius $v$ differs from its limit at infinity by at most $\|\nabla F\|_2/\sqrt{4\pi v}$, by integrating the radial derivative and applying Cauchy–Schwarz with the radial Jacobian. The limit equals $\omega(B)$, since ball averages of spatial translates converge strongly to this scalar. On the vacuum this follows by the spectral theorem and spatial uniqueness, and on bounded local vectors by locality and global cyclicity. On the sphere of radius $v$ the difference from $F(0)$ is at most $2bv$. With $v=\sqrt{R/b}$ this proves

```math
|\langle B\rangle_\xi-\omega(B)|\le
2bR+2\sqrt{bR}+512(bR)^{3/4}<1/4\quad(bR\le4\epsilon).
\tag{5}
```

*Analytic amplification.* Put $k=\log(4/p_0)$, $L=8\pi k^2/\epsilon$ and suppose $\omega(A)\le e^{-L}$. Take the uniform average of $e^{itH/s}Ae^{-itH/s}$ on $[-\epsilon,\epsilon]$ and its spectral projection $B$ onto $(e^{-L/2},1]$. It lies in the radius $2\epsilon/s$ cone and $\omega(B)\le e^{-L/2}$. For unit $\zeta$ orthogonal to the range of $B$ and unit $\eta'$, the function

```math
u(z)=\langle\zeta,e^{izH/s}A\eta'\rangle
```

is bounded by one in the upper half-plane. On the interval its average squared modulus is at most $e^{-L/2}$. The Poisson submean inequality for $\log |u|$ and Jensen give $\log|u(ik)|\le-\epsilon L/(4\pi k)=-2k$. The Poisson kernel there is at least $1/(2\pi k)$ on the interval. Truncating the logarithm from below gives the same conclusion with boundary zeros. Thus $\|(1-B)e^{-kH/s}A\|\le e^{-2k}$. For $w=e^{-kH/s}A\psi$, one has $\|P_{2s}w\|\ge e^{-k}p_0$ by first restricting to the input band, and $\|(1-P_{2s})w\|\le e^{-2k}$. Its normalized low part therefore sees $B$ with probability at least $1-(2e^{-k}/p_0)^2=3/4$, contradicting (5).

**Lemma 4.** For $V(y)=\max_i\|P_yJ_i(0)\Omega\|$ there is a numerical $K<\infty$ with

```math
\sup_{x\ge1} W(x)M(x)\le K\sup_{x\ge1} W(x)^{1/2} V(x).
\tag{6}
```

Denote the two suprema, before multiplication by $K$, by $A_*,B_*$. For $A_*>0$ choose $s=e^u$, $u\ge0$, with $M(s)>A_*e^{u^{3/2}}/2$ and choose a maximizing component. Let $Y$ be its real smooth smear with time probability $\rho_{\epsilon/(2s)}$ from (2) and spatial probability in the ball of radius $\epsilon/(2s)$. Then $\|P_sYP_s\|\ge(1-2\epsilon)M(s)$. On the output band $[js,(j+1)s)$ the norms of $YP_s$ and $Y\Omega$ are at most

```math
L_j M((j+1)s),\quad L_j V((j+1)s),\qquad
L_j=4\exp[-\tfrac25\sqrt{\epsilon(j-1)_+/2}],
```

by (2). For $v=\log(j+1)$ use

```math
(u+v)^{3/2}-u^{3/2}\le2\sqrt u\,v+2v^{3/2}
\le u^{2/3}+2v^4+2v^{3/2}.
```

The last inequality follows by maximizing over $\sqrt u$. The constant

```math
B_0=\sum_{j\ge0} L_j\exp\!\left(2\log^4(j+1)+2\log^{3/2}(j+1)\right)
```

is finite. We get

```math
\|YP_s\|\le 2 B_0 e^{u^{2/3}} M(s),\qquad
\|Y\Omega\|\le B_0B_*e^{u^{3/2}/2+u^{2/3}} .
```

Take a unit $\psi\in P_s\mathcal H$ with $|\langle Y\rangle_\psi|\ge M(s)/2$ by symmetry. For $\Xi=\mathbf1_{[M(s)/4,\infty)}(|Y|)$ the low piece $Y(1-\Xi)$ has norm at most $M(s)/4$. The projection preserves the domain of $Y$. Move the other $Y$ to the left by symmetry to deduce $\|\Xi\psi\|\ge (8B_0)^{-1}e^{-u^{2/3}}$. Apply (4) with $p(u)=(8B_0)^{-2}e^{-2u^{2/3}}$ and use $\|Y\Omega\|\ge M(s)\sqrt{\omega(\Xi)}/4$. This proves (6) with

```math
K=8B_0\exp\sup_{u\ge0}
\left[-\tfrac12u^{3/2}+u^{2/3}+
\tfrac{4\pi}{\epsilon}\log^2(4/p(u))\right].
```

The negative power $3/2$ dominates $4/3$, so the constant is finite. These explicit constants are very conservative.

*Completion of Theorem 1.* Write $L_*=\max(1,\sup_{x\ge1}e^{-2\sqrt x}/W(x))<\infty$. By monotonicity of $M$ the quantity $d$ of Lemma 2 is at most $L_* A_*$. If $m<1$ in the rescaled units, (6) gives $B_*>2^{-108}/(L_* K)$. By (1), positivity, and the fact that $W$ is nonincreasing, $Q(1)\ge d_0 B_*^2$ in those units. Thus a valid threshold is

```math
\eta=d_0\left(\frac{2^{-108}}{L_*K}\right)^2 .
\tag{7}
```

This proof never assumes a bound on the first positive spectral level. The local charges have to act on the entire family of physical word vectors.

## 4. What can be charged to a Wilson construction

Use one fixed [November matched run](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/Construction.lean) for one compact matrix group with nonabelian simple real Lie algebra. Fix an increasing volume sequence, its one refinement, and the hierarchy returned on it. The references in this section are to revision c1bb5a5566b2bad9d593980d470439f815895317. They identify source inputs. They are not an independent Lean replay of the new argument.

**Phase and charge.** The [continuum predicate](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean#L18-L48) couples the lattice family, phases, stress and short-distance fields. For a given phase the [continued stress](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L35-L151) gives the Wick convention, the stress adjoint and a compact-cutoff commutator. For translations use the constant Lorentz path and a unit spatial direction. For rotations use the ordinary spatial rotation path in the $ij$ plane, with translation set to zero. The tensor law rotates the mixed components, and the grade-four map is injective. Consequently one may differentiate the finite-dimensional grade-four representatives directly. The orbital derivative on a radial test is zero. The product rule extends the compact charge to each word using a common cutoff. The source uses the last coordinate for time.

**Analytic domain.** The point and net hypotheses merit a separate check. A Wightman commutation identity on a common domain alone does not justify moving spectral projections of unbounded smears. The internal route uses the original ordered slab attachment for the actual witness. The [hierarchy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/Hierarchy.lean) takes its fields from the final record. The [phase records and common bounds](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/EveryPhase/Pack.lean#L117-L206) and [slab composition](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OS/Slabs.lean#L101-L148) suggest the following concrete check, following the phase-attachment paper cited above.

* If $B_r$ is the one-letter centered slab insertion of total width $2r$, require $B_{r+s}=e^{-sH}B_r e^{-sH}$, $\|B_r\|\le Cr^{-p}$ for $0<r\le1$, and the actual identification of its translation action. Inverting the two heat factors only on $P_b$ with $r=(1+b)^{-1}$ gives point norm at most $e^2C(1+b)^p$, independent of the choice of padding.
* On unit energy bands $i,j$, time integration by parts as in (2) bounds smears by $C_{g,N}(1+i+j)^p(1+|i-j|)^{-N}$ for each integer $N$. Summation with polynomial weights gives continuous maps on $\bigcap_n\operatorname{Dom}(1+H)^n$. Require the ordered heat products of these smears to converge to the constructed physical words under the specified attachment. The smears then agree with the physical fields, since the heat factors tend to one in every smooth-energy seminorm. This identification requires left extensions of each word as well.
* For adjoint pairs on that smooth domain the [strong-locality argument, §§2–5](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/strong-locality.tex) regularizes $1+A^*A$ by positive time averages, takes inverse operators preserving the domain, and passes to the graph limit. Applied to all the fields, it gives the required local spectral projections and global cyclicity. The paper is a separate analytic input. I inspected the argument, including the energy-band summations and graph-limit step. A formal application to this precise run is outside the checks here.

**A uniform ultraviolet budget.** Write $G_\chi(t)=\int e^{-tE}\,d\mu_{1,\chi}$ for the axis pair in phase $\chi$. In [ShortDistance.MaxwellLimit.mixed](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ShortDistance.lean#L80-L108), take two marked stress slots, derivative order zero and the unit time-axis pair. This uses all small radii, including those between the separate sampling radii. In the [free reference](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FreeFields.lean#L53-L110), differentiating $1/(4\pi^2|x|^2)$ gives the same-color electric and magnetic axis contractions $-1/(\pi^2t^4)$ and $1/(\pi^2t^4)$ respectively. The two transverse terms in $T^{\rm E}_{01}$ have zero cross-contraction with each other. Thus, including the reflection sign,

```math
t^8G_\chi(t)\longrightarrow 2\dim\mathfrak g/\pi^4
```

uniformly over the phases. It follows that for some $t_0>0$ and $U=4\dim\mathfrak g/\pi^4$,

```math
t^8G_\chi(t)\le U\qquad(0<t\le t_0).
\tag{8}
```

The onset $t_0$ is not numerically supplied by this argument. The same comparison makes the mixed pair nonzero for small positive $t$ and its vacuum mean is zero. Simplicity and the spectral exhaustion $[1/j,j]$ therefore give a nonzero excitation at some finite positive energy in each tested phase. The [uniform phase bound](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FieldMeasurements.lean#L20-L27) at any $0<\delta<1$ also transfers the leading centered trace two-point coefficient from the designated phase to each other phase of this hierarchy. Indeed $r^{1-\delta}\log^2(1/r)\to0$ and the change of centering contributes only bounded constants before multiplication by $r^8\log^2(1/r)$. Changing the selected character in a formal target with further conditions still requires checking those conditions.

**Finite truncation.** Let $Q_N(\ell,\chi)$ use only $n=0,\ldots,N$. In a phase with the positive spectral representation, the partial multipliers increase pointwise. For $\ell\,2^{-N-1}\le t_0$ the triangle inequality in the reflection Hilbert space and (8) give

```math
0\le\sqrt{Q(\ell,\chi)}-\sqrt{Q_N(\ell,\chi)}
\le\sqrt U\sum_{n>N} b_n 2^{4n}=:\mathcal E_N .
\tag{9}
```

For a single omitted summand the modulus of its multiplier is at most $b_n e^{-\ell E2^{-n-1}}$, which proves the bound. The tail tends to zero uniformly in $\chi$. For a numerical bound, the ratio of the summands is decreasing for $n\ge1$, so a geometric majorant works once the ratio is below one. This calculation pays for every omitted resolution. No spatial or temporal coarse variable is declared complete.

**Operational statement.** The mesh limit at fixed volume uses [compact tests supported on strictly separated configurations](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Geometry.lean#L59-L73). The full test has a support point on the diagonal despite vanishing to all orders there. Use $Q_N$ first. Its two supports have time separation at least $\ell 2^{-N}$. The [adjoint and token map](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L67-L86) supplies preimages of the two labels. The [Wilson prescription](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonLattice.lean#L53-L84) is a two-slot sum with mesh factor $a^8$ under the Wilson weight. The finite support lies in each sufficiently large physical period. Take mesh to zero at that fixed period and then the chosen increasing volume refinement. The result is the phase average of $Q_N$, by the mixture law and continuity on the compact separated supports. Now (9) gives the order limit. Convergence at separated points alone does not bound an arbitrary moving near-contact reading at finite cutoff.

For one designated phase the sufficient strict inequality is

```math
\sqrt{Q_N(\ell,\chi)}+\mathcal E_N<\sqrt\eta .
\tag{10}
```

For an existence statement about **some** phase, the same strict inequality with $Q_N$ replaced by its phase average suffices for the gap part. At least one phase then has $Q_N$ no larger than the average. A uniform bound for all phases requires a supremum. To recover one chosen $\chi$ if needed, the [separated trains](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Phases.lean#L32-L52) yield all moments of the continuous phase readings after the two regulator limits. Approximate the finite support integrals in $Q_N$ by quadrature at separated points. Uniform approximation in the phases can use the common slab bounds and the cone on fixed time buffers to bound first derivatives of the pair. Equivalently the uniform short-time bound (8), spectral positivity, and a fixed nonzero separation bound those derivatives by a finite uniform constant. The algebra of phase readings and their conjugates contains constants and separates characters. Uniform approximation on the compact character space by this algebra, followed by concentrating nonnegative weights in shrinking neighborhoods of $\chi$, yields its value by continuity and full support. This extra step is unnecessary for the unselected expectation.

The missing dynamical bound is (10), or the direct compact bound $Q(\ell,\chi)<\eta$, at one physical length in an admissible phase with the analytic attachments above. The Wilson short-distance limit only addresses the omitted tail. It gives no strict infrared saving for the retained part.

## 5. A simple-vacuum obstruction to finite readings plus ultraviolet jets

Here is a stress test of approaches that would infer (10) from arbitrary finite separated readings without ultraviolet control of the actual theory.

**Theorem 5.** Fix $\Delta>0$ and a finite list of separated Euclidean stress correlations, with any finite derivatives and compact smears on separated configurations. There are two four-dimensional local positive-metric theories whose total improved stresses match every listed value exactly. For every arity $a$, every component and every fixed number of derivatives in the separated coordinates, the difference of their rescaled correlations

```math
t^{4a}\left(\langle T(tx_1)\cdots T(tx_a)\rangle_A
       -\langle T(tx_1)\cdots T(tx_a)\rangle_B\right)
```

is $O(t^L)$ for every $L$ as $t\downarrow0$, uniformly on compact sets of distinct points. The first Hilbert space has threshold $\Delta$ and the second zero. Both have a simple vacuum. If one keeps only the vacuum space generated by the stress, the thresholds are $2\Delta$ and zero respectively. The signed difference being flat makes no assertion that the individual theories have finite leading ultraviolet normalization.

### 5.1. A paired interpolation lemma

Measure squared masses in fixed units and put $a_0=\Delta^2$. Write $\mu_A=\sum_i\delta_{A_i}$ and similarly for $B$. Consider a finite real vector $\Phi$ of polynomial functionals on finite mass lists of the form

```math
\Phi(\mu)=\sum_{j=0}^D\int K_j(s_1,\ldots,s_j)\,d\mu^{\otimes j}.
```

Take symmetric kernels continuous through zero and real analytic when all arguments are positive. Require the partial derivative in a positive argument to be jointly continuous up to the other zero faces. On bounded sets the partial derivatives may grow at most as a fixed power of $1+|\log s_i|$ when the differentiated argument $s_i$ decreases to zero, uniformly in the other arguments. Require the kernels and their first derivatives to decrease faster than any inverse power of the largest argument at infinity, uniformly after allowing the same logarithmic derivative loss. These conditions also ensure convergence of $\Phi$ on the sparse lists below.

There exist paired, locally finite lists of squared masses $(A_i,B_i)$ starting with $(a_0,0)$, all other entries strictly above $a_0$, such that

```math
\begin{aligned}
&\Phi(\mu_A)=\Phi(\mu_B),\\
&\sum_i[p_{kl}(A_i)-p_{kl}(B_i)]=0 &&
(k\ge1,\ 0\le l\le k),\qquad p_{kl}(s)=s^k(\log s)^l,\\
&\sum_i |A_i-B_i|(1+A_i+B_i)^d<\infty &&
\text{for every nonnegative integer }d .
\end{aligned}
\tag{11}
```

Use $p_{kl}(0)=0$. Only paired differences are summed in the second line. Each separate positive-power mass sum would be divergent. Given any increasing function $N_*(R)\to\infty$, each counting function may be taken at most $N_*(R)$ eventually and $O(\log(2+R))$.

*Moving a single mass through a level set.* For a positive atom at $x$, the derivative per unit weight for moving it is

```math
V_x(\mu)=\sum_{j=1}^D j\int \partial_1 K_j(x,s_2,\ldots,s_j)\,d\mu^{\otimes(j-1)}.
```

Let $q$ be the maximal rank of the family $V_x(\mu)$ for positive $x$ and finite positive atomic $\mu$ with positive atom positions. If $q=0$, the functionals are constant on each fixed-cardinality positive mass list and extend continuously through zero. Omit the anchors below in this case.

For $q>0$, let $d_*$ be the largest nonzero polynomial degree in the weights of any $q$-rowed square minor of columns $V_{x_i}(\mu)$ over all finite list lengths and positive arguments. Choose a row set $I$, a finite positive atomic measure $\nu=\sum_j c_j\delta_{s_j}$, and evaluation positions $s_1,\ldots,s_q$ such that the degree-$d_*$ term of this minor is nonzero. We may put every $s_j>a_0$ by real analyticity on connected positive orthants. We can include the evaluation points in the support by giving them small extra weights, and take all $c_j$ rational and positive by continuity. This choice is possible even when the original maximizing evaluation points were not atoms.

Use a large integer $M$ with every $Mc_j$ integral, and replace $\nu$ by $\nu_z$ by moving the first $q$ positions to $s_j+z_j$. Write $\mu(y,z)=\delta_y+M\nu_z$ for $0\le y\le a_0$. For all small $z$ the determinant of $\partial_z\Phi_I(\mu(y,z))$ is bounded below in absolute value by a fixed positive multiple of $M^{q+d_*}$. The highest-degree coefficient is independent of $y$ since it uses only the $M\nu_z$ term in the homogeneous polynomial. The remaining coefficients are bounded uniformly because the differentiated anchor arguments are bounded away from zero. For $y>0$ each Cramer numerator with a column replaced by $\partial_y\Phi_I$ is bounded by

```math
C M^{q-1+d_*}(1+|\log y|)^C.
```

Indeed the replacement column is $V_y(\mu)$ with no factor $M$. The residual minor has degree at most $d_*$ and its entries involving differentiation at $y$ have the allowed logarithmic bound. All coefficients of strictly higher degrees vanish identically by the maximal choice of $d_*$.

Start with $z(a_0)=0$ and solve

```math
z'(y)=-(\partial_z\Phi_I)^{-1}\partial_y\Phi_I .
```

The bound on $z'$ is integrable down to zero and $O(M^{-1})$ after integration. Thus for large $M$ the solution exists over the whole interval and extends continuously to zero, keeping every anchor above $a_0$. All components of $\Phi$ are constant along this path. The chosen rows have zero derivative, and the full differential in atom positions has rank at most $q$ while the chosen rows already have rank $q$. This last point is useful for dependent nonlinear readings.

*One correction step.* Suppose $\Phi$ and all moment sums through degree $k-1$ are constant on a path of finite lists as just constructed, continuous on $[0,a_0]$ and smooth in the interior. Assume the chosen anchor Jacobian remains invertible on the path, including its endpoints. Put $D_k=k(k+3)/2$. Choose $D_k$ points $t_i$ in $(1,2)$ where the derivative evaluation matrix of the $p_{jl}$ for $1\le j\le k$ is nonsingular. Such points exist since the derivatives span $e^{(j-1)w}$ times all polynomials in $w=\log t$ of degree through $j$. These functions are independent, as seen by analytic continuation and taking the largest exponential rate first as $w\to+\infty$.

At the endpoint $a_0$ add the block of masses $Rt_i$ for large $R$. Use the values of $\Phi_I$ and all moments through degree $k$ at this new endpoint as targets over the entire path. At position $y$ add the block $R(t_i+v_i)$ and allow additional shifts of the $q$ anchors. For the moment equations use the equivalent basis

```math
p_{jl}(s/R)=R^{-j}s^j(\log s-\log R)^l .
```

The old residuals vanish for $j<k$ and are $O_k(R^{-k}(1+\log R)^k)$ uniformly for $j=k$. The new block in these equations is $v\mapsto\sum_i[p_{jl}(t_i+v_i)-p_{jl}(t_i)]$ with the chosen invertible derivative. In the $\Phi_I$ equations every term involving the new block, including the first derivatives with respect to anchor and block shifts, tends to zero faster than every inverse power of $R$, uniformly on a small fixed ball. Conversely, in the rescaled moment equations the first derivatives in the anchor variables tend uniformly to zero.

The system in anchor increments and $v$ converges in $C^1$ in these variables to one with invertible block diagonal derivative at zero, uniformly in the path parameter. Its value at zero has norm $O_k(R^{-k}(1+\log R)^k)$. Compose with the inverse limiting derivative and subtract from the identity. The resulting map has Lipschitz constant at most $1/2$ after shrinking the ball and increasing $R$ uniformly, by compactness. It maps the ball of twice its value at zero in norm into itself. The unique small root is continuous up to the endpoints, smooth in the interior, zero at $a_0$, and of the asserted order. This verifies the inductive hypotheses for the chosen rows and all moments through degree $k$. All the other components of $\Phi$ are again constant by the differential rank argument along the corrected path.

*Infinite construction.* Take $A$ at the endpoint $a_0$ and $B$ at zero. Choose each new $R=R_k$ large enough that the block lies beyond all previous blocks, grows at least geometrically, and the sum of anchor motions stays in the chosen neighborhood by a prescribed geometric budget. Each fresh shift in squared mass is $O_k(R_k^{1-k}(1+\log R_k)^k)$. Thus for $k\ge3$ one may also require the contribution of this block to the last sum of (11) to be at most $2^{-k}$ for all $d\le k-2$. Make $N_*(R_k/2)$ and $\log(2+R_k/2)$ exceed the total count through this block. All these requirements are compatible since $R_k$ has no upper restriction. The anchor positions converge. For each fixed moment equation the paired tail is absolutely summable by (11)'s last bound and the mean value theorem. Each kernel sum in $\Phi$ converges absolutely by sparse counting and rapid decay. Passage to the limit preserves every equation.

### 5.2. The physical comparison theories

Use the symmetric Fock spaces over direct sums of scalar one-particle spaces with the listed masses. For each species take the flat Euclidean improved stress, in vacuum Wick order,

```math
T_{ab}={:}\partial_a\phi\,\partial_b\phi
-\tfrac12\delta_{ab}\big((\partial\phi)^2+s\phi^2\big)
-\tfrac16(\partial_a\partial_b-\delta_{ab}\partial^2)\phi^2{:}.
```

Sum over species with unit coefficients. The Lorentzian version uses the corresponding Lorentzian metric and wave operator. The improvement is a spatial derivative in the momentum density and a spatial Laplacian in the energy density. The integrated contributions to translation and angular charges vanish, with the terms from cutoff derivatives commuting with the word by spacelike separation. For a finite sum the canonical commutation relations give the translation and rotation laws. These pass to the infinite sum as distributional identities.

For that passage, orient each Wick contraction of a Wightman word from the earlier to the later slot in the word order. Its momentum is on a positive mass shell. At the cut between two successive slots the total crossing energy is the sum of incoming external energies up to that cut with the Fourier signs chosen consistently. Every internal energy is therefore bounded by the sum of absolute external energies. Each connected stress contraction uses one species. At total external size at most $R$, only $O(\log(2+R))$ species contribute per such component, each shell has measure $O((1+R)^2)$ on this cut, and all derivative and mass factors grow at most polynomially. Splitting into dyadic external sizes and using Schwartz decay proves absolute convergence of every smeared contraction. The same argument applies with any finitely many specified elementary fields. The finite partial-sum word vectors are Cauchy by their paired norm kernels. Consequently vacuum positivity, locality, covariance, the charge laws and common word action pass to the limit. The elementary fields generate the Fock space, whose vacuum is simple. This construction uses a discrete tower. The issue of a singular translation density for continuous generalized-free-field mass labels is discussed by [Dütsch and Rehren, §3](https://arxiv.org/abs/math-ph/0209035).

The full spaces have the asserted thresholds by addition of one-particle energies. In the stress-generated spaces only even numbers in each species are created. The off-diagonal shear creates two particles of the lowest species with nonzero wavefunction arbitrarily close to their threshold. For example in the rest frame with opposite spatial momenta its two-leg amplitude contains a nonzero multiple of $p_1p_2$, and it stays nonzero on an open set. The zero-mass case uses small opposite nonzero momenta. The asserted restrictions on the stress-generated spectra follow. The massless conformal scalar contributes zero to the trace, so even the gapless example has a gapped nonzero centered trace.

### 5.3. Matching the readings and every algebraic order

For a separated configuration the scalar covariance is

```math
C_s(x)=\frac{\sqrt s}{4\pi^2 |x|}K_1(\sqrt s|x|),\qquad
C_0(x)=\frac1{4\pi^2 |x|^2}.
```

Each connected stress correlation is additive over species. A raw moment is a sum over partitions of the insertion slots, with one connected factor for each block. Give each block its own squared mass variable, multiply the connected factors and then apply the prescribed joint test. Symmetrize over the block mass variables. These are exactly kernels of the form in §5.1, including for nonfactorized joint tests. Take real and imaginary parts if needed. Analyticity on the positive orthant, continuity to zero, the logarithmic derivative bound and rapid decay follow from the [integer-order series](https://dlmf.nist.gov/10.31#E1) and [large-argument estimates](https://dlmf.nist.gov/10.40#E2) for $K_1$, uniformly on compact separated sets. In particular each nonzero connected factor contains a propagator for its assigned mass. Equation (11) gives the exact finite-list match.

For a connected correlation of arity $a$, after rescaling the positions by $t$ and multiplying by $t^{4a}$ the single-species kernel becomes a function $F_x(y)$ of $y=t^2s$. The series of $K_1$ and Wick's formula give a constant and terms $y^k(\log y)^l$ with $0\le l\le k$. After degree $N$ the derivative of the remainder satisfies

```math
|R_{N,x}'(y)|\le C_N y^N(1+|\log y|^{N+1}),\qquad y>0.
```

For $y\le1$ this follows by differentiating the convergent power and logarithm series. For $y\ge1$ the kernel decays and the subtracted polynomial satisfies the bound. The estimate holds uniformly on compact separated sets with any fixed number of coordinate derivatives. The paired moment sums in (11) cancel every retained term, including the powers of $\log t$. For masses bounded away from zero, the remaining paired difference is bounded by

```math
C_N' t^{2N+2}(1+|\log t|^{N+1})|A_i-B_i|(1+A_i+B_i)^{2N+2}
```

for $0<t\le1$ by the mean value theorem. The first pair with a zero entry obeys the same order in $t$ directly. Sum by (11). For disconnected correlations each common rescaled connected factor is $O(1+|\log t|)$ by the species count below $1/t^2$ and summation of the exponentially decreasing higher shells. The partition formula then preserves flatness of the difference, proving Theorem 5 in the stated scope.

### 5.4. How to detect the impostor

At zero spatial displacement the shear pair of one species is

```math
G_s(t)=\frac{1}{6\pi^4t^8}L(t\sqrt s),\qquad
L(x)=\frac{x^4}{24}\big(4K_2(x)^2+K_1(x)K_3(x)\big),\quad L(0)=1 .
\tag{12}
```

Indeed $T_{12}=\frac23{:}\partial_1\phi\,\partial_2\phi{:}-\frac13{:}\phi\,\partial_1\partial_2\phi{:}$. Odd transverse derivatives vanish on the axis. The two surviving Wick expressions are $4(\partial_1^2 C_s)^2/9$ and $C_s\partial_1^2\partial_2^2 C_s/9$. Differentiating the radial covariance using the [Bessel recurrences](https://dlmf.nist.gov/10.29) gives (12).

For any fixed $h>0$ and $r=e^{-h\Delta}$, the gapped theory passes the three-time inequality for all physical vectors. Include every entry of any prescribed finite list of separated point-word stress matrices at the three times in the matching data. The gapless theory passes the same finite tests exactly. In it the higher species have threshold at least $2\Delta$, so the raw shear pair satisfies

```math
rG(t)+G(t+2h)-(1+r)G(t+h)
=-\frac{8(1-r)h}{6\pi^4t^9}+O(t^{-10}).
```

It fails for all sufficiently large $t$. These later readings can use the original fixed three delays by translating the preparing word farther into positive Euclidean time. The reflected point vectors at positive padding are normalizable by (12).

Both theories pay for this hiding mechanism. At short times every finite subset of species contributes its cardinality to the limit of $6\pi^4t^8G(t)$, and all terms are positive. Hence the full expression diverges. The same is true of the reflected momentum-density normalization, by the nonzero massless limit for each species. For a finite tower of $n$ species all of mass at least $\Delta$, even matching the massless shear lower bound at time $t$ requires

```math
n\ge L(t\Delta)^{-1}\sim \frac{48}{5\pi}(t\Delta)^{-3} e^{2t\Delta}.
```

Here $L$ is decreasing since $x^\nu K_\nu(x)$ decreases for each $\nu=1,2,3$. Thus unrestricted species counts cannot substitute for the common ultraviolet bound in (9). The counterexample does not have the Wilson action or the Maxwell ultraviolet limit, and it asserts no equality of full operator product expansions with arbitrary distant spectators.

The [replay](../checks/distant.py) uses the standard Python library. For a finite numerical illustration set $\Delta=1/4$. Use one mass $\Delta$ versus zero, and eight groups of a million fields per group. Adjust the common mass within each group on the second side. Four Newton updates at each of 100 and 120 decimal digits matched (12) at times $1,2,3$ and all five moment differences through degree two with maximum computed residual below $5\cdot10^{-77}$. This is evidence for a finite example, without using roundoff as an equality proof. With $\tau=1/4$ as the point preparation padding these are the three readings at $s=1/2,h=1$. Their scalar form is positive for $r=e^{-1/4}$. At $300,301,302$ the gapless form times $6\pi^4\,300^8$ is below $-1/250$ by exact rational inequalities. For that last estimate $e^x\sqrt x\,K_\nu(x)$ decreases for $\nu\ge1/2$ by [the positive integral for $K_\nu$](https://dlmf.nist.gov/10.32#E8) after the substitution $v=x(t-1)$ in the integral over $t\ge1$. Consequently $L(x)\le x^3 e^{-2(x-1)}$ for $x\ge1$.

## 6. What the Wilson ultraviolet data exclude

The counterexample introduces separate fields for separate species. The Wilson hierarchy has more structure. The following results concern the **registered fields**, meaning the union of the finite-dimensional spaces of labels in that hierarchy. They do not assert that every distribution affiliated with a completion of a local algebra is a registered field.

### 6.1. The physical degree can be read from the vacuum

Write $V_d$ for the image of the physical labels through degree $d$ and $F_d$ for their free Maxwell reference space. By the [table laws and reconstruction](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L27-L66) the $V_d$ are nested and the degree maps are injective on each grade. Let $L_{r,d}:F_d\to V_d$ denote the short-distance frame. Fix norms once in every finite-dimensional space. Define $N_v(r)$ as the norm of a one-insertion vector for label $v$ at time $r>0$ and spatial position zero. Equivalently its square is the adjoint-reflected Euclidean pair at separation $2r$. The norm takes all contributions, including possible vacuum terms.

**Proposition 6.** In a reconstructed phase, for every fixed nonzero registered label $v$ of smallest possible degree $d$,

```math
\lim_{r\downarrow0}\frac{\log N_v(r)}{\log(1/r)}=d.
\tag{13}
```

Here and below numerical logarithms use fixed reference units. This only needs positivity of the reflected word Gram matrices at strictly ordered positive times, the marked and unmarked Maxwell comparison, and the grade and adjoint conditions specified below. It does not require an energy bound on unbounded operators.

*Reflection and the adjoint.* Use the phase reconstruction of §4. Strictly ordered point Gram matrices can equivalently be obtained by continuing the positive-energy Wightman words. For clarity, in the real time differences between successive slots the Fourier variables are intermediate energies, all nonnegative in the translation convention of the continued tube. Positive imaginary differences multiply their measures or distributions by $e^{-\tau E}$. For vectors one can implement each multiplier by a Schwartz function of the common time frequency of the corresponding subword, equal to this exponential on the nonnegative axis. Such averaging uses real translations of subwords and the joint word tests. In a reflected inner product the two multipliers adjacent to the cut combine into the exponential at the sum of their heights. The continuation agrees with the specified tube because the Cauchy–Riemann equation in each time becomes the multiplier equation after Fourier transformation, first on compact frequency tests, with the same tempered boundary. The slice bounds in [PhaseSource](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L89-L141) give tempered slices in the open tube. Approximate real coordinates by smooth point tests there and use joint continuity at strictly ordered points. This proves the required Gram positivity without a coincidence limit. The physical adjoint preserves $V_e$ at every degree $e$. Indeed every grade-$e$ representative is the projection of a token, the token has a raw presentation at its projected degree by surjectivity and the quotient identity, and [tokenOS and respects](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L32-L86) keep the reflected adjoint at that degree.

*Upper and lower estimates.* By [FrameBounds and MaxwellLimit](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ShortDistance.lean#L65-L108), for every $\delta>0$,

```math
\|L_{r,e}^{-1}w\|\le C_\delta r^{-e-\delta}\|w\|,\qquad
|\varphi L_{r,d}u|\le C_{\delta,\varphi} r^{e-\delta}\|u\|
\quad\text{if }\varphi|_{V_{e-1}}=0 .
\tag{14}
```

In the second bound $0\le e\le d$ and $V_{-1}=0$. At any fixed separated configuration, a correlation of frame images is uniformly bounded multilinearly in its free entries at all small scales. Apply the unmarked comparison on finite bases to see this. It follows that fixed physical entries of degrees $e_j$ cost at most $C_\delta \prod_j r^{-e_j-\delta}$ in that correlation. Apply this to $v$ and its adjoint to get $N_v(r)\le C_\delta r^{-d-\delta}$. Taking a linear functional nonzero on $v$ and killing $V_{d-1}$ gives $\|L_{r,d}^{-1}v\|\ge c_\delta r^{-d+\delta}$ by (14).

For the converse bound on $N_v$, choose a finite list of free probes detecting $F_d$. In each, the distinguished field is at $(1,0)$ and all other insertions are at distinct negative times. Such probes exist by [Reference.detected](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FreeFields.lean#L97-L110). A nonzero Wick correlation is real analytic on the connected separated configuration space, so it cannot vanish on every configuration with the distinguished slot later than all the others by more than one. Translate to set the distinguished slot, and use finite dimensionality to extract the list. Replace all entries by their frame images at radius $r$ and scale the configurations by $r$. The resulting linear functionals still detect with a uniform lower singular value on $F_d$ for small $r$, by convergence on a basis.

Each spectator word so obtained has reflected norm $O_\epsilon(r^{-\epsilon})$ for any $\epsilon>0$. To prove this, expand each frame-image spectator in a fixed basis adapted to the filtration. A basis vector first appearing at degree $e$ has coefficient $O_\delta(r^{e-\delta})$ by the second half of (14). Its adjoint is still represented by fixed entries through degree $e$. Apply the fixed-entry bound to the reflected pair of the whole spectator word. A factor costs at most $O_\delta(r^{-2\delta})$ after multiplication by its coefficient. Use a sufficiently small $\delta$ for the fixed finite list. Cauchy–Schwarz across the reflection plane now gives

```math
c_\delta r^{-d+\delta}\le\|L_{r,d}^{-1}v\|
\le C_\epsilon r^{-\epsilon}N_v(r).
```

Since $\delta,\epsilon$ are arbitrary, (13) follows. This argument allows poorly conditioned moving frames and does not presume that they intertwine rotations.

### 6.2. Recovering the rotation representation by ratios of bilinear forms

**Proposition 7.** For a compact matrix group with nonabelian simple real Lie algebra, the space $V_4$ contains exactly one copy of the spatial vector representation of $SO(3)$. That copy is the three-dimensional space of momentum densities.

*Free space.* Up to weight four, a linear curvature or derivative cannot be invariant because its color is adjoint and the center of the Lie algebra is zero. A quadratic term must use two undifferentiated curvatures. Their only invariant color pairing is a multiple of the trace metric. To see uniqueness, separate a commuting endomorphism into the symmetric and skew parts relative to this metric. Symmetric eigenspaces are ideals, so that part is scalar. If the skew part $K$ is nonzero, $K^2$ is a negative scalar by the same reasoning. But $\operatorname{ad}_{Kx}=K\operatorname{ad}_x$ is both skew, by invariance, and symmetric, as the product of commuting skew operators. Hence $Kx$ is central, a contradiction. Complexification gives the complex statement. Extra components of a disconnected group preserve the same pairing. There are no relations among the quadratic polynomials indexed by unordered pairs of the six two-form components, as can be seen by using a single fixed unit color. Thus

```math
F_4=\mathbb C\oplus\operatorname{Sym}^2(\Lambda^2\mathbb C^4),
\qquad \dim V_4=\dim F_4=22.
```

*An eighth harmonic.* At each small $r$ write $B_r(n)$ for the complex **bilinear** moment matrix in frame coordinates at positions $0,rn$ for a unit four-vector $n$. By the Maxwell comparison these matrices converge uniformly in $n$ to $B_0(n)$. By differentiating the free Green kernel, the curvature pair on the unit sphere is $\pi^{-2}\Lambda^2 S_n$ in each color, where $S_n=1-2nn^\mathsf{T}$ is Euclidean reflection. Wick's rule gives $B_0(n)$ as the unit entry plus a nonzero constant times the symmetric square of that orthogonal matrix, using the ordinary bilinear tensor pairing. Hence all $B_r(n)$ are invertible for sufficiently small $r$ and

```math
A_r(n,m)=B_r(n)^{-1}B_r(m)\longrightarrow
1\oplus\operatorname{Sym}^2(\Lambda^2(S_nS_m)).
\tag{15}
```

The use of a ratio removes the unknown congruence of the two-point forms. Indeed by the [continuous rotation action and covariance](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/StressTensor.lean#L58-L83), $A_r(Rn,Rm)=D_r(R)A_r(n,m)D_r(R)^{-1}$ where $D_r=L_{r,4}^{-1}D L_{r,4}$ is conjugate to the actual rotation representation $D$ on $V_4$. No bound on $D_r$ is needed.

Number the four axes from 1 to 4. For either sign let $R(\theta)$ rotate the $12$ and $34$ planes by $\theta$ and $\pm\theta$. Take $n=e_1,m=e_3$. The product $S_n S_m$ sends

```math
\alpha_\pm=(e_1+i e_2)\wedge(e_3\pm i e_4)
```

to its complex conjugate. Under the indicated circle the symmetric square $\alpha_\pm^{\otimes2}$ has weight $-4$ and its conjugate weight $4$. Thus the right side of (15) with $n,m$ rotated sends that square to $e^{8i\theta}\overline{\alpha_\pm}^{\otimes2}$. Its eighth Fourier coefficient is nonzero for each circle. Uniform convergence forces an eighth harmonic in the conjugation action on $\operatorname{End}(V_4)$ for each of the two circles.

*Counting weights.* The connected rotation group acts through the two unit-quaternion factors $x\mapsto u x v^{-1}$ with diagonal sign kernel. In complex irreducibles write $[a,b]$ for the two nonnegative integer highest weights. The dimension is $(a+1)(b+1)$, with $a+b$ even to kill the kernel. Each circle above is one of the two quaternion circles, up to interchanging or reversing them. Its weights run from $-a$ through $a$ or $-b$ through $b$ in steps of two. For completeness the quaternion map has full Lie algebra by injectivity on the six infinitesimal generators and hence is onto the connected group. The weight count follows by averaging a Hermitian metric and using the two commuting $\mathfrak{sl}_2$ ladders. From a highest weight $a$ the relation $EF^k v=k(a-k+1)F^{k-1}v$ gives $a+1$ vectors, and the central sign acts by $(-1)^a$.

The physical tensor law supplies the usual traceless symmetric tensor $[2,2]$ of dimension nine. Its map is nonzero by the mixed pair comparison, and hence injective by irreducibility. Equivalently the four-vector is $[1,1]$, whose symmetric square is $[2,2]$ plus the trace. There are at least two independent trivial lines, the unit and the stress trace. The latter is independent of the unit by the nonzero centered trace law. These two lines are fixed by the connected rotations. For the unit, covariance and deletion of its slot imply that its rotated difference has all separated correlations zero. The detecting probes of Proposition 6 force this difference to be zero.

At most eleven dimensions remain. An eighth harmonic in the endomorphism action requires some highest weight at least four in each factor, since the endomorphism weights are differences. One common summand cannot supply both, as it would have dimension at least 25. Each of the two required summands costs at least five dimensions. Within the available eleven and with the parity constraint the only possibility is $[4,0]$ and $[0,4]$, leaving one scalar. Thus the connected representation is

```math
V_4\simeq 3[0,0]\oplus[2,2]\oplus[4,0]\oplus[0,4].
```

Restricting to the diagonal spatial rotations gives spin two from each five-dimensional summand and spins zero, one and two from $[2,2]$. These last are the trace, antisymmetric and traceless symmetric parts of a product of two spatial vectors. Only the mixed components carry the spatial vector.

### 6.3. A barrier for exact local splitting

Let $P$ be a Borel spectral projection of $H$. Suppose the three vectors $P e^{-tH}J_i(0)\Omega$ are the one-insertion vectors of **fixed registered labels** $v_i$ for all $t>0$. Each such vector has norm at most $O(t^{-4})$ by (8). Proposition 6 forces the labels into $V_4$ and makes the map from labels to their family of one-insertion vectors injective.

The $v_i$ form a vector under the Euclidean spatial rotation action. Here is an argument that avoids assuming that an unspecified moving frame intertwines rotations. Fix $t>0$ and approximate $P$ on the three padded vectors by the same polynomials in $e^{-H}$, in a fixed time unit. This is possible by continuous approximation in $L^2$ of the sum of their three finite spectral measures pushed to $[0,1]$, then polynomial approximation. In any correlation against a word of strictly negative ordered times, the right side of this approximation is a linear combination of ordinary $J_i$ insertions at times $t+n$. Spatially rotate the entire configuration and labels. The polynomial approximations converge against the rotated negative-time word too, because it has finite reflected norm. Covariance thus gives equality of every such pairing for the rotated $v_i$ and the corresponding vector combination of the $v_j$. The detecting probes of Proposition 6, applied at each sufficiently small $t$, prove equality of the labels. By Proposition 7 the vector is a scalar multiple of $J_i$, and $P^2=P$ forces the scalar to be zero or one.

In particular, if the vacuum is gapless under the hypotheses of Theorem 1, then for **every** finite $b>0$ the projection $\mathbf1_{(0,b)}(H)$ on the mixed stress vectors cannot be represented by registered local fields. The low part is nonzero, as otherwise the compact test would tend to zero. The high part is nonzero by the ultraviolet divergence in (8) with its positive leading coefficient. At a fixed positive padding $t$ the least squared error for Euclidean spatial-vector approximants of ultraviolet degree at most four is exactly $uv/(u+v)$ per component, where $u,v$ are the squared norms of the two parts. This is the orthogonal projection error onto a single line. Propositions 6 and 7 also exclude separately registered additive momentum densities that transform as spatial vectors in the same Euclidean action and create two orthogonal nonzero sets of vacuum vectors. Such a splitting would force two independent copies of that vector representation.

Even without registration there is a quantitative restriction on a **decoupled** model. Suppose the total mixed density is an orthogonal sum on the vacuum of local translation densities of independent nontrivial factors, each satisfying §1. For every finite set of $n$ such factors choose $\ell$ so small that all their finite thresholds lie below $1/\ell$. Orthogonality of their reflected insertions gives $Q_{\rm total}(\ell)\ge n\eta$. On the other hand (8) and the triangle inequality, now for every summand of the source, give

```math
n\eta\le\limsup_{\ell\downarrow0} Q_{\rm total}(\ell)
\le \frac{2\dim\mathfrak g}{\pi^4}\left(\sum_{j\ge0} b_j2^{4j}\right)^2.
```

Thus an infinite tower of orthogonal translation sectors cannot exploit the mechanism in §5 while retaining the Wilson ultraviolet normalization. A single sector with collective fluctuations extending to zero energy remains possible under this argument. Neither the projector-locality hypothesis nor the strict bound (10) follows from these restrictions.

## 7. Spectral laws for every finite degree of the November hierarchy

This section uses the **unmarked** part of the same [all-radii Maxwell comparison](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ShortDistance.lean#L80-L108). The supplied slots are in a moving, potentially ill-conditioned frame. The argument extracts high-energy asymptotics for a fixed physical field without using the leading trace coefficient or a one-component stress test.

For a physical label $v$ write $d\nu_v(E,\mathbf p)$ for its positive joint vacuum measure and

```math
G_v(t)=N_v(t)^2=\int e^{-2tE}\,d\nu_v .
```

The factor of two is the distance between the two insertions. For the energy marginal use the same letter without a momentum argument.

**Theorem 8.** With the hypotheses of Proposition 6, each nonzero fixed registered label of minimal degree $d>0$ satisfies

```math
\lim_{t\downarrow0}\frac{G_v(\lambda t)}{G_v(t)}
=\lambda^{-2d}\qquad(\lambda>0)
\tag{16}
```

locally uniformly in $\lambda$. Equivalently the residual factor $t^{2d}G_v(t)$ is slowly varying at zero. The probability distribution of $tE$ under $e^{-2tE}d\nu_v/G_v(t)$ tends to the gamma law of shape $2d$ and rate two. For centered labels in $V_4$ this last assertion holds even for arbitrary choices of nonzero labels depending on $t$.

**Theorem 9.** For any given finite grade $D$ and any nonempty open subset $U$ of the strict forward cone $E>|\mathbf p|$, there are $c>0$ and $t_*>0$ such that, for $0<t<t_*$ and **all** centered $v\in V_D$,

```math
\int_{\{(tE,t\mathbf p)\in U\}} e^{-2tE}d\nu_v\ \ge\ c G_v(t).
\tag{17}
```

The set $U$ and degree $D$ are held fixed. The constants can depend on them and on the group. For a scalar of definite degree the high-energy invariant-mass counting law is given in §7.4.

### 7.1. Free positivity and directional support

The free reference space $F_D$ has a basis of homogeneous polynomials of weights $0\le d_i\le D$. The weight counts two for a curvature plus one for every derivative. The free bilinear matrix $B_0^\lambda$ for the two positions at distance $2\lambda$ on the time axis has entries

```math
(B_0^\lambda)_{ij}=\lambda^{-d_i-d_j}(B_0^1)_{ij}.
```

The matrix $B_0^1$ is nonsingular. One direct verification uses the Fourier kernel of the free curvature at positive temporal separation. With $k=|\mathbf k|$, the shell measure is $d^3\mathbf k/((2\pi)^3 2k)$. For a transverse orthonormal polarization basis $\varepsilon$ the amplitudes of the spatial and time-space components at positive time are

```math
i(k_i\varepsilon_j-k_j\varepsilon_i),\qquad -k\varepsilon_i ,
```

respectively. The time padding multiplies by $e^{-k}$ and every further derivative contributes a component of $(-k,i\mathbf k)$, with the jet factorial as in the reference. Summing products with the conjugated amplitudes uses the projector $I-\widehat{\mathbf k}\widehat{\mathbf k}^{\mathsf T}$. This gives the reflected double curl of the Euclidean Green kernel in [FreeFields.lean](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FreeFields.lean#L53-L104). Wick pairing gives the symmetric Fock norms, with time reflection and conjugation on the other slot. A zero one-field vector would have zero correlations with every opposite ordered word by positivity. The detecting argument of Proposition 6 applied in the reference implies that the field is zero. This proves positivity of the reflected Gram and invertibility of the bilinear matrix, since the free adjoint is an invertible antilinear map.

For a nonconstant polynomial, there must be a nonzero creation amplitude of order at least two. The term of order one cannot be color-invariant for a group with simple nonabelian Lie algebra. At any fixed order $j\ge2$, after summing polarizations its squared amplitude is a real analytic function on $(\mathbb R^3\setminus\{0\})^j$ using the transverse projectors. If nonzero, it cannot vanish throughout any open set there. The map taking the $j$ momenta to the total of their forward null four-momenta has every strictly timelike vector in its image. At rest take two opposite nonzero momenta, split one of them into collinear positive parts if $j>2$, then apply a boost. Thus the inverse image of $U$ contains a nonempty open set. A nonconstant reference field has positive mass in $U$ under the heat-weighted joint spectral measure. This is stronger than a statement about a single mass shell, and requires integrating over an open set.

### 7.2. Cancel the unknown adjoint before taking limits

At scale $t$ use the frame $L_{t,D}$ on both slots, even when the actual separation is $2\lambda t$. Denote the resulting bilinear pair matrix by $B_t^\lambda$. Denote the positive Hermitian matrix with the adjoint on the first slot by $G_t^\lambda$. There is one invertible matrix $C_t$ such that

```math
G_t^\lambda=C_t B_t^\lambda,\qquad
(G_t^1)^{-1}G_t^\lambda=(B_t^1)^{-1}B_t^\lambda .
\tag{18}
```

The entries of $C_t$ describe the antilinear adjoint on the chosen basis, transposed for the first slot. They need have no limit. All the $B_t^\lambda$ converge to $B_0^\lambda$ locally uniformly in $\lambda>0$ by the unmarked comparison on the finite basis. Thus $G_t^1$ is positive definite for all small $t$. In particular, whenever $\sum_j c_j B_0^{\lambda_j}=0$ for a finite real list,

```math
\sup_{0\ne v\in V_D}
\frac{|\sum_j c_j G_v(\lambda_j t)|}{G_v(t)}
\longrightarrow0.
\tag{19}
```

Indeed the relative matrix on the right side of (18), summed with those coefficients, tends to zero in fixed coordinates. On the left it is self-adjoint in the $G_t^1$ metric. The absolute Rayleigh quotient is bounded by the largest absolute eigenvalue, which is at most the norm in fixed coordinates. This avoids a uniform condition-number assumption. The same argument works uniformly for continuously varying coefficients and lengths in compact sets with a fixed number of terms.

For (17), in place of $G_t^\lambda$ use the Gram form of the heat vectors with the multiplier $f(tH,t\mathbf P)$ between them. For $f(E,\mathbf p)=e^{-uE+i x\cdot\mathbf p}$, $u>0$, (18) still holds with separation $(2+u)t$ and a spatial shift $t x$, up to the consistent Fourier sign. The multiplier 1 is allowed too. These functions and constants form, under finite linear combinations, a conjugation-closed algebra separating points on the one-point compactification of the closed forward cone. For real linear combinations of their real and imaginary parts the ordered eigenvalues of the relative forms converge to those in the Maxwell reference by (18). For every real continuous $f$ on this compactification, uniform approximation extends the eigenvalue convergence. The min-max bound on the eigenvalue error is $\|f-\widetilde f\|_\infty$ since each form is a compression of a spectral multiplier in its own positive metric.

Choose $0\le f\le1$ smooth, of compact support inside $U$, positive on some nonempty open set. The reference kernel of the positive compressed form is exactly the constant line by §7.1. The physical unit vector is also in the kernel. The second smallest eigenvalue therefore stays bounded below by a positive number for small $t$ if there are nonconstant entries. Centered vectors are orthogonal to the unit for the physical Gram metric. This proves (17). In degree four the reference time-only relative matrix has eigenvalue one on the constant and $\lambda^{-8}$ on its complementary space, since there are no free weights strictly between zero and four. The physical constant is an exact eigenvector of eigenvalue one. Eigenvalue convergence therefore gives (16) for arbitrary centered nonzero labels in this space, uniformly in the label.

### 7.3. A recurrence selecting the physical degree

For the general case take $D=d$ minimal for the fixed $v$. In (19) choose $\lambda_j=2^{-j}$ and the coefficients of

```math
p(X)=\prod_{k=0}^{2d}(X-2^k)=\sum_{j=0}^{2d+1}c_j X^j.
```

Every free entry is killed because its two weights sum to an integer between zero and $2d$. For $z_n=G_v(2^{-n})$ in reference units, this gives

```math
\sum_{j=0}^{2d+1}c_j z_{n+j}=o(z_n),\qquad
\lim_{n\to\infty}\frac{\log z_n}{n}=2d\log 2
\tag{20}
```

by Proposition 6. For completeness, the second assertion alone would not force a ratio limit.

The vector $(z_n,\ldots,z_{n+2d})$ evolves by the companion matrix of $p$ plus an error of norm $o(z_n)$. Diagonalize this fixed matrix using eigenvectors $(1,\lambda,\ldots,\lambda^{2d})$ at its distinct positive roots. In the new coordinates write $(u_n,w_n)$ for the top coordinate and the lower coordinates. The error is $o(|u_n|+\|w_n\|)$. For each $\varepsilon>0$, the cone $\|w_n\|\le\varepsilon|u_n|$ is forward invariant for all sufficiently large $n$ since the largest other diagonal entry is half the top one. The sequence must enter this cone. Otherwise its norm is bounded by a fixed multiple of $\|w_n\|$ and the latter grows at most by a factor $2^{2d-1}+o(1)$ per step, contradicting (20). Since $\varepsilon$ is arbitrary, $\|w_n\|=o(|u_n|)$ and $z_{n+1}/z_n\to 2^{2d}$.

For every $\lambda$ in a compact subinterval of $(0,\infty)$ interpolate the function of $\lambda^{-1}$ given by any entry of $B_0^\lambda$ at the $2d+1$ nodes $1,2,\ldots,2^{2d}$ in geometric progression with ratio two. The Lagrange coefficients are bounded uniformly on that compact set. Apply (19) to the interpolation identity. Along $t=2^{-n}$ the relative moments at the nodes tend to their powers of degree $2d$, so polynomial interpolation gives (16) uniformly for $\lambda$ in this compact set. Write arbitrary small $t$ as $\theta 2^{-n}$ with $1/2\le\theta\le1$ and take the quotient of the two interpolated limits at $\lambda\theta$ and $\theta$. This proves (16) at all radii.

Under the heat-weighted probability the Laplace transform at $s\ge0$ tends to $(1+s/2)^{-2d}$ by taking $\lambda=1+s/2$. This is the gamma law stated in Theorem 8. To see convergence without invoking a moment determinacy assumption, push the probabilities forward by $x\mapsto e^{-x}$ and approximate continuous functions on $[0,1]$ by polynomials. The limiting pushforward has no mass at zero. It follows in particular that

```math
\nu_v([0,R])\ \sim\ \frac{2^{2d}}{\Gamma(2d+1)} G_v(1/R).
\tag{21}
```

Indeed multiply the rescaled probability by $e^{2x}$ on $0\le x\le1$ and use that the limiting law has no atom at the endpoint.

### 7.4. Scalar invariant masses

For a centered Lorentz scalar use the Källén–Lehmann measure $d\rho(\sigma)$ in **squared** mass with shell normalization $d^3p/((2\pi)^3\,2E)$. Its energy density is

```math
g(E)=\frac1{4\pi^2}\int_{[0,E^2]}\sqrt{E^2-\sigma}\,d\rho(\sigma).
```

This is nondecreasing. Apply the bounds on its derivative-of-an-integral given by the left and right difference quotients of (21) at $R,(1\pm\epsilon)R$, then let $\epsilon\downarrow0$, to get $g(R)\sim2^{2d}G_v(1/R)/(R\Gamma(2d))$. Write $F(y)=4\pi^2 g(\sqrt y)$. Nonnegative integration gives

```math
\int_0^y (y-z)^{-1/2}F(z)\,dz=\frac{\pi}{2}\int_{[0,y]}(y-\sigma)\,d\rho(\sigma).
```

By (16) and monotonicity, the left side is asymptotic to $\sqrt y F(y)\,\mathrm B(d+1/2,1/2)$, by dominated convergence after writing $z=yu$. A second pair of difference quotients for the increasing cumulative measure on the right, and the gamma duplication identity, give

```math
\rho([0,R^2])\ \sim\ \frac{16\pi^2}{\Gamma(d)^2}\,\frac{G_v(1/R)}{R^2}.
\tag{22}
```

For the centered trace of degree four the supplied anomaly coefficient gives $\dim\mathfrak g\,R^6/(192\pi^2\log^2 R)$ in this convention, consistent with the earlier [trace calculation](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/trace-spectrum.tex). Formula (22) also applies to other registered centered scalars, with their own slowly varying factors.

These high-energy laws constrain any proposed blocking procedure that claims to reproduce the full local field algebra. They do not control an interval next to zero in physical units. In particular (17) concerns a **fixed open set after multiplication by $t\downarrow0$**. Sending $t$ to infinity, or letting the set shrink to the light cone with $t$, would change the theorem.

**A differential consequence.** If $v$ is nonconstant of minimal degree $d$ and $p$ a nonzero scalar polynomial of degree $j$ in spacetime derivatives, then $p(\partial)v$ has minimal degree exactly $d+j$. Indeed it has a representative there by the derivative insertion law. Subtract the vacuum scalar from $v$ and choose a bounded open timelike patch where the top homogeneous symbol, evaluated on the continued mass-shell arguments, is bounded away from zero. Such a patch exists since the Wick factors give an invertible complex-linear change of arguments and the real timelike cone has interior. At momenta in that patch divided by $t$, the full multiplier has modulus at least $c t^{-j}$ for small $t$. Apply (17) and (13). A lower-degree representative would contradict the resulting lower exponent. This statement is for scalar polynomials on one label. Tensor contractions between different components can vanish by conservation.

## 8. A separate check of rotations at every grade

One can recover more than the eighth harmonic in (15) using the [Euclidean rotation flux](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/StressTensor.lean#L58-L93). The statement is useful for tracking what the moving frame preserves. If $X_A$ generates a skew rotation matrix $A$ on physical labels, then

```math
L_{r,d}^{-1}X_A L_{r,d}\ \longrightarrow\ X_A^{\rm free}
\quad\text{at every fixed grade }d.
\tag{23}
```

To prove this, choose the finite detecting probes of Proposition 6. Center the distinguished slot at the origin and put a smooth cutoff $\chi$ equal to one near it and zero outside a ball missing all spectators. At radius $r$ use $\chi(y/r)$ and scale all insertion positions by $r$. In the rotation flux the derivative gives $r^{-1}$, the rotation vector gives $r$, and the volume element gives $r^4$. The surviving factor multiplies the stress in precisely the marked-slot prescription of [MaxwellLimit.mixed](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ShortDistance.lean#L80-L108). The support of the derivative of $\chi$ is uniformly separated after this change of variables, so the flux converges uniformly on basis vectors to the free flux. The response functional on the other side of the identity is exactly the detecting family applied in frame coordinates to the left side of (23). Its smallest singular value stays positive.

For clarity the free flux can be calculated without assuming the frame already respects rotations. In the Wick pairing a stress leg contracted at the central slot $x$ has curvature kernel $F_{a l}(y)=\langle F_{a l}(y)F_{ij}(x)\rangle$ in a fixed color. It is closed in $y$, and distributionally

```math
\sum_a\partial_a F_{a l}
=\delta_{lj}\partial_i\delta_x-\delta_{li}\partial_j\delta_x,
```

by $-\Delta(4\pi^2 |y-x|^2)^{-1}=\delta_x$. The other leg contracted with a spectator gives a smooth closed and coclosed two-form $D$ in the ball. The bilinear stress with the sign convention of the free reference is

```math
S_{ab}=-\sum_l(F_{a l}D_{b l}+D_{a l}F_{b l})
+\tfrac12\delta_{ab}\sum_{k,l}F_{k l}D_{k l}.
```

The Bianchi identities give $\partial_a S_{ab}=-(\partial_a F_{a l})D_{b l}$ with repeated indices summed. For $V(y)=A(y-x)$, contraction of $\partial_a V_b$ with $S_{ab}$ is zero by symmetry. Therefore $-\int(\partial_a\chi)V_b S_{ab}$ is

```math
\partial_i(V_bD_{bj})(x)-\partial_j(V_bD_{bi})(x)
=(\mathcal L_VD)_{ij}(x).
```

The right side is the infinitesimal pullback on the two-form indices. For central derivatives first allow the insertion point to vary while the center of $V$ stays fixed, then differentiate. This gives the derivative-index action as well. If both stress legs attach to spectators the flux vanishes by smooth conservation. If both attach to the central slot, the shell flux is independent of shell radius by conservation on the punctured ball, but scales as radius to the power $-4-k$ for $k$ derivatives on the two contractions. Hence it vanishes. This uses only the values off the center in that case. Summing the remaining one-leg terms gives exactly the free infinitesimal rotation on the Wick polynomial. This proves (23).

Since the physical action is a continuous finite-dimensional representation, exponentiation and trace invariance under conjugation now give equality of the characters of physical and free labels on $SO(4)$. Each proper Euclidean rotation is an exponential, by the real orthogonal normal form. Compact-group character orthogonality identifies the representations. In particular the entire connected action on $V_4$ agrees with the counting in Proposition 7. Equation (15) gives an independent calculation using only two-point limits and covariance.

The same calculation with $V(y)=y-x$ gives the free engineering weight in the limiting dilation flux, because the free bilinear stress is traceless. This fact does **not** give a finite-radius dilation symmetry. The difference of the finite-radius fluxes for two cutoffs is the insertion of the trace in the shell with the difference of the cutoffs. The November input controls the shrinking shell. It does not supply control as the shell grows through the infrared.

### 8.1. Orientation, and the absence of a lower-degree mass deformation

The connected action alone counts three scalars at degree at most four. Which of them are invariant under all of $O(4)$? The following three-point check determines the answer without assuming convergence of the reflected moving frame.

Let $P$ be inversion of all three spatial coordinates, keeping Euclidean time fixed. It commutes with the spatial rotations and exchanges the two chiral five-dimensional representations $[4,0]$ and $[0,4]$ by conjugation of $SO(4)$. It fixes the unit and the stress trace. Suppose it acts trivially on all three scalars. Equation (23) implies that the conjugated connected action $D_r$ converges uniformly on the rotation group to the free action $D_0$. Indeed one may take a skew logarithm with norm bounded by a fixed constant for each rotation. Convergence of the generators on a basis gives uniform convergence on that bounded set. Thus

```math
S_r=\int_{SO(4)}D_r(k) D_0(k)^{-1}\,dk
```

is an invertible intertwiner tending to the identity for Haar probability $dk$. Work in the adjusted frame $L_{r,4} S_r$. The separated moments still converge to the free ones by multilinearity and finite-dimensionality.

Write $E_i=F_{0i}$, $B_i=\tfrac12\sum_{j,k}\varepsilon_{ijk}F_{jk}$ and $A_i^\pm=(E_i\pm B_i)/\sqrt2$ in the free reference. Take a real nonzero traceless symmetric spatial matrix $Q$ and set

```math
s_\pm=\sum_i A_i^\pm\cdot A_i^\pm,\quad
w_\pm=\sum_{ij}Q_{ij} A_i^\pm\cdot A_j^\pm,\quad
U_Q=\sum_{ij}Q_{ij} A_i^+\cdot A_j^- .
```

The first two $s$'s are connected-rotation scalars. The $w$'s lie in the two different chiral five-dimensional spaces. $U_Q$ lies in the unique $[2,2]$ and is a multiple of the contraction of the spatial stress with $Q$. The pulled-back inversion in the adjusted frame fixes $U_Q$ and, by the supposition, both $s$'s. It maps $w_+$ to a nonzero multiple of $w_-$ since each chiral space restricts to one irreducible spatial spin two and the inversion intertwines spatial rotations. The multiple may depend on $r$. With all insertions on the time axis at $0,r,2r$, covariance forces the two columns of the matrix of readings

```math
\left(\langle s_\sigma(0) w_\tau(r) U_Q(2r)\rangle_{\rm adjusted}\right)_{\sigma,\tau=\pm}
```

to be proportional, so its determinant vanishes.

In the limiting Wick calculation, the equal-chirality axis contractions vanish. Opposite chiralities have contraction $-\delta_{ij}/(\pi^2 t^4)$ per color at separation $t$. Thus the two diagonal entries vanish, while the two off-diagonals are $-4\dim\mathfrak g\,\operatorname{tr}(Q^2)/(16\pi^6)$ at the reference times $0,1,2$. There are two choices at the scalar and two at the chiral tensor for the lines ending at $U_Q$. This nonzero determinant contradicts the supposition. As $P^2=1$, the third scalar line can therefore be chosen odd.

**Corollary 10.** Within the registered fields, all scalars invariant under the full orthogonal action with vacuum norm $O_\epsilon(t^{-4-\epsilon})$ for every $\epsilon>0$ lie in the span of the unit and the stress trace. Any registered field with vacuum norm $O(t^{-4+\epsilon})$ for some $\epsilon>0$ is constant. The first statement follows from (13) and the preceding computation. The second uses (13) and the fact that the free sectors below weight four contain only the unit. This limits attempts to insert an independent lower-degree local mass term while keeping the same filtration. It says nothing against mass generation through the actual interactions.

## 9. The exact three-time threshold at fixed field degree

Fix $q>0$. In a single phase use vectors prepared by a point insertion $v$ with physical time padding $t/2$, and choose the three-time test parameters

```math
s=t,\qquad h=2qt .
```

Thus the **effective** separations are $2t,2(1+q)t,2(1+2q)t$. The padding is necessary since the unsmeared real-time point need not create a Hilbert vector. For a label space $V_D$ the least $r$ making the matrix nonnegative on all such vectors is

```math
r_{D,t}^{\rm all}(q)=
\sup_{v\in V_D\setminus V_0}
\frac{G_v((1+q)t)-G_v((1+2q)t)}{G_v(t)-G_v((1+q)t)} .
\tag{24}
```

The constant line is annihilated in both differences. The denominators are positive since a nonconstant label cannot create just the vacuum, by (13) and positivity. The form for a linear combination is the diagonal form for the combined label, so (24) tests every matrix on this space.

Write $r_n^J(t,q)$ for the analogous threshold using just polynomials in $H$ of degree through $n$ on the padded $J_1$ insertion. These vectors are accessible through Euclidean time derivatives, up to harmless signs. For $n\ge0$ put

```math
\mathcal R_n(q)=
\max_{0\ne p\in\mathbb C[x],\,\deg p\le n}
\frac{\int_0^\infty x^7 e^{-2x}(1-e^{-2qx})e^{-2qx}|p(x)|^2\,dx}
{\int_0^\infty x^7 e^{-2x}(1-e^{-2qx})|p(x)|^2\,dx}.
\tag{25}
```

**Theorem 11.** For each fixed $D\ge4$ and $n=D-4$,

```math
\lim_{t\downarrow0} r_{D,t}^{\rm all}(q)
=\lim_{t\downarrow0}r_n^J(t,q)=\mathcal R_n(q)<1 .
\tag{26}
```

In the Maxwell reference, the equality with (25) holds for every $t>0$. For the Wilson assertion use the real relative matrix in (18) with coefficients $r,-(1+r),1$ and the indicated three lengths. If the reference form is strictly positive off the unit, its second smallest relative eigenvalue stays positive for small $t$. If the reference form has a negative direction, a negative eigenvalue persists for small $t$. The same reasoning applies to the $J_1$ derivative space, using marked mixed stress moments with the corresponding coordinate derivatives. The limiting Gram on these derivatives is strictly positive because a nonzero polynomial cannot vanish almost everywhere under $x^7 e^{-2x}dx$. The uniformity in phase in the November comparison gives the same short-time conclusion simultaneously over the characters of the one hierarchy. No order of limits involving a growing degree has been interchanged.

*Why the reference maximum is one-dimensional in momentum.* In a free term with $j$ curvature legs, separate the total energy $E=\sum_i|\mathbf k_i|$ from the angular variables and energy fractions $|\mathbf k_i|/E$. The product of shell measures has radial part $E^{2j-1}dE$, since each leg contributes $|\mathbf k_i|\,d|\mathbf k_i|$. The amplitude of a homogeneous label of weight $d$ is of degree $d-j$ in the momenta, since each differentiated curvature contributes one fewer power than its engineering degree. There are $j\ge2$ legs, and $d\ge2j$. For every choice of the other variables the total weighted amplitude squared times the radial measure is therefore

```math
E^7 \left|\sum_{d=2j}^D c_d E^{d-4}\right|^2\,dE .
```

Here coefficients may depend on all the other variables. Orthogonal particle sectors, colors and polarizations are summed after this calculation. Changing the energy variable to $x=tE$ gives the upper bound (25) in each fiber and hence in the sum. Conversely the time derivatives of $J_1$ give **every** such polynomial multiplying its own nonzero radial amplitude. The maximum is attained in the finite-dimensional polynomial space and is strictly below one by strict positivity of the denominator weight on $x>0$.

At $D=4$ this gives

```math
\mathcal R_0(q)=
\frac{(1+q)^{-8}-(1+2q)^{-8}}{1-(1+q)^{-8}},
\qquad \mathcal R_0(1)=\frac{1261}{334611}.
```

Thus even $r=1/100$ works on the entire degree-four family for $q=1$ at sufficiently small $t$ in the Wilson hierarchy, and at every $t$ in gapless Maxwell theory. The associated apparent energy $-\log(r)/(2qt)$ diverges as $t$ shrinks. This is a three-time inequality derived from the supplied ultraviolet dynamics, with insufficient time and field quantifiers for a physical gap.

### 9.1. Finite-degree bounds

For all $n\ge0$,

```math
\tfrac12(1-e^{-2q/(n+1)})\le1-\mathcal R_n(q)
\le \frac{99q}{2n+11}.
\tag{27}
```

Put $w=x^7e^{-2x}$ and $u=1-e^{-2qx}$. Then $1-\mathcal R_n$ minimizes $\int u^2w|p|^2/\int uw|p|^2$. Cauchy–Schwarz bounds this below by $\int uw|p|^2/\int w|p|^2$. For the latter probability a polynomial of degree $n$ puts at most half its mass below $1/(n+1)$. Indeed on that interval

```math
|L_k^{(7)}(2x)|\le {k+7\choose7}e^{kx/4},\quad 0\le k\le n .
```

Use the [Laguerre series](https://dlmf.nist.gov/18.5#E12), bounding each falling-to-rising factorial ratio of order $j$ by $(k/8)^j$. By [orthogonality](https://dlmf.nist.gov/18.3#T1) the squared norms in weight $w$ equal $2^{-8}7!{k+7\choose7}$. Expand $p$ in this basis and apply Cauchy–Schwarz. The probability is at most $e^{1/2}2^8{n+8\choose8}/(8!(n+1)^8)<1/2$. This proves the lower bound.

For the upper bound take $p=\sum_{j=0}^n(n+1-j)L_j^{(8)}(2x)$. Since $u\le 2qx$ and $u/x$ is decreasing, the mean of $u$ under $uw|p|^2$ is at most $2q$ times the mean of $x$ under $xw|p|^2$. The comparison follows by integrating the product of the differences of $x$ and $u/x$ over two independent copies. The [Laguerre three-term recurrence](https://dlmf.nist.gov/18.9#T1) makes twice this last mean equal to

```math
\frac{\sum_{j=0}^n (j+9){j+8\choose8}}
{\sum_{j=0}^n(n+1-j)^2{j+8\choose8}}
=\frac{9{n+10\choose10}}{{n+11\choose11}+{n+10\choose11}}
=\frac{99}{2n+11}.
```

Here the recurrence for $2x$ gives the numerator as the sum of squared differences of consecutive polynomial coefficients, using zero as the next coefficient after $n$. This proves (27).

## 10. The physical crossover when derivative order grows

For the following result use the ordinary positive-energy disintegration of the symmetric conserved stress of the same phase. Let $g(E)dE$ be the energy marginal of the $J_1$ measure. Write

```math
\omega(E)=g(E)/E^7,\quad
m_J=\inf\operatorname{supp}(g(E)dE),\quad
B_n(t,q)=\frac{1-r_n^J(t,q)}{2qt} .
```

The one-component expectation vanishes, so there is no vacuum atom here. In this section $\omega(E)$ denotes a function of energy, distinct from the vacuum functional used in §3.

### 10.1. The actual weight

Use rest-frame spin-two and scalar stress measures $d\rho_2,d\rho_0$ multiplying the orthogonal projectors on the traceless and trace parts of spatial symmetric tensors in the Frobenius norm. For $\sigma>0$ the shell measure is $d^3p/((2\pi)^3 2E)$, $E^2=|\mathbf p|^2+\sigma$. Then

```math
g(E)=c_{\rm null}E^5+\frac{1}{12\pi^2}
\int_{(0,E^2)} (E^2-\sigma)^{3/2}
\left[\frac{d\rho_2}{\sigma}
+\frac{E^2}{3\sigma^2}(d\rho_0+2d\rho_2)\right].
\tag{28}
```

To see this, boost a rest-frame spatial matrix along the third axis. The two transverse mixed components are $|\mathbf p|/\sqrt\sigma$ times the respective $31,32$ entries, up to sign, and the third is $E|\mathbf p|/\sigma$ times the $33$ entry. The transverse squared projector weights sum to one for spin two and vanish for the scalar. The diagonal weights are $2/3,1/3$. The radial shell weight is $|\mathbf p|dE/(4\pi^2)$. Average the component sum over three directions. On the punctured null cone positivity and covariance give a nonnegative multiple of the polarization $p_\mu p_\nu$ squared. Indeed the little group acts by isometries in the positive range of its covariance. Its unipotent null rotations therefore act trivially there. In a null frame the fixed symmetric tensors are spanned by the metric and $p_\mu p_\nu$, with the metric removed by conservation. The null contribution to the mixed marginal is then $c_{\rm null}E^5$ with $c_{\rm null}\ge0$.

In particular $g(E)/E^5$ is nondecreasing. The relevant kernels as functions of $z=\sigma/E^2$ are $(1-z)^{3/2}(z+2/3)$ and $(1-z)^{3/2}/3$, both nonincreasing on $[0,1]$. The monotone-density argument of §7.4 and (8) now give

```math
0\le\omega(E)\le C(1+E^{-2}),\qquad
\lim_{E\to\infty}\omega(E)=\frac{2\dim\mathfrak g}{7!\pi^4}>0 .
\tag{29}
```

The first bound uses fixed physical units. The only structural features of the weight needed for the crossover below are (29) and its definition as a spectral density.

### 10.2. An auxiliary Dirichlet problem

In $\mathbb R^{18}$ write $E=|\xi|^2$. Use the unitary Fourier transform with phase $-ik\cdot\xi$. For $R>0$ let

```math
\Lambda(R)=\inf_F
\frac{\int_{\mathbb R^{18}} |\xi|^2 \omega(|\xi|^2)|F(\xi)|^2\,d\xi}
{\int_{\mathbb R^{18}} \omega(|\xi|^2)|F(\xi)|^2\,d\xi},
\qquad 0\ne\widehat F\in H^1_0(B_{\sqrt{8R}}),\quad F\ \text{radial}.
\tag{30}
```

The notation on the right means a square-integrable radial Fourier transform with square-integrable first derivatives and zero boundary values, extended by zero outside the ball. The denominator is positive for nonzero $F$ by (29) and analyticity of a function with compact Fourier support. The length $R$ has units of inverse energy. The auxiliary variable $\xi$ has units of the square root of energy, so the quotient is an energy.

**Theorem 12.** Fix $q>0$, let $n\to\infty$ and $t\downarrow0$, and let $j_{8,1}$ be the first positive zero of the ordinary Bessel function $J_8$. Then

```math
\begin{array}{lll}
 nt\to0 &\Longrightarrow& nt\,B_n(t,q)\longrightarrow j_{8,1}^2/8,\\
 nt\to R\in(0,\infty) &\Longrightarrow& B_n(t,q)\longrightarrow\Lambda(R),\\
 nt\to\infty &\Longrightarrow& B_n(t,q)\longrightarrow m_J .
\end{array}
\tag{31}
```

In the first case $n(1-r_n^J)\to q j_{8,1}^2/4$. This holds also for $\mathcal R_n$ since the Maxwell weight is constant. In the second case $R\mapsto\Lambda(R)$ is nonincreasing with limit $m_J$ as $R\to\infty$. The edge $m_J$ refers to a single channel. Under §1 its strict positivity implies a physical gap by Theorem 1, without identifying its numerical value with $m$.

*The oscillator identity.* Put $\chi_t(E)=(1-e^{-2qtE})/(2qtE)$ with value one at zero. Since the radial volume is proportional to $E^8 dE$, the exact quotient $B_n(t,q)$ is the infimum of

```math
\frac{\int E\chi_t(E)^2\omega(E)|F(\xi)|^2\,d\xi}
{\int \chi_t(E)\omega(E)|F(\xi)|^2\,d\xi}
\tag{32}
```

over $F=e^{-tE}p(E)$ with $\deg p\le n$. This space equals the radial spectral subspace of

```math
A_t=-\Delta_\xi+4t^2|\xi|^2,\qquad
A_t\le8nt+36t .
```

Indeed the radial polynomials $e^{-tE}L_k^{(8)}(2tE)$ are orthogonal with this volume and have eigenvalues $8kt+36t$ by the [Laguerre equation](https://dlmf.nist.gov/18.8#T1). They are complete since a function orthogonal to all polynomial multiples of $e^{-tE}$ has a Laplace transform with every derivative zero at $t$ and hence vanishes. This explains why dimension 18 enters the test even though spacetime has dimension four.

*Convergence at a finite cutoff.* Suppose the oscillator cutoff tends to $a\in(0,\infty)$. The following proof works as well if $\omega$ is replaced by weights $\omega_t$ bounded as in (29) uniformly, bounded below by a common positive constant for $E$ above a common threshold, and converging pointwise for $E>0$ to a weight with the same bounds. Denote the limiting weight by $\omega_*$. The spectral projections converge strongly to the cut $-\Delta\le a$. To check that claim, Duhamel's formula on Schwartz vectors gives convergence of the unitary groups for every fixed time, since the perturbation is $4t^2|\xi|^2$ and the free evolution preserves Schwartz space. Density extends this to all vectors. Fourier inversion gives strong convergence for smooth compact functions of the operators. Approximate the interval indicator from above and below using that the free Laplacian has no atom at $a$ or zero. This gives convergence of diagonal elements and then strong convergence of the projections by polarization and their squared-norm identity.

For the upper bound first take $F$ with smooth radial Fourier transform compactly supported in the **open** limiting ball. Choose a smooth compact spectral multiplier $\phi$ equal to one on the support in squared frequency and zero from some point below $a$. Then $F_t=\phi(A_t)F$ belongs to the trial space eventually and tends to $F$ even in the norm $\|(1+|\xi|)\cdot\|_2$. Indeed for Schwartz $\psi$,

```math
\|\xi_j e^{iu A_t}\psi\|_2
\le \|\xi_j\psi\|_2+2|u|\|A_t^{1/2}\psi\|_2
```

by the commutator $[\xi_j,A_t]=2\partial_j$ and the energy form. This formula can first be applied on finite Hermite sums and extended to Schwartz data. Apply it to Duhamel's integral with input $|\xi|^2e^{ivA_0}F$, $A_0=-\Delta$. The weighted error is at most $t^2$ times a fixed polynomial in $|u|$ because the free Schwartz seminorms grow at most polynomially. Fourier integration against $\widehat\phi$ proves the assertion. On compact sets the convergence is uniform. Indeed the bounded spectral cutoff controls $\|A_t^kF_t\|_2$ for each $k$, and interior Sobolev estimates on nested fixed balls give uniform bounds of every order since the potential and all its derivatives there are uniformly bounded. Sobolev compactness and the unique $L^2$ limit give the claim. These facts imply convergence of both integrals in (32), using local integrability at zero and the weighted norm at infinity. Approximation in $H^1_0$ by smooth compact radial Fourier data gives the upper bound in (30). Such approximation gives uniform convergence of inverse transforms by the common compact Fourier support.

For the lower bound choose near minimizers with denominator one and bounded numerator. Their $L^2$ norms stay bounded. Otherwise divide by their norms, obtaining norm-one $Y_t$ with numerator tending to zero. On the cut,

```math
\int E|Y_t|^2d\xi\le C_a t^{-2}.
```

For fixed sufficiently large $b$ and any fixed $K>b$, on $b\le E\le K/t^2$ the weight $E\chi_t(E)^2\omega_t(E)$ is bounded below by a positive number depending on $b,K,q$. Use $\chi_t(E)\ge(1+2qtE)^{-1}$ and minimize the resulting expression at the endpoints. Above $K/t^2$ the unweighted mass is at most $C_a/K$ by the last display. Local compactness as above gives a subsequential limit supported in $E\le b$ and of norm one by taking $K$ arbitrarily large. By strong convergence of the projections this weak limit is also supported in a compact Fourier ball. A nonzero function cannot have both compact supports, a contradiction.

Return to the original near minimizers and take a weak, locally uniform limit $F$. It has the required Fourier support. The denominator outside $E>B$ is at most the numerator divided by $B\chi_t(B)$ by monotonicity of $E\chi_t(E)$. For each fixed $B$, this divisor tends to $B$. On the remaining compact ball use local uniform convergence and the common integrable bound. Thus the limiting denominator equals one. Fatou gives the lower bound on the numerator. Its finiteness and (29) give $|\xi|F\in L^2$, so the Fourier transform belongs to $H^1$ and has zero trace at the boundary of its support ball, as required. This proves the middle assertion.

*The two ends of the crossover.* If $nt\to0$, change variables to $\zeta=\sqrt{nt}\,\xi$. The quotient $nt B_n$ has parameter $1/n$ in (32), cutoff $8+36/n$ and weight $\omega(|\zeta|^2/(nt))$. The weight tends to the positive constant in (29) and satisfies the preceding common bounds. The limit of (30) is now the first radial Dirichlet eigenvalue of $-\Delta$ in the ball of radius $\sqrt8$, by Plancherel. Its regular radial eigenfunctions are proportional to $r^{-8}J_8(\sqrt\lambda r)$, by the [Bessel equation](https://dlmf.nist.gov/10.2#E1), giving the stated [first-zero value](https://dlmf.nist.gov/10.21#i).

If $nt\to\infty$, (32) is at least $m_J\chi_t(m_J)$ by monotonicity, interpreted as zero if the edge is zero. Every trial of fixed compact smooth Fourier support is recovered by the upper-bound construction since the cutoff eventually exceeds its support in squared frequency. The infimum over the union of these trials equals $m_J$. Indeed one may first take a smooth radial trial supported at positive energies in a neighborhood of the edge carrying nonzero $\omega$ measure and then truncate its Fourier transform smoothly at growing radii. Schwartz convergence gives convergence in both weighted norms. This proves the last assertion and also the large-$R$ limit of (30).

## 11. A sharp long-distance test and a three-term recurrence

Under the assumptions of §1 let $d\nu$ be the energy measure of the mixed density. For any fixed energy unit $b>0$,

```math
m=0\quad\Longrightarrow\quad
\int_{(0,b)} E^{-8}\,d\nu(E)=\infty .
\tag{33}
```

Indeed otherwise take a polynomially decreasing majorant for the squared multiplier in §1. For small $E$ its product with $\ell^8$ is bounded by $C E^{-8}$. Above $b$ use an arbitrarily high inverse power with a fixed reference length and polynomial growth. Dominated convergence gives $Q(\ell)\to0$ and contradicts Theorem 1. A gapped theory has a finite integral. This argument uses neither a spectral atom nor a regular density near zero.

**Theorem 13.** If $m=0$, then for each fixed $n$ and $q>0$,

```math
\limsup_{t\to\infty} r_n^J(t,q)\ \ge\ \mathcal R_n(q),\qquad
\liminf_{R\to\infty} R\,\Lambda(R)\ \le\ j_{8,1}^2/8 .
\tag{34}
```

Both bounds are sharp in free Maxwell theory. The second assumes (28)–(29). With a gap the two quantities on the left become zero and infinity respectively.

*A sign-change argument.* If a continuous rapidly decreasing $K(z)$ on $z\ge0$ is nonpositive up to some $z_*>0$, nonnegative thereafter and $\int_0^\infty z^7K(z)\,dz<0$, then

```math
\int K(tE)\,d\nu(E)\ge0\quad\text{for all }t\ge t_0>0
```

contradicts (33). Integrate with weight $t^7$ from $t_0$ to $T$. The resulting inner factor at energy $E$ is $E^{-8}\int_{t_0E}^{TE}z^7K(z)\,dz$. For $E$ small and $TE\le z_*$ this is nonpositive. For $E$ small and $TE\ge z_*$ it is at most a fixed negative multiple of $E^{-8}$, by the strict negative total and the sign on the omitted upper tail. Their integral tends to minus infinity by (33). The contribution of energies bounded away from zero stays bounded by rapid decay and polynomial growth.

For the first bound in (34), a strict failure gives a number $r<\mathcal R_n(q)$ eventually bounding the observed threshold above. Use a maximizing polynomial in (25) and take

```math
K(z)=e^{-2z}(1-e^{-2qz})(r-e^{-2qz})|p(z)|^2 .
```

It has the required sign and strictly negative weighted integral. For the second bound, a strict failure gives $\lambda>j_{8,1}^2/8$ eventually below $R\Lambda(R)$. Choose a radial $F(\xi)=f(|\xi|^2)$ with smooth Fourier support inside $B_{\sqrt8}$ whose unweighted Dirichlet quotient is below $\lambda$. In (30) use $F(\sqrt R\,\xi)$. This gives nonnegativity with $K(z)=z(z-\lambda)|f(z)|^2$, again a contradiction. In the gapped case use $r_n^J(t,q)\le e^{-2qtm}$ and $\Lambda(R)\ge m$.

**A local recurrence.** Put $\varphi=(1+\sqrt5)/2$, so $1+\varphi=\varphi^2$ and $1+2\varphi=\varphi^3$. For any starting physical time $T>0$ let $G_k=\int e^{-T\varphi^k E}d\nu(E)$ and $D_k=G_k-G_{k+1}$. Each arithmetic triple in the question with first effective separation $T\varphi^k$ and step $\varphi T\varphi^k$ uses precisely $G_k,G_{k+2},G_{k+3}$. Its scalar inequality becomes

```math
D_{k+2}\le r(D_k+D_{k+1}).
\tag{35}
```

If (35) holds eventually with some fixed

```math
0<r<r_*=\frac{\varphi^{-16}}{1+\varphi^{-8}},
```

then $m>0$. Indeed the positive root $\alpha$ of $\alpha^2=r(1+\alpha)$ is below $\varphi^{-8}$. Induction bounds $D_k\le C\alpha^k$ and summing the tail gives the same bound for $G_k$ since the vacuum term vanishes. Monotonicity between these times yields decay strictly faster than $t^{-8}$ by a fixed power, contradicting (33) by the Laplace integral. In Maxwell theory $G_k$ is proportional to $\varphi^{-8k}$ and (35) is equality at $r_*$. A positive physical gap implies (35) for any fixed $r>0$ at sufficiently large $k$.

The recurrence also admits nonuniform errors. With $D_{k+2}\le r_k(D_k+D_{k+1})+e_k$ and $r_k,e_k\ge0$, set $Y_k=\varphi^{8k}D_k$, $Z_k=\max(Y_k,Y_{k+1})$. Then

```math
\varphi^{8(k+2)}D_{k+2}\le (r_k/r_*) Z_k+\varphi^{8(k+2)}e_k.
```

For example, successive disjoint blocks of three ratios $r_k/r_*$ bounded componentwise by $(2,1/8,1/8)$ contract $Z$ by at least a factor four over each block in the absence of errors. The new three values of $Y$ cost at most $2Z_k,Z_k/4,Z_k/4$. A summable sequence of scaled errors therefore gives $\sum_k Z_k<\infty$ by geometric summation. Summability of $Z_k$ gives summability of $\varphi^{8k}G_k$ by interchanging the nonnegative sums of differences. This controls $\int_T^\infty t^7 G(t)\,dt$ for the axis pair $G(t)=\int e^{-tE}d\nu(E)$, and hence the integral at zero in (33).

### 11.1. Integer triples and a vanishing improvement

The following test requires no uniform margin in the scalar three-time inequality. It uses one physical unit $T>0$ for all observations. Set

```math
c_*=\frac{1261}{334611},\qquad
a_n=\frac{G(2nT)-G(3nT)}{G(nT)-G(2nT)} .
```

The denominator is positive for a nonzero mixed density with vacuum mean zero. Only ordinary axis pairs are needed. Equivalently use one fixed vector with padding $T/4$, starting time $s_n=nT-T/2$ and step $h_n=nT$.

**Theorem 14.** Under §1, suppose $a_n\le c_*$ for all sufficiently large integers $n$. Then either $m>0$, or both

```math
\lim_{t\to\infty} t^8 G(t)=L>0,\qquad
\sum_{n\ {\rm large}}\frac{c_*-a_n}{n}<\infty .
\tag{36}
```

Thus $a_n\le c_*-c/\log n$ eventually for any $c>0$ forces $m>0$. It also suffices to have smaller nonnegative deficits with divergent weighted sum. If $m>0$, then $a_n\le e^{-mnT}$ and the weighted sum diverges. Free Maxwell theory has $a_n=c_*$ exactly.

*Step 1. A bound despite integer rounding.* Set $F(y)=(yT)^8G(yT)$, $p=1261/1312$, $p'=1-p=51/1312$. The assumption is exactly

```math
F(2n)\le p F(n)+p'F(3n)
```

at the large integers. By monotonicity of the positive Laplace transform, for $2n\le y<2n+2$ this gives

```math
F(y)\le(y/(2n))^8[pF(n)+p'F(3n)] .
```

The function $y^8$ is an exact solution of the equality for every such $y$, since $p+p'3^8=2^8$. The function $1-32/y$ is a strict supersolution for $2n\ge100$. Indeed $(1+2/z)^8\le1+20/z$ for $z\ge100$ and $2p+2p'/3>1.9$. Hence the right side evaluated on this function is at most

```math
(1+20/z)(1-32(2p+2p'/3)/z)<1-32/y,\qquad z=2n.
```

Take an even integer $Y\ge200$ after the initial exceptions and choose $C$ large enough to dominate $F$ on $[Y/2,Y]$ by $C(1-32/y)$. For every $\epsilon>0$ compare $F$ with $C(1-32/y)+\epsilon y^8$ on $[Y/2,\infty)$. The ratio tends to zero at infinity by the absence of a vacuum atom. Any maximum above one must occur above $Y$ and violates the strict supersolution inequality, by bounding both successor ratios by the maximum. Send $\epsilon\downarrow0$. This proves boundedness of $F$ on a tail.

*Step 2. A biased walk on logarithmic time.* Put $f(x)=F(e^x)$, $a=\log2$, $b=\log(3/2)$, and

```math
D(x)=p f(x-a)+p' f(x+b)-f(x).
```

On a tail $f$ has bounded derivative. Differentiate the Laplace transform and use $u e^{-u}\le C e^{-u/2}$ to bound the derivative by a constant times $F(e^x)+F(e^x/2)$. Thus $D$ is uniformly Lipschitz there. Since $D(\log(2n))\ge0$, its negative part is $O(e^{-x})$. Now

```math
H(x)=p\int_{x-a}^x f(v)\,dv-p'\int_x^{x+b}f(v)\,dv
\quad\text{satisfies}\quad H'=-D .
```

The function $H$ is bounded, so the positive part of $D$ is integrable too. Uniform continuity gives $D(x)\to0$.

All translates of $f$ along sequences tending to infinity have locally uniformly convergent subsequences, by boundedness and the derivative estimate. Every limit $u$ is bounded and obeys $u(x)=p u(x-a)+p'u(x+b)$ on the real line. Its tempered Fourier transform is supported on the zeros of $1-p e^{-ia\xi}-p'e^{ib\xi}$. Both unit phases must equal one there. The ratio $a/b$ is irrational by unique factorization, so the only zero is zero. A distribution supported at one point is a finite sum of derivatives of a delta. Hence $u$ is a bounded polynomial, necessarily constant. All these constants agree because $H$ has a limit and $pa-p'b>0$. Consequently $f(x)$ converges to a single $L\ge0$.

*Step 3. The two outcomes.* If $L=0$, the scaled axis functions $t^8G(t)$ tend to zero and are bounded on any tail. The compact source norm tends to zero by the same triangle estimate as (9). For the scales $\ell 2^{-n}\ge t_0$ use dominated convergence in $\sum b_n 2^{4n}$ with any fixed $t_0>0$. At smaller scales use $G(z)\le C(1+z^{-2p_0})$ from a polynomial growth bound of sufficiently large order $p_0$, and the fact that $b_n$ decreases faster than every geometric sequence. This tail tends to zero as well. Theorem 1 forces a gap.

If $L>0$, the identity

```math
D(\log(2n))=\frac{(2nT)^8}{1+c_*}
\big(G(nT)-G(2nT)\big)(c_*-a_n)
```

has prefactor tending to $255L/(1+c_*)>0$. Integrability and the Lipschitz estimate on each interval $[\log(2n),\log(2n+2)]$ imply summability of $D(\log(2n))/n$, since the errors in replacing each integral by its left rectangular rule are $O(n^{-2})$. This proves (36).

With (28), the second case also forces $\omega(E)\to L/7!$ at $E\downarrow0$. Apply the probability proof of (21) with heat times tending to infinity instead of zero, then the monotone density bounds. For the next assertion assume also the ultraviolet limit (29), as in the matched Wilson setting. With that limit, (28), the positive infrared limit and continuity, the weight is bounded above and below by positive constants on the entire positive axis. Without (29), a differentiated stress tensor may grow at arbitrarily high energy. Rescaling $\xi$ by $\sqrt R$ in (30) yields $R\Lambda(R)\to j_{8,1}^2/8$ as $R\to\infty$. For the upper estimate use fixed smooth trials. For the lower estimate use boundedness in $H^1_0$ of their normalized Fourier transforms on the fixed ball, strong $L^2$ compactness, bounded weights converging pointwise, and Fatou's lemma on the numerator.

The integer criterion also works on a phase **average** if the hypotheses of §1 hold in every phase, with the mixed axis pair in (8) and the measured mixture law. In Step 3 the zero outcome gives $\int Q(\ell,\chi)\,d\pi(\chi)\to0$ by applying the triangle estimate in the direct-integral norm. Thus almost every phase has a gap since the lower bound (7) holds in every gapless one. For this last inference one may use the measurable set where $\liminf_{k\to\infty}Q(kT,\chi)\ge\eta$, which contains all gapless phases and has measure zero by Fatou. This conclusion alone does not single out a prescribed character of zero probability.

### 11.2. A deliberately gapless tensor that passes the integer test

One might try to use only the short-distance stress pair, its trace anomaly coefficient, conservation, covariance and positivity in Theorem 14. The following example obeys all those tests and violates the charge law. Write $d_G=\dim\mathfrak g$ as a positive normalization parameter. Fix reference mass one for the exponential and logarithms of squared masses.

Take a traceless transverse generalized free symmetric tensor, using the massive spin-two projector on each shell with rest-frame measure

```math
d\rho_2(\sigma)=\frac{d_G}{80\pi^2}\,\sigma^2(1-e^{-\sigma})\,d\sigma .
```

This gives a local positive-metric field. Indeed the polarization is the orthogonal traceless projector at rest, covariantly boosted on the shell. Its components are polynomials in the momenta and $1/\sigma$ of denominator order at most two, by using the metric transverse to the momentum. Thus the indicated density cancels the denominators at zero. Each commutator is a superposition of derivatives of scalar Pauli–Jordan distributions with forward-minus-backward frequency signs. The spectral measure is tempered and the commutator vanishes at spacelike separation. Take its bosonic Fock realization. The positive spectrum reaches zero.

Add the independent local improvement $(\partial_\mu\partial_\nu-\eta_{\mu\nu}\Box)\Phi$ of a generalized free scalar with

```math
d\rho_\Phi(\sigma)=
\frac{d_G}{144\pi^2}\mathbf1_{\{\sigma\ge e\}}\frac{d\sigma}{\log^2\sigma}.
```

The sum is still conserved and has simple vacuum. By (28), the spin-two contribution to $g(E)/E^7$ is

```math
\frac{d_G}{960\pi^4}\int_0^1
(1-z)^{3/2}(z+2/3)(1-e^{-E^2z})\,dz.
```

The two integrals of the polynomial weight, with and without an extra $z$, are $8/63$ and $8/21$ respectively. Thus the contribution tends to $2d_G/(7!\pi^4)$ at high energy and is asymptotic to one third of that constant times $E^2$ at low energy. The improvement contributes nothing below its mass threshold and $O(E^7/\log^2 E)$ to $g$ at high energy. For instance its energy density in the mixed component is $E^2\int_0^{E^2}(E^2-\sigma)^{3/2}d\rho_\Phi/(12\pi^2)$.

The trace measure is $9\sigma^2 d\rho_\Phi$. By the scalar shell formula of §7.4 its high-energy density is asymptotic to $d_G E^7/(1680\pi^4\log^2 E)$, since $\mathrm B(3,3/2)=16/105$. Equivalently split the mass integral at $\sigma=E$, neglect the lower part by a power bound, and rescale the upper part by $E^2$. Laplace transformation by the same split at $E=t^{-1/2}$ gives

```math
t^8G(t)\longrightarrow \frac{2d_G}{\pi^4},\qquad
t^8\log^2(1/t)\,G_{\rm trace}(t)\longrightarrow\frac{3d_G}{\pi^4}
\qquad(t\downarrow0).
```

Yet at long times $G(t)\sim C t^{-10}$ for $C>0$. Therefore $a_n\to(2^{-10}-3^{-10})/(1-2^{-10})<c_*$. Even the strict constant version of the scalar test passes. The failing hypothesis is concrete. The proposed tensor is linear in generalized free fields. Its commutator with itself is a scalar distribution, so integration cannot produce the nonzero derivative of that same operator as a translation charge must. Neither its higher moments nor its field algebra are those of the Wilson construction. This comparison and §5 test different failure modes.

For an actual Wilson proof the missing estimate here is a strict improvement over the free coefficient for the same reconstructed stress at **large** physical times, or an independently proved error budget of the indicated type. Small fixed-degree ultraviolet tests in (26) certify no such improvement. The auxiliary oscillator in (30) reexpresses the spectral weight. Its Dirichlet boundary is not a physical wall imposed on the gauge theory.

## 12. Verification and open challenges

The command `python3 -IB checks/distant.py` runs from the transfer directory. It checks the angular induction constants, the mixed free pair, the eighth harmonic at rational points of the circle, the residual rotation weights, the chiral three-point matrix, exact dyadic annihilation and interpolation identities through degree twelve, a matrix-ratio cancellation with ill-conditioned coordinates, and the single-vacuum numerical example. The infinite statements rest on the proofs.

The same replay encloses (25) by exact rational elimination with Sylvester's criterion, checks 33 radial oscillator polynomial identities at two time scales and encloses the Bessel constant. Sample rounded values follow.

| Maximum field degree $D$ | $\mathcal R_{D-4}(1)$ | $\mathcal R_{D-4}(1/16)$ |
|---|---|---|
| 4 | 0.00376856 | 0.58796295 |
| 5 | 0.01183372 | 0.66782588 |
| 8 | 0.05413679 | 0.77915382 |
| 12 | 0.12676254 | 0.84404774 |
| 20 | 0.26279262 | 0.90058105 |

The bracket $12.22509226<j_{8,1}<12.22509227$ uses the alternating Bessel series with exact rational bounds. To identify the zero, $u(x)=\sqrt x J_8(x)$ satisfies $u''+(1-255/(4x^2))u=0$. It starts positive and increasing and cannot have a zero before $\sqrt{255/4}$. Consecutive zeros have spacing at least $\pi$ by multiplying the equation by $u$, integrating by parts and using the one-dimensional Dirichlet Poincaré inequality. Thus three positive zeros below the bracket's upper endpoint are impossible. The negative upper sign and positive lower sign give the first zero.

Three discriminating challenges follow.

1. Prove (10) for one phase of each of the actual matched Wilson families, retaining either the uniform short-time onset or the ordered sequence of truncations. Merely invoking a positive transfer spectrum or the gamma limit (16) does not supply it.
2. Test whether a proposed block-field projection acts on $J_i$ as an actual spectral projection with a **fixed** registered output. Proposition 7 forbids a nontrivial projection of this kind. Projections that are genuinely nonlocal, or fields of increasing degree with no common bounds, need their own error estimates.
3. In any proposed change of infrared dynamics that preserves the ultraviolet data, verify the field filtration, exact stress Ward laws and the original Wilson measurements. The models of §5 illustrate how much can be matched before these checks. They do not disprove the Yang–Mills gap.
