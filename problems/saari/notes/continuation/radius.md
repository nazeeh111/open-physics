# Neither slow change nor an arbitrarily wide complex disk

**Result proposed for review.** Consider any positive masses and any body count $N\ge2$ in three dimensions. On a nonrigid constant-inertia solution, the array consisting of the squared distances and their reciprocals must develop a complex-time singularity within a uniformly bounded distance of **every** real instant. The bound is quantitative up to a constant from complex analysis that depends only on $N$. Equivalently at every real instant, at least one entry of the array has derivatives of factorial size along a subsequence. A second bound for planar motions is explicit and uses only the mass fractions and angular momentum deficit in orbital time units.

The assertion is conditional on the existence of a nonrigid orbit. We do not infer such an orbit from the complex singularities of a trial solution. The singularities can be zeros of squared distances, including zeros of the complex bilinear square without coincidence of Cartesian coordinates.

## 1. A consequence of Cartan's theorem

Suppose $f_1,\ldots,f_k$ are holomorphic on the unit disk, never vanish there, are strictly positive at zero and sum identically to one. For every $0<\rho<1$ there is a bound for all $|f_i|$ on $|z|\le\rho$ depending only on $k,\rho$. No lower bound on the starting values is required.

For $k=1$ this is immediate. For $k\ge2$ apply [Henri Cartan's 1928 theorem](https://doi.org/10.24033/asens.786) to a putative sequence violating boundedness, appending the constant $-1$ to each tuple. The precise classical statement we use appears after Definition 1.1 of [Eremenko, Xu and Zhang](https://arxiv.org/html/2609.23674v1) and on [page 2 of Eremenko's earlier paper](https://www.math.purdue.edu/~eremenko/dvi/cartan5.pdf). After a subsequence the entire set of indices forms one class, or there are at least two disjoint classes. In a class, division by one fixed member makes the ratios locally uniformly bounded and their sum tend to zero.

Any class must contain the negative term. Otherwise the normalized sum at zero is at least one. Thus only the single class of all indices is possible. If $f$ denotes its chosen divisor, the ratio $-1/f$ is locally uniformly bounded and has absolute value at least one at zero. A further subsequence converges locally uniformly by Montel's theorem. Its limit has no zeros by Hurwitz's theorem. Thus the divisors themselves are uniformly bounded on the smaller disk, and so are all the original functions, a contradiction. This argument uses the classical alternative. It needs no partition of the entire disk into classes.

Fix $k=\binom N2$ and take $B_N\ge1$ to be such a bound for $\rho=1/2$. Given one entry $f$ write $L_f=1+\log(B_N/f(0))$. On $|z|<1/2$ choose $g=\log(f/f(0))$ with $g(0)=0$. Since $\Re g\le L_f-1$, the function $g/(2L_f-g)$ maps into the unit disk. Schwarz's lemma bounds its modulus by $2|z|$. For $|z|\le1/(8L_f)$ this gives $|g|\le 2L_f/(4L_f-1)\le 2/3$. Cauchy's estimates on that circle therefore imply
$$
       \max_{1\le j\le4}
        \left(\frac{|f^{(j)}(0)|}{f(0)}\right)^{1/j}
                    \le 24 L_f .                                      \tag{1}
$$
Indeed $\exp(2/3)<2$ and $(2j!)^{1/j}\le3$ at the four orders.

## 2. The spatial estimate

Use the notation of the [four derivative inequality](four-derivatives.md). In particular, $s_{ij}$ denotes squared physical distance, $I$ inertia, $M$ total mass and $K=U$ twice kinetic energy. Work in time $\tau=t\sqrt{K/I}$ and let $d=1-|L|^2/(IK)>0$ where $L$ is angular momentum. At a fixed real instant define
$$
       p_{ij}=\frac{m_i m_j s_{ij}}{MI},\qquad
       \Lambda=1+\log(B_N/\min_{i<j} p_{ij}).
$$
Let $R$ be the least Taylor radius of the functions $s_{ij}$ and $1/s_{ij}$ at that instant. On every concentric complex disk of radius $r<R$ the $p_{ij}$ are holomorphic units and sum to one. This uses the real identity for inertia and analytic continuation of the product $s_{ij}(1/s_{ij})=1$. Apply (1) after rescaling that disk. Combining $x\le24\Lambda/r$ with (1) of the four derivative inequality and taking the supremum over $r$ gives
$$
                     R\le \frac{456 D_0 b\,\Lambda}{a^2 d}.           \tag{2}
$$
Here $a,b$ are the smallest and largest eigenvalues of the mass-normalized force operator on centered lists, and $D_0$ is the dimensionless distance factor defined in that proof.

For an orbit-wide bound use $m_*=\min m_i$ and
$$
 r_-=\frac{Gm_*^2}{K},\qquad r_+=\sqrt{2I/m_*},\qquad
 a_-=\frac{G I M}{K r_+^3},\qquad b_+=\frac{G I M}{K r_-^3}.
$$
Every distance is between $r_-$ and $r_+$. The pair form and the weighted variance identity give $a\ge a_-$ and $b\le b_+$. Therefore $R\le R_*$ with
$$
 R_*=\frac{456\sqrt{M/m_*}\, b_+}{a_-^2 d}
              \left(1+\log\frac{B_N M I}{m_*^2 r_-^2}\right).
$$
This is uniform also on the compact phase closure, which keeps the same levels. Nothing in this estimate requires that all singularities be isolated.

## 3. A fully explicit planar estimate

For a fixed-plane motion define $A_0=\Gamma(1/4)^4/(4\pi^2)=4.3768792\ldots$ using Euler's gamma function. Then
$$
       R\ \le\ \frac{4}{\sqrt d}
                   \left(A_0+\tfrac12\log\frac{M}{2m_*}\right).       \tag{3}
$$
Here $R$ still involves both the squared distances and their reciprocals. For masses satisfying the [cut estimate](force-cuts.md), (3) applies to the squared distances alone. Indeed, on any disk of common holomorphy of these distances the [local lifting argument](holomorphic.md) excludes zeros under constant inertia.

Use complex planar coordinates $z_i$ for the real positions. On a disk of radius $r<R$ the signed lengths have nonzero holomorphic branches and the linear force equations give holomorphic positions. Every $z_i-z_j$ is nonzero since its product with the opposite coordinate difference is $s_{ij}$. This step uses no genericity.

Consider three labels $i,j,k$ and let $a_T,c_T$ be their shortest and longest distances at the real center. Give them an ordering so that $(z_i-z_j)/(z_k-z_j)$ has modulus $a_T/c_T$ there. This function omits zero and one. By Landau's derivative estimate with Hempel's constant, as stated in [Bergweiler and Eremenko, Lemma 2.4](https://www.math.purdue.edu/~eremenko/dvi/radial-distr5.pdf#page=9), the derivative at the center of such a function $f$ is bounded by $2|f(0)|(A_0+|\log|f(0)||)/r$. Consequently the determinant $D_T$ with rows $(1,z_l,z_l')$ for those three labels satisfies
$$
              |D_T|\le \frac{2}{r}\,a_T c_T
                         (A_0+\log(c_T/a_T)).
$$
Write $m_T=m_i m_j m_k$. Cauchy–Binet gives
$$
          \sum_T m_T |D_T|^2 = M I^2 d .                             \tag{4}
$$
Indeed the mass Gram matrix of the three columns has a first diagonal block $M$ by centering. The other two columns both have squared norm $I$ in these time units. Their inner product has zero real part and imaginary part of magnitude $|L|\sqrt{I/K}$.

For the remaining two sums write
$$
        S=\frac{\sum_T m_T a_T^2 c_T^2}{M I^2},\qquad
        H=\frac{\sum_T m_T c_T^4}{M I^2}.
$$
Then $S\le4$ and $S\le H\le2M/m_*$. To prove the first, order the three squared radii $u\ge v\ge w$ from the center of mass. Then $c_T^2\le4u,\ a_T^2\le2(v+w)$. Sum the resulting bound $8(uv+uw+vw)$ with weights $m_T$. Each weighted pair can be multiplied by at most $M$ from the third label and the sum of weighted pair products is at most $I^2/2$. For the bound on $H$, one factor $c_T^2$ is at most $2I/m_*$ and $\sum m_T c_T^2\le M\sum_{i<j}m_i m_j s_{ij}=M^2 I$.

The case $d>0$ forces $S>0$ by (4). Apply Jensen's inequality to $(A_0+\tfrac12\log x)^2$, increasing and concave for $x\ge1$, with weights proportional to $m_T a_T^2 c_T^2$. Then
$$
 r^2d\le4S(A_0+\tfrac12\log(H/S))^2
       \le 16(A_0+\tfrac12\log(M/(2m_*)))^2 .
$$
For the second step first increase $H$ to $2M/m_*\ge4$. The resulting function of $S$ increases up to $S=4$ since $A_0>1$. This proves (3).

## 4. Consequences for a real trajectory and its invariant measures

Use the finite vector $Y=(s_{ij},1/s_{ij})_{i<j}$. Let $B>0$ be any uniform bound from (2) or (3) for the relevant trajectory and its closure. At every real instant the Cauchy–Hadamard formula gives
$$
       \limsup_{k\to\infty}
             \left(\frac{\|Y^{(k)}\|}{k!}\right)^{1/k}\ge 1/B .        \tag{5}
$$
Thus some entry has $|Y_l^{(k)}|\ge k!\,b^{-k}$ for infinitely many $k$ whenever $b>B$. The entry may depend on the instant.

For every invariant probability $\mu$ on this compact closure, write $\mathcal D$ for the real flow derivative in the same time units. Then
$$
       \limsup_{k\to\infty}
       \left(\int\frac{\|\mathcal D^kY\|^2}{(k!)^2}\,d\mu\right)^{1/(2k)}
                   \ge 1/B.                                          \tag{6}
$$
Otherwise for some $b>B$ the series of these integrals multiplied by $b^{2k}$ converges. Tonelli gives convergence of the series of nonnegative functions almost everywhere, contradicting (5). This part in fact works for any probability supported on the closure.

For an invariant probability one can interpret (6) in the frequency domain. The unitary group of time translations on $L^2(\mu)$ is strongly continuous by compactness, continuity of the flow and density of continuous functions. Let $\nu$ be the sum of the spectral measures of the components of $Y$, using the convention $e^{\mathrm i\tau\xi}$. By the spectral theorem the integral of $\|\mathcal D^kY\|^2$ equals $\int|\xi|^{2k}\,d\nu(\xi)$. The derivatives lie in the generator domains by uniform differentiation on the compact invariant set. For every $b>B$ we must have
$$
                         \int e^{2b|\xi|}\,d\nu(\xi)=\infty .
$$
Otherwise $|\xi|^{2k}\le (2k)!\, e^{2b|\xi|}/(2b)^{2k}$ and $\binom{2k}{k}\le4^k$ contradict (6). This is a constraint on the observable of any putative recurrent counterexample, with no periodicity assumption. It gives no contradiction for a spectrum with a sufficiently long tail.
