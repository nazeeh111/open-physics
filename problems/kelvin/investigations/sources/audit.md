# Source check for the unrestricted Kelvin lower bound

The proof needs a binary cut estimate on polyhedral chambers, a bounded transport for each chamber, and a limit that preserves the perimeter charges. I found support for all three steps. Two details merit explicit treatment in the manuscript. Neither changes a constant. This review covers the cited inputs and their use. It does not certify the arithmetic or establish optimality.

## 1. Weighted cuts and signed heights

**Low severity, missing geometric detail.** In the cut lemma the desired inequality is equivalent to

$$
(C-1+s)B_1+(C-s)B_2+KH\ge C P_0(v).
$$

The exterior weights sum to $8$ and differ by at most $1$, so $K=2.33$ gives strict triangle inequalities. At positive volumes [Lawlor, Definition 6.1 and Proposition 6.2, pp. 5–7](https://arxiv.org/pdf/1212.4580#page=5) give three caps with a common circle and balanced weighted conormals. The middle cap may be a disk. [Theorem 9.1, p. 16](https://arxiv.org/pdf/1212.4580#page=16) compares piecewise smooth boundaries of two open regions. For stripes on a finite union of polyhedra, take the open interiors after merging adjacent pieces of the same color. For each direction almost every phase avoids critical values on every stratum, by Sard's theorem. Only finitely many levels meet the compact piece. Thus the comparison applies before averaging. Lawlor expressly allows a disconnected region in the [proof of Lemma 6.5, p. 9](https://arxiv.org/pdf/1212.4580#page=9). The connected exterior restriction in the auxiliary Definition 6.3 does not appear in Theorem 9.1.

**To make the order explicit**, let $\rho>0$ be the circle radius and $z$ the signed axial height of a cap. Its unit conormal pointing from the circle into the cap, in outward radial and axial coordinates, is

$$
\frac{(z^2-\rho^2,\;2\rho z)}{z^2+\rho^2}.
$$

Positive balance forces both signs among the heights. For $z>0$ the solid between the disk and cap has squared cross-sectional radius

$$
\rho^2+(z-\rho^2/z)b-b^2,\qquad 0\le b\le z.
$$

This increases with $z$ at each fixed $b>0$ in range. Reflection gives the negative side. Thus caps on one side are nested even beyond a hemisphere. The two extremes bound the union and the middle cap divides it. Integration gives signed volume $\pi(z^3+3\rho^2z)/6$, including zero for the disk. If the extreme heights are $A,-B$ with $A\ge B>0$, divide lengths by $\sqrt{\rho^2+(A-B)^2/4}$. The normalized half-sum and half-difference of $A,B$ give $t>w\ge0$, $w<1$. Negative separating heights, the disk and arbitrarily large major caps are covered.

## 2. Transport, smoothing and traces

**Low severity, limit notation.** The transport paragraph selects a subsequence for $B$, then displays limits without indexing it. The chosen subsequence works for every sampled center. In fact the full limit for $B$ follows directly for a standard scaled mollifier.

[Figalli, Maggi and Pratelli, proof of Theorem 2.3, p. 16, (2.24)–(2.25)](https://people.math.ethz.ch/~afigalli/papers-pdf/A-mass-transportation-approach-to-quantitative-isoperimetric-inequalities.pdf#page=16) use equal volumes. Set $\lambda=(\omega/v)^{1/3}$, take their map $S$ from $\lambda E$ to the unit ball, and put $T(x)=S(\lambda x)$. The almost everywhere determinant on $E$ is $\lambda^3$.

Here is a direct check independent of global regularity. Take a convex transport potential for the normalized densities by [McCann, Theorem A.3, p. 178](https://www.math.toronto.edu/~mccann/papers/advances.pdf#page=26). Keep its supporting planes at source points where the gradient exists in the closed ball. Their supremum is finite since the planes are bounded above at any one such point and their slopes have norm at most one. It is convex and 1-Lipschitz. At almost every source point the active plane gives the same gradient. Both probabilities have densities, so the determinant equals their density ratio almost everywhere on the source by [Proposition 4.2, Theorem 4.4 and equation (32), pp. 173–175](https://www.math.toronto.edu/~mccann/papers/advances.pdf#page=21).

Only local bounded variation of the gradient is needed. For the unit ball mapped to itself the potential $|x|^2/2$ inside and $|x|-1/2$ outside is 1-Lipschitz, yet its gradient has infinite total variation on all of space. [McCann's expansion (35), p. 176](https://www.math.toronto.edu/~mccann/papers/advances.pdf#page=24) gives $T(x+u)=T(x)+Mu+o(|u|)$ at almost every $x$ for almost every small $u$. Convolution against the derivative of a smooth scaled kernel sends the remainder to zero. Thus $DT^\varepsilon\to M$ almost everywhere. Convexity gives positive semidefinite smoothed derivatives. Since $\det M\ge1$ on the source, its trace is at least three there. The negative part of $\tau=\operatorname{tr}DT^\varepsilon-3$ is bounded by three and tends to zero almost everywhere on the source.

**Full limit.** Let $\mu=\Delta\varphi$ be the positive locally finite Laplacian measure of the extended potential. With a smooth compactly supported probability kernel $\eta$ at scale $\varepsilon$,

$$
\int_E \operatorname{tr}DT^\varepsilon
=\int \left(\int \eta(u)\,\mathbf 1_E(x+\varepsilon u)\,du\right)d\mu(x).
$$

For a finite union of polyhedra, membership along each ray stabilizes near its starting point. This follows by testing finitely many affine inequalities. Thus each inner average converges, even for $x$ on a face or edge. The averages are at most one with common compact support for small scales. Dominated convergence and the vanishing integral of the negative part give convergence of the integrated positive part. Normalized boundary tilt equals $D-\sum_i\int_{E_i}\tau/(3V)$ by divergence, so its limit is $D-B$.

All wall estimates use smoothed values. No convergence to the original inner trace is required. The radial field is continuous across knot spheres and Lipschitz at the center since its coefficients vanish there linearly. Applying divergence piecewise adds no jump term. For the angular test, once duplicate sites are merged the only nonsmooth directions lie on finitely many circles or points. The uniform Lipschitz bound permits dominated convergence on the sphere when that smoothing is removed last.

## 3. Passage to finite perimeter

**Supported.** [Braides, Conti and Garroni, Theorem 2.1, p. 4 and Corollary 2.5, p. 9](https://arxiv.org/pdf/2105.14530#page=4) apply to a finite alphabet on a bounded Lipschitz cube. Local convergence in volume becomes global by removing a thin boundary strip. Each distinct pair's reduced interface area converges in the cube. In a filled cube the extra full perimeter is exactly the cube perimeter. In a cluster include the exterior label. Crop inside an originally empty collar at a generic intermediate box where the new interior labels have total trace area $o(1)$, available by integrating traces across the collar. Cropping deletes nonnegative old costs and adds at most this area to each of the summed individual and union perimeters. A common shrink factor tending to one restores the volume caps.

[Figalli, Maggi and Pratelli, pp. 12–14, (2.3)–(2.12), Lemma 2.2 and (2.16)–(2.18)](https://people.math.ethz.ch/~afigalli/papers-pdf/A-mass-transportation-approach-to-quantitative-isoperimetric-inequalities.pdf#page=12) give the intersection, disjoint union and trace formulas. For almost every truncation radius the extra area is the sphere's intersection with the density-one part of each chamber. Its integral in radius is the chamber volume. Hence one sequence of radii makes the sum tend to zero for the finite cluster. For fixed radius and variable center, or a translated cluster overwriting a torus, Fubini excludes positive-area overlap of old and cutting boundaries. These facts justify the single exterior charge and opposite normals used in the finite-cluster argument.

### Reviewed versions

The SHA-256 prefixes identify the source snapshots. They are 2ee56d08eb91 for kelvin.tex, 4eb025fc291e for transport.tex, 1e86549751c5 for finiteclusters.tex, c864460281f4 for contact.md and 105b05d1331a for angular.md.
