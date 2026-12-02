# Protecting local Wilson observables from spatial walls

The physical-slab argument in [wall-variance.md](wall-variance.md) requires a residual variance bound for every centered physical slice observable. Here a bound independent of volume is proved for an individual local observable. For a Fourier sum of its translates, a uniform upper bound on the corresponding susceptibility suffices in the finite-coupling regime described below. These results identify which observable and which dependence on the cutoff enter the comparison.

## Conditioning on a protected support

Use a periodic four-dimensional Wilson lattice with spatial side $L\ge3$ and at least three time slices. Variables on positively oriented links have product Haar reference measure. Each plaquette contributes $b_p W(U_p)$ to the action, with $b_p\ge0$ and $0\le W\le2$. Translate the walls of a regular spatial tiling independently of the gauge field. For spacing $\ell\ge3$ dividing $L$, a vertex is on a wall when at least one spatial coordinate is equal to its shift modulo $\ell$. Let $Z$ contain the shift and all links touching a wall vertex throughout Euclidean time.

Fix a finite set $S$ of spatial links on the time-zero slice. Write $p_S$ for the probability that no link of $S$ touches a wall and
$$
D_S=2\sum_{p:\,p\text{ contains a link of }S} b_p .
$$
For $b_p\le B$ this is at most $12 B|S|$. For every square-integrable local function $f(U_S)$,
$$
\mathbb E\operatorname{Var}(f(U_S)\mid Z)\ \ge\ p_S e^{-2D_S}\operatorname{Var}_\mu(f(U_S)).
$$
On shifts where $S$ is protected, condition further on all links outside $S$. At a fixed exterior the conditional density on $S$ relative to product Haar is between $e^{-D_S}$ and $e^{D_S}$ by the oscillation of the affected action. The average of these conditional laws, namely the $S$ marginal, has the same density bounds. Conditional variance is the minimum mean square error over constant predictors for the fixed exterior. The lower density bound gives at least $e^{-D_S}\operatorname{Var}_{\rm Haar}f$, while $\operatorname{Var}_{\mu}f\le e^{D_S}\operatorname{Var}_{\rm Haar}f$ by choosing the Haar mean. Discard the other shifts and use independence of the shift. This proves the inequality. A support that cannot fit inside any cell has $p_S=0$.

## A susceptibility estimate for a sum of translates

Let $V=L^3$ and $S_x=S+x$ for every spatial basepoint $x$. Suppose these $V$ supports are distinct and $D_{S_x}\le D$. Decompose $f$ in product-Haar $L^2$ over $S$ into orthogonal components indexed by subsets of $S$ by tensoring constants and mean-zero spaces. Denote the component centered separately in every one of its variables by $f_{\rm top}$. Suppose $h=\|f_{\rm top}\|_{L^2({\rm Haar})}>0$. Let $f_x$ be the same function on $S_x$. For torus momentum $k$, define
$$
 F_k=V^{-1/2}\sum_x e^{ik\cdot x} f_x,\qquad \chi_f(k)=\operatorname{Var}_{\mu}(F_k).
$$
In a translation-invariant measure $\chi_f(k)$ is the spatial Fourier transform of the connected slice correlation, with the sign determined by the ordering of the conjugate. The variance definition also applies to inhomogeneous couplings.

Connect two translates by an edge in a conflict graph if their supports overlap or if any plaquette meets both supports in links. Take a proper coloring with $C_S$ colors. A fixed finite shape has a bound on $C_S$ independent of $L$: relative displacements causing conflicts belong to a finite set determined by the shape and a plaquette, reduced modulo the torus; one plus the maximum degree colors suffice. Then
$$
 \mathbb E\operatorname{Var}(F_k\mid Z)\ \ge\ p_S e^{-D} h^2/C_S .
$$
In particular the residual fraction is at least this number divided by $\chi_f(k)$ when $\chi_f(k)>0$.

**Proof.** Independently choose a uniform color, allowing empty classes. Keep the supports of that color which are protected at the sampled wall shift. Condition on the color, shift and all links outside the kept supports. This supplies at least the original information in $Z$. Averaged conditional variance is therefore at most the original residual. The remaining variables on the kept blocks are conditionally independent because no action term meets two of them. Their conditional densities relative to the corresponding product Haar measures are at least $e^{-D}$.

For a kept block $S_x$, project $F_k$ onto that block by integrating all other kept blocks against their independent conditional laws, with the exterior fixed. The $x$ term in this function is $V^{-1/2}e^{ik\cdot x}f_x$. Every $y\ne x$ term in the projection depends on a proper subset of $S_x$ because $S_y$ has the same cardinality as $S_x$ and the supports are distinct. The full product-Haar component of this projected function consequently has squared norm $h^2/V$. Its conditional variance is at least $e^{-D}h^2/V$ by the one-block density lower bound and the scalar-predictor formula. Under the conditional product law the centered one-block projections on distinct kept blocks are orthogonal. Their variance sum bounds the total conditional variance below, even if some original terms depend on several blocks. Each of the $V$ basepoints survives with probability $p_S/C_S$. Taking expectations proves the estimate.

**Plaquette case.** For any nontrivial unitary irreducible representation and a spatial elementary plaquette, the normalized character of the plaquette transport is centered in each of its four link variables. This follows by integrating the matrix representation in one link, which projects onto the invariant-vector space. Thus $f=f_{\rm top}$. For its real part $h>0$ since it is continuous and equal to one at the identity. For a plaquette in directions 1 and 2, $p_S=(\ell-2)^2(\ell-1)/\ell^3$. There are at most $1+4\cdot5=21$ plaquettes meeting the four edges, hence $D\le42B$. Supports of potentially conflicting plaquettes have basepoints at periodic sup distance at most three, since each support extends at most one step from its base and a common action face has diameter one in sup distance. Coloring the larger radius-three graph uses at most $7^3=343$ colors. When the base spacing tends to zero, the bound still depends on the bare $B$, the channel's susceptibility, and the normalization of the local observable. A single plaquette channel cannot furnish the criterion on the whole vacuum complement.

## Exact finite check

Run `python3 local_susceptibility_check.py`. It integrates a $\mathbb Z_2$ Wilson model with a $4^3$ spatial slice, at least three time slices, and one nonzero coefficient on a time-zero spatial plaquette $P$. Choose $\tanh b_P=1/2$. All other links in space-time have independent reference variables and only the edges of $P$ occur in the density. The entire slice law relative to product Haar is $1+\tfrac12\chi_P$, where $\chi_P$ is the product of its edge signs. The finite group makes exact integration with rational arithmetic possible.

Products of edge signs are characters indexed by bit masks. Under product Haar, different masks are orthogonal. If $P$ is visible on the wall, projection keeps the Fourier terms supported on the wall and the marginal retains the tilt. Otherwise the wall marginal is Haar and the conditional expectation is the wall-supported projection of the Fourier sum times the density. The script implements both cases and evaluates the squared projection for every translated wall position. For both the constant spatial Fourier phase and the phase $(-1)^{x_1}$ it obtains
$$
 p_S=3/16,\qquad \chi_f(k)=255/256,\qquad
 \mathbb E\operatorname{Var}(F_k\mid Z)=2295/4096.
$$
Here $e^{-D}\ge e^{-2b_P}=1/3$ and $h=1$, so the analytic lower bound using the displayed coloring is $1/5488$. The check exercises nonzero Wilson reweighting, including shifts that expose the weighted face to the wall and shifts that hide it. It is a finite-group control for the conditioning argument. The volume-independent inequalities above use compact-group Haar integration directly.
