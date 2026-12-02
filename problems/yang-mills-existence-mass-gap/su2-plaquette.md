# A uniform relative wall-variance bound for one SU(2) plaquette

Let $\mu_\beta$ be isotropic Wilson measure on a periodic four-dimensional lattice of side $L=2^j\ge4$ sites, volume $V=L^4$, using the defining two-dimensional representation of $\mathrm{SU}(2)$. Normalize the plaquette energy by $W_p=1-\tfrac12\operatorname{Re}\operatorname{Tr}U_p$. Let $\beta\ge2$ and $V\ge\log\beta$. On a time slice choose an elementary spatial plaquette $p$. Translate a regular grid of spatial walls independently of the field, with spacing $\ell\ge3$ dividing $L$, and let $Z$ record that translation and the histories of all links incident to wall sites. Then absolute constants $c,C>0$ give
$$
 \mathbb E\operatorname{Var}(W_p\mid Z)\ge
 \frac{c}{(1+\beta)^2}\frac{(\ell-2)(\ell-1)^2}{\ell^3},
 \qquad
 \mathbb E W_p^2\le C\beta^{-2}.
$$
Consequently the ratio of the wall residual to $\operatorname{Var}(W_p)$ is bounded below by a positive constant independent of $L,\ell,\beta$ in this range. The same ratio applies to the normalized plaquette trace. This is a single-channel ultraviolet estimate; correlations at a positive physical separation, the span of physical observables, and finite-energy spectral weight require additional control.

## Directional link fluctuations

Identify $\mathrm{SU}(2)$ with the unit quaternions $g\in S^3$. Haar measure is uniform on that sphere. Fix a particular link $e$ of $p$ and condition on every other link. Each of the six incident plaquettes has normalized trace $u_j\cdot g$ for a fixed unit $u_j\in\mathbb R^4$: multiplication by fixed unit quaternions and inversion are orthogonal transformations, and scalar part is a coordinate. Thus the density of $g$ is proportional to $\exp(\kappa n\cdot g)$ with $\kappa=\beta|\sum_j u_j|\le6\beta$ and unit $n$ chosen arbitrarily when the sum is zero. We claim for every unit $u$
$$
 \operatorname{Var}(u\cdot g)\ge c_0/(1+\kappa)^2.
$$
When $\kappa\le2$, the density relative to uniform is at least $e^{-4}$ and uniform directional variance is $1/4$. For $\kappa\ge2$ write $z=n\cdot g$ and $y=\kappa(1-z)$. The density of $y$ is proportional to $e^{-y}\sqrt{y(2-y/\kappa)}$ for $0\le y\le2\kappa$, by the spherical marginal density proportional to $\sqrt{1-z^2}$. The normalizer is bounded above by $\int_0^\infty e^{-y}\sqrt{2y}\,dy$. On each of $[1/4,1/2]$ and $[1,3/2]$ the unnormalized density has a positive universal lower bound. Each interval has probability at least $c_1>0$. Applying $2\operatorname{Var}y=\mathbb E(y-y')^2$ to two independent copies yields $\operatorname{Var}z\ge c_2/\kappa^2$. Orthogonal to $n$, each coordinate has variance $\mathbb E(1-z^2)/3\ge c_3/\kappa$ using the first interval; all cross terms vanish by rotation symmetry. These eigenvalue bounds prove the claim. In particular the conditional variance of the selected plaquette defect is at least $c_4/(1+\beta)^2$ for every exterior.

If both ends of $e$ are interior, knowledge of all other links and the wall translation includes $Z$. This event has probability $(\ell-2)(\ell-1)^2/\ell^3$, since two consecutive coordinates in the edge direction, and one in each transverse spatial direction, must avoid a wall. On this event apply the one-link conditional bound, and discard the other shifts. Conditional-variance monotonicity proves the first inequality.

## Reflection and the unconditional second moment

Write $S=\sum_p W_p$, $Z(t)=\int e^{-tS}\,dm$ with product-Haar probability $m$. The periodic pivot calculation in the [paper](paper/mixed-loop-laws.tex) gives
$$
 \log[Z(\beta/2)/Z(\beta)]\le A V+6\log\beta .
$$
Specifically, in maximal-tree gauge $3V+1$ remaining links are Haar. Taking all these links within radius $c/\sqrt\beta$ gives $Z(\beta)\ge e^{-AV}(c_1\beta^{-3/2})^{3V+1}$. The $3V-3$ independent selected face variables give $Z(\beta/2)\le (c_2\beta^{-3/2})^{3V-3}$ after dropping the other nonnegative terms. Adjusting the volume constant yields the ratio bound.

Tile the torus by boxes of side two. By symmetry take $p$ in directions 1 and 2 based at $(0,0,1,1)$ in the tile $[0,2]^4$. Its center is in the tile interior and all its links lie in the closed tile. Put $F=\exp(\beta W_p/2)$. We show $\mathbb E F\le(\mathbb E\prod_i F_i)^{16/V}$ for one reflected copy in each tile. Here the reflection planes go through lattice sites. For any such reflection, condition on the tangent links of its two antipodal fixed planes. A nearest-neighbor plaquette lies in a closed half-torus or on one of the planes. The two open-half link collections are therefore conditionally independent, and reflection identifies their conditional laws with identical fixed boundary data. For any real nonnegative $H$ supported in one closed half, Jensen gives
$$
 (\mathbb E H)^2\le \mathbb E[(\mathbb E(H\mid\text{plane links}))^2]
 =\mathbb E[H\,\vartheta H] .
$$
The last equality uses reflection invariance of the Wilson weight, including the reversal of orientations. A plaquette's scalar trace is invariant under reversal and cyclic change of basepoint.

In the first coordinate reflect about the outer face of the occupied tile, then about the outer face of the resulting two-tile interval, and continue, doubling each time. Every occupied run before doubling fits inside one closed half-torus since $L/2$ is a power of two in site units. Repeat in the other three coordinates; at each doubling take $H$ to be the current product of copies. After $4\log_2(L/2)$ doublings there are $V/16$ factors. Each has its plaquette center interior to a distinct tile. Thus the product has no repeated plaquette and is at most $\exp(\beta S/2)$. We conclude
$$
 \mathbb E e^{\beta W_p/2}
 \le [Z(\beta/2)/Z(\beta)]^{16/V}
 \le \exp(16A+96)
$$
under the volume hypothesis. Since $x^2\le2e^x$ for $x\ge0$, the desired second-moment estimate follows. Positivity of the one-link variance ensures the denominator of the residual fraction is positive. The restriction to dyadic tori makes reflection dissemination explicit; the proof does not assert the same bound on all finite geometries.

Multireflection estimates of plaquette generating functions and weak-coupling partition bounds have prior work. The comparison here uses the specific SU(2) conditional lower bound together with the moment of the scalar plaquette defect, retaining its relative variance under wall conditioning. [Faria da Veiga and O'Carroll](https://arxiv.org/html/2205.07376v2), [Chatterjee](https://doi.org/10.1016/j.jfa.2016.04.032)
