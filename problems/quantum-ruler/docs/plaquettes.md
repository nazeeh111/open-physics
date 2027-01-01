# Four spins after discarding the rest

The [large-block theorem](geometry.md) constrains decompositions of a whole ladder. Here we keep two neighboring rungs and trace out every other spin. Is the remaining four-spin state **genuinely multipartite entangled**?

A biseparable state is any convex mixture of pure states factoring across at least one of the seven nontrivial bipartitions. The cut can change between terms. Testing each fixed cut separately would miss some biseparable states. We give a single linear observable with a lower bound valid across all seven cuts.

## A direct test

Sites 0 and 1 are on the left rung, 2 and 3 on the right. Write $d_{ij}={\bf S}_i\cdot{\bf S}_j$ and $M=\sum_{i=0}^3 S_i^z$. Define
$$K=j(d_{02}+d_{13})+\frac r2(d_{01}+d_{23})-\frac h2 M.$$
Apply the test to $\langle K\rangle/2$. Averaging over overlapping plaquettes then gives the energy per spin when the weights match the ladder Hamiltonian. For a direct measurement the weights are free choices. With $l$ the mean leg dot product, $g$ the mean rung dot product and $m$ the magnetization per rung with saturation one, supply an upper bound $U$ on
$$j l + r g/2 - h m/2.$$

Let $b$ be a lower bound on this test for biseparable states, and $a<b$ a lower bound on all states. If $U<b$, at least $(b-U)/(b-a)$ of the plaquette marginals are genuinely four-partite entangled. There is a further statement for a single marginal or the state obtained by sampling a plaquette uniformly with a common test operator in one frame. In **every** decomposition into a biseparable part and an arbitrary remainder the weight of the remainder is at least this fraction. Call the minimum such weight the four-spin weight. It is zero exactly on biseparable states. Both statements follow by averaging the two bounds. Translation invariance strengthens a positive average witness to genuine entanglement of **each** translated plaquette. Neighboring marginals can overlap.

With coefficients $(j,r,h)=(3.54,12.67,9.5)$ one may use $b=-4.771443530$ and $a=-5.218205000$. With an illustrative $U=-4.85$ the lower bound on the four-spin weight is 0.17583537. Try `python -m quantum_ruler plaquette --upper=-4.85`.

## Pair inequality with a measured polarization

Let $f=1/4-\langle d_{ij}\rangle$ be the singlet probability and $m=\langle S_i^z+S_j^z\rangle$. Let $C$ denote concurrence. The following sharp bound holds.
$$C\ge\max\{0,f-\sqrt{(1-f)^2-m^2}\}.$$

For a pure vector with amplitudes $(u,v,w,z)$ in the longitudinal basis, $C=2|uz-vw|$. In a mixed state write $p,q$ for the parallel up and down probabilities and $s=p+q$. By the convex roof, the triangle inequality on the antiparallel coherence and Cauchy–Schwarz on the parallel amplitudes,
$$C\ge 2|\rho_{01,10}|-2\sqrt{pq}\ge 2f-1+s-\sqrt{s^2-m^2}.$$
The last expression is nonincreasing in $s$ for $|m|\le s\le1-f$. Substitute $1-f$. One saturating state is a mixture of the singlet of weight $f$ with the two parallel product states of weights $(1-f\pm m)/2$. Its concurrence follows from [Wootters' formula](https://arxiv.org/abs/quant-ph/9709029). Convexity gives the same bound on mean concurrence given $f,m$ averaged over a matching.

For $|x|\le1$ this implies
$$f+xm\le\frac{1+x^2}2+\frac{1-x^2}2 C.$$
If $f>C$ then $m^2\le(1-C)(1+C-2f)$. Complete the square in $m$. When $f\le C$, use $|m|\le1-f$ to obtain $f+xm\le C+|x|(1-C)$ and use $2|x|\le1+x^2$.

The converse ceiling $C\le\sqrt{1-m^2}$ follows from the pure-state single-spin Bloch length $\sqrt{1-C^2}$ and concavity of the semicircle. If the state commutes with total pair $S^z$, the parallel blocks are separable and the remaining weight is at most $1-|m|$, so $C\le1-|m|$. The `polarization` command takes a measured lower limit on the fraction of saturation and an optional upper limit on the dot product.

## All cuts

### Separate rungs

Take two pure rung vectors with concurrences $C_1,C_2$, $c=(C_1+C_2)/2$ and $t=1-c$. Each spin mean has norm $\sqrt{1-C_i^2}/2$. Let $\mathbf M$ be the sum of the four means. The leg energy factors. Apply $2p\cdot q=|p+q|^2-|p|^2-|q|^2$ to each leg to obtain
$$
 j\langle d_{02}+d_{13}\rangle\ge\frac j4 |\mathbf M|^2-\frac j2(1-c^2).
$$
Use the pair inequality above on the rungs. Completing the square in $M_z$ gives
$$
 \langle K\rangle \ge -\frac{3r}{4}+\left(\frac r2(1-x^2)-j\right)t
 +\frac j2t^2-\frac{(h-rx)^2}{4j}.
$$
Minimize over $t\ge0$ and take the strongest of 101 choices $x=0,0.01,\ldots,1$. Each choice proves a lower bound. No grid optimization accuracy is assumed.

### Separate legs or separate diagonals

For a product across legs, replace $(j,r)$ with $(r/2,2j)$ in the preceding calculation. A product across diagonals factors across every tested edge. The sum of the two squared vector sums in each direction is at least $|\mathbf M|^2/2$ and each spin length at most $1/2$. Completing the square gives
$$\langle K\rangle\ge -(r+2j)/4-h^2/[2(r+2j)].$$

### One spin versus three

All four cuts are equivalent by symmetry of $K$. Orient the isolated spin's Bloch vector as $(x,0,z)$ by rotating around the field. The operator on the other spins is
$$
 j d_{13}+\frac r2 d_{23}-\frac h2(S_1^z+S_2^z+S_3^z)
 +\frac r4(x S_1^x+z S_1^z)+\frac j2(x S_2^x+z S_2^z)-\frac h4z .
$$
Bound the unit circle by a rational outer polygon. Tangents at $(2u,1-u^2)/(1+u^2)$ and the corresponding point for $v$ intersect at $(u+v,1-uv)/(1+uv)$. Take consecutive $u,v$ from $0,1/4,1/2,3/4,1$ and reflect into every quadrant. The sign of $x$ is immaterial. By concavity of the smallest eigenvalue, checking those vertices suffices. For the unrestricted floor use the full 16-dimensional matrix of $K$. [The code](../quantum_ruler/plaquettes.py) certifies positive definiteness above the tested floor by exact leading principal minors. It uses fraction-free elimination and integer bisection with strict endpoints. Divide the resulting bounds by two.

## Thermal application and an upper bound on the same quantity

For BPCB use the [free-energy comparisons](thermal.md). Let $F^+$ bound the physical free energy per spin from above and $F_*^-$ bound it from below at a hotter temperature $T_*>T$. The physical entropy density satisfies $s\le (u-F_*^-)/T_*$. Therefore
$$u\le U=\frac{T_* F^+-T F_*^-}{T_*-T}.$$
The couplings are identical at both temperatures. Use four-rung windows with every shift for the hotter comparison. The reference temperatures are 2.25, 2.5 and 5 K for $T=0.35,0.75,2.5$ K respectively. A weight $p$ follows if $U\le (1-p)b+p a$. The physical biseparable and unrestricted minima are concave in the Hamiltonian coefficients. The trial is affine and the reference free energy concave. Thus checking the corners of the parameter box suffices, including both field endpoints. Neither the minimizing cut nor the optimizing scalar $x$ needs to stay fixed across corners.

This is a bulk calculation. For extra terms with trial-minus-actual debit at most $\epsilon$ per spin, use $F^++\epsilon$ in the inequality. A positive margin permits any debit strictly below $(1-T/T_*)(b-U)$ while retaining a positive witness. This transfer preserves the average conclusion. Local equivalence needs its own symmetry.

In the isotropic model the down-spin fraction is at most $p_{\downarrow}$ from [the saturation proof](thermal.md). On four sites magnetization conservation makes the all-up vector a separate block. Its complement has weight at most the sum of the four down probabilities. Hence the mean four-spin weight is at most $4p_{\downarrow}$. A magnetization lower bound $m$ gives the ceiling $2(1-m)$ under the same symmetry. At 17 T and 0.35 K this model predicts less than 0.000033. Its lower bound throughout 6–7 T exceeds 0.1597. These are disjoint bounds on the **same** quantity. The 17 T result is an extrapolation. A tilted anisotropy can destroy the conservation law, so the ceiling cannot be transferred to [the anisotropic case](twists.md).

General multipartite witness methods include [Bourennane et al.](https://arxiv.org/abs/quant-ph/0309043) and [Gühne and Tóth](https://arxiv.org/abs/quant-ph/0510186). The local observable, overlap argument and pressure comparisons specify the inference used here.
