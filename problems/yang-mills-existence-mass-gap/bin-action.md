# A relative wall-variance bound for a spatially extensive Wilson action

Take the isotropic four-dimensional $\mathrm{SU}(2)$ Wilson law with defining plaquette defect $W_p=1-\operatorname{Tr}(U_p)/2$. On a periodic dyadic torus of side $L\ge4$ in sites write $V=L^4$, $S=\sum_p W_p$, and $\mu_\beta\propto e^{-\beta S}$. Fix $B\ge2$ with $V\ge\log B$. There is a measurable subset of $[B,2B]$ of Lebesgue measure at least $B/2$ on which the following bound holds. For any even divisor $w$ of $L$ with $2\le w\le L/2$, let $A_j$ be the action of the $j$th width-$w$ time bin defined below, with spatial faces shared half-and-half at interval endpoints. Translate regular spatial walls independently of the field, with spacing $\ell\ge3$ dividing $L$, and let $Z$ give the shift and the histories of all links touching wall vertices. Then, with absolute constants,
$$
 c\,\frac{wL^3}{B^2}
 \le \mathbb E\operatorname{Var}(A_j\mid Z)
 \le \operatorname{Var}(A_j)\le C\,\frac{wL^3}{B^2}.
$$
The same set of couplings works for every bin and every admissible width, including width two. The lower bound holds throughout the coupling interval. The good set may depend on $B,L$. The conclusion is for one gauge-invariant observable summed over space at zero spatial momentum; it gives no uniform residual estimate on the whole physical Hilbert space. Its temporal width is $wa$ for lattice spacing $a$, so compatible sequences allow a fixed physical slab thickness.

## Upper bound by reflection and differentiation

Choose one time coordinate, with times modulo $L$. Bin $j$ takes all temporal plaquettes based at times $jw,\ldots,(j+1)w-1$. It takes every purely spatial plaquette strictly between its endpoint times $jw$ and $(j+1)w$ and half of each at those endpoints. Thus $S=\sum_{j=0}^{L/w-1}A_j$. The action functional $A_j$ is even under reflection about its midpoint $jw+w/2$.

For any distinct bins, the centers have the same parity because $w$ is even, with shorter separation $w\le d\le L/2$. The temporal reflection through the integer midway between centers, with its antipodal fixed plane, maps one closed bin onto the other. The first bin fits in one closed half-torus since the distances from its center to the two planes are $d/2$ and $L/2-d/2$, both at least $w/2$. Condition on tangent (spatial) links at both fixed planes. Every plaquette is then contained in one closed half and the remaining links in the two halves are conditionally independent. Reflection identifies their conditional distributions; orientation reversal preserves $W_p$. Consequently
$$
 \operatorname{Cov}(A_i,A_j)=
 \operatorname{Var}(\mathbb E[A_i\mid\text{plane links}])\ge0 .
$$
Periodic translation makes all bin variances equal. Hence $\operatorname{Var}(A_j)\le(w/L)\operatorname{Var}(S)$.

As $S$ is bounded on a finite torus, differentiating the Gibbs expectations gives $-\partial_\beta\mathbb E_\beta S=\operatorname{Var}_\beta S$. The [periodic pivot estimate](paper/mixed-loop-laws.tex) gives $\mathbb E_B S\le C V(1+\log B/V)/B\le C_1V/B$. Thus
$$
 \int_B^{2B}\operatorname{Var}_\beta S\,d\beta
 \le \mathbb E_B S\le C_1 V/B .
$$
Markov's inequality leaves a set of measure at least $B/2$ where $\operatorname{Var}_\beta S\le 2C_1V/B^2$, proving the upper bound for each bin.

## Lower bound from temporal link fluctuations

At each of the $w$ time steps of the bin select positive time links above spatial sites of even coordinate-sum parity whose sites avoid the walls. The torus is bipartite because $L$ is even. No plaquette contains two selected links, since the two temporal links in one face are spatial nearest neighbors at the same time step. Conditional on the shift and all unselected links, the selected variables are independent. This conditioning supplies all wall histories. The six faces incident to each chosen link have full weight in $A_j$; no spatial plaquette touches a time link. For $g_x\in S^3$ the unit quaternion of one chosen link, denote by $H_x$ its sum of six unit staples, using normalized trace so that its incident defect sum is $6-H_x\cdot g_x$. The conditional density is proportional to $e^{\beta H_x\cdot g_x}$ and $A_j$ equals a constant minus the sum of these linear forms. All $H_x$ are fixed by the conditioned data. By the [one-link directional variance estimate](su2-plaquette.md),
$$
 \operatorname{Var}(H_x\cdot g_x\mid\text{other links})
 \ge c_2\,|H_x|^2/(1+6\beta)^2 .
$$

Here $6-|H_x|\le6-H_x\cdot g_x$ pointwise. By the isotropic plaquette estimate at $\beta\in[B,2B]$ we have $\mathbb E_\beta W_p\le C_3/\beta$, since $V\ge\log B$, $V\ge1$, and $\log\beta\le\log B+\log2$. Therefore $\Pr(|H_x|<3)\le2C_3/\beta$. For $\beta\ge4C_3$ the mean $\mathbb E_\beta |H_x|^2$ is at least $9/2$. The bounded remaining coupling range also admits a volume-independent positive bound. The finite set of links in the six staples has at most 18 members; conditional on its complement, its product-Haar density is at least $e^{-2(6)(18)(4C_3)}$. On a fixed identity neighborhood for these finitely many link variables the six staples are all close to the same unit quaternion, so $|H_x|\ge3$ by continuity. This neighborhood has Haar product measure bounded below independent of volume. Combining the two regimes gives $\mathbb E_\beta |H_x|^2\ge c_4>0$ throughout.

Every even site avoids a uniform wall translation with probability $(1-1/\ell)^3$. This event depends only on the shift, independently of $H_x$. Sum the independent link variances at the fixed exterior and average. Conditioning on $Z$ alone can only increase the averaged residual. There are $L^3/2$ even sites in each of the $w$ steps, so
$$
 \mathbb E\operatorname{Var}(A_j\mid Z)
 \ge c_5(1-1/\ell)^3 wL^3/(1+6\beta)^2
 \ge c_6 wL^3/B^2 .
$$
This obtains a nonvanishing relative fraction without an a priori bound on the spatial susceptibility of the bin observable. The coupling averaging upper bound does not identify a prescribed renormalization trajectory, and an extensive action variance does not provide a bound on transfer-matrix decay.
