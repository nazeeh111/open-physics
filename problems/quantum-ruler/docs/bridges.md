# Can four spins be entangled when all four links between dimers are separable?

**Yes, in three specified families of zero-field spin models.** At 0.30 K, the reduced state of two neighboring dimers, averaged with positive exchange weights, must be genuinely four-partite entangled. With equivalent translated dimers and spin rotation symmetry, every two-spin marginal across that bridge is separable. At 7 K a separate argument proves that the two complete dimers are separable from each other. This is a change in the model. Its location is unknown. A nonanalytic phase transition is unnecessary.

**The published copper nitrate fit alone leaves the four-spin question open.** A magnetic work estimate also exposes a conflict if several fitted quantities are all imposed as hard constraints. We keep the measurements, their compatibility test and the equilibrium predictions separate.

## What the archive allows

[Xu et al., p. 5](https://arxiv.org/pdf/cond-mat/9908201#page=5) give a strong spin dot product of $-0.9(2)$ at 0.3 K and a weak one of $-0.04(8)$ in a fit allowing an additional term. The strong central value is outside the spin-half range. For sensitivity, intersect the rectangle $[-1.10,-0.70]\times[-0.12,0.04]$ with physical states. The printed errors are neither a joint uncertainty guarantee nor a complete account of normalization and modeling.

* A product of singlets on the strong bonds gives $(-3/4,0)$.
* On pairs of consecutive dimers prepare the normalized vector $(I-d_{BC}/4)|s_{AB}s_{CD}\rangle$. Average with its translation by one dimer. Each dimer has triplet probability $3/259$. The active bridge has spin dot product $-51/518$ and an inactive one has zero. The aligned four-spin mean therefore has $q=3/259$, $a=51/1036$ in the [two-correlation proof](quartet.md). Its observations force at least 22.8764% genuine four-spin weight. The corresponding reported quantities would be $(-765/1036,-51/1036)$.

Both fit the bands, even with spin rotation symmetry and equivalence after translation. They are examples for those two observables only. The [processed neutron energy scan](evidence.md) is a separate reduction.

### Three explicit interaction hypotheses

Consider $M$ strong dimers of spin-half sites $(A_i,B_i)$ on periodic chains of length divisible by eight, at least 16 dimers each, or their bulk limit. The Hamiltonian contains $J_i d_{A_i B_i}$ on each dimer and $k_i d_{B_i A_{i+1}}$ along each chain. Additional bonds may have either sign and join different chains. At most one bond may connect any pair of dimers. The sum of absolute additional exchange strengths incident to each **spin** is at most $r$, and each individual additional link has magnitude at most $\ell$. All interactions in this base model are scalar Heisenberg couplings. Denote the lower and upper ends for $J_i,k_i$ by $j_0,j_1,k_0,k_1$.

| Profile | $J_i$ in meV | $k_i$ in meV | $r$ | $\ell$ | Source and extra hypothesis |
|---|---:|---:|---:|---:|---|
| `dispersion` | 0.440–0.444 | 0.104–0.108 | 0.054 | 0.027 | [Xu et al.](https://arxiv.org/pdf/cond-mat/9908201#page=5), treating the dispersion fit as bare exchanges |
| `narrow` | 0.4418–0.4430 | 0.083–0.085 | 0.041 | 0.0205 | [Stone et al., p. 5](https://arxiv.org/pdf/1406.7596#page=5), global resolution-convolved fit allowing a second direction |
| `aggregate` | 0.453–0.457 | 0.122–0.130 | 0 | 0 | [Tennant et al., p. 4](https://arxiv.org/pdf/cond-mat/0207678#page=4), effective chain approximation with $\alpha=0.277(6)$ |

The network restrictions and both columns of residual budgets are **assumptions**. The first budget is suggested by $0.014+0.020+0.020$ meV from reported amplitudes or limits. A fitted cosine between dimer centers does not establish a bond count, the individual link signs or a simple graph. The second budget is an alternative stress test, independent of the reported $-0.006(1)$ meV second-direction amplitude. The papers discuss temperature-dependent effective bandwidths. Isotope substitution, sample differences and omitted interactions matter. The aggregate parameters already use bulk data. They do not furnish independent confirmation of the work estimate.

## A conflict in the printed numbers

[Tennant et al.](https://arxiv.org/pdf/cond-mat/0207678#page=4) use the 270 mK magnetization of [Diederix et al., Fig. 3](https://doi.org/10.1103/PhysRevB.19.420) to estimate an energy per spin of $-0.174\pm0.004$ meV. This is their reduction. We have not reintegrated the underlying curve. Their formula uses

$$
A=e_{\rm pol}-g\mu_B H/2+\int_0^H M(B)\,dB
$$

with a polarized exchange reference $e_{\rm pol}=0.0725(10)$ meV inferred using the unfrustrated saturation relation. Here $M(B)$ is spin magnetization per spin in energy per field. For a true isotherm $F(0)=F(H)+\int_0^H M(B)\,dB$. The fully polarized variational state gives $F(H)\le e_{\rm pol}-g\mu_B H/2$, so **$F(0)\le A$ even without exact saturation**, provided the reference is correct.

Take $U=-0.170$ meV as a proposed joint upper endpoint including the correct reference. The following lower floors, in meV per spin, come from the independent comparisons below.

| Profile | Ground energy floor | Free energy floor at 270 mK | How much the free floor exceeds $U$ |
|---|---:|---:|---:|
| dispersion | −0.1684160 | −0.1695887481 | +0.0004112519 |
| narrow | −0.1672305 | −0.1679972481 | +0.0020027519 |
| aggregate | −0.1734380 | −0.1745857481 | −0.0045857481 |

The first two joint hypotheses fail even under the free-energy interpretation. An extra upward allowance of 0.001 meV removes the free-energy contradiction for the first profile. The last line is inconclusive. The comparison tests transferring a reference, curve and interaction model between measurements, including protonated and deuterated samples. It cannot identify which input needs revision. **No entanglement is inferred from an incompatible set of inputs.** The work estimates never enter the thermal predictions.

### Transfer the magnetic work alone

We can dispense with equating the paper’s aligned reference to the candidate model’s actual exchange energy. Give quantities in the published reduction a superscript “pub”. The difference $A^{\rm pub}-e_{\rm pol}^{\rm pub}$ is exactly the Zeeman term plus the integrated magnetization in that reduction. Subtracting the two reported bands outward gives an upper end of $-0.170-0.0715=-0.2415$ meV per spin. This does not assume independent errors. Transfer only **that difference**, still requiring an accurate common spin magnetization, Zeeman conversion, thermodynamic path and specimen transfer.

The variational polarized trial now implies $F(0)-e_{\rm pol}^{\rm model}\le -0.2415$. For any candidate array, simple bond counting bounds $e_{\rm pol}^{\rm model}$ in $[(j_0+k_0-r)/8,(j_1+k_1+r)/8]$. Each site sees one strong, one along-chain and at most $r$ of other exchange in absolute value. The factor $1/8$ includes the polarized dot product $1/4$ and two endpoints per bond.

| Profile | Model aligned upper | Floor for $F(0)-e_{\rm pol}^{\rm model}$ | Verdict with magnetic term alone |
|---|---:|---:|---|
| dispersion | 0.075750 | −0.2453387481 | Open |
| narrow | 0.071125 | −0.2391222481 | Incompatible |
| aggregate | 0.073375 | −0.2479607481 | Open |

The narrow profile still misses by at least **0.0023777519 meV per spin**. An additional 0.002378 meV upward allowance makes the test inconclusive. This result survives removal of the reference equality. Separately, the narrow model’s aligned upper limit 0.071125 is already below the lower printed reference 0.0715 if that reference is itself imposed. The dispersion conflict in the first table does depend on how the reference is transferred. None of these tests identifies an incorrect experiment.

## Thermal predictions at 0.30 K and 7 K

| Profile | Genuine four-spin weight floor, cold | Mean triplet ceiling, cold | Strong-bond mean concurrence floor, cold | Upper cost for two-dimer separability, hot |
|---|---:|---:|---:|---:|
| dispersion | 0.036131616 | 0.079544431 | 0.840911138 | 0.674417830 |
| narrow | 0.037675716 | 0.048665931 | 0.902668139 | 0.375069707 |
| aggregate | 0.106553539 | 0.071822168 | 0.856355664 | 0.408650216 |

The last column has threshold one. The cold result for the dispersion model survives a further Hamiltonian perturbation of total spectral width below **0.0003928083 meV per spin**. This narrow margin calls for explicit checks of anisotropy and unmodeled bonds. The hot result below assumes the base interactions. A global width alone gives no such local guarantee.

### Cold comparison I. A state below the independent singlets

Write $\bar J$ for the mean of $J_i$, $e_s=-3\bar J/8$ for the energy per spin of singlet dimers, and $T_i=T_{A_i B_i}$. Tile every chain by groups of eight dimers. On a tile let $X$ be the sum of its seven internal weak spin dots with unit coefficients. On the eight-singlet product $|s\rangle$, $\langle X\rangle=0$, $\langle X^2\rangle=g=21/16$ and $\langle X^3\rangle=-g/2$. A nonzero term through third order must repeat a single edge, since otherwise some dimer is hit only once. Use $d^2=3/16-d/2$.

Normalize $(I-uX)|s\rangle$ on each tile and take the product over tiles. The one-edge excitations have exactly two triplets and are mutually orthogonal. Each internal link has negative mean $-(3/16)(2u+u^2/2)/(1+gu^2)$. All cross-tile links have mean zero by spin rotation invariance. Thus the trial energy per spin is at most $e_s-D$ with

$$D=\frac{g[(2u+u^2/2)k_0-2u^2j_1]}{16(1+gu^2)}.$$

Use $u=1/8,1/10,7/50$ respectively. Let $F_{\rm test}$ denote the actual state's expectation of the base Hamiltonian per spin minus $\theta s$, with $\theta=k_BT$ and $s$ the entropy per spin in nats. For the thermal state of the base plus a perturbation of spectral width per spin at most $\epsilon$, Gibbs comparison gives $F_{\rm test}\le e_s-D+\epsilon$. The zero-temperature argument uses the ground-state variational principle.

### Cold comparison II. An exact signed star inequality

For residual weak links $K_e$ let the absolute budget per spin be $L$, with each link at most $h$ in magnitude and $h\le L\le2h$. For a dimer penalty $j>0$ we prove

$$
j\sum_i T_i+\sum_e K_e d_e \ \succeq\ -Mv I .
$$

At each central dimer use $t=0.135$ and

$$
Y_i=(j-2Lt)T_i+\sum_{e\ni i}|K_e|
\left(\operatorname{sign}(K_e)d_e/2+t T_{i'(e)}\right)
$$

where $i'(e)$ denotes the neighboring dimer. The sum charges at most $j$ on each triplet, and counts every link exactly. It suffices to check $Y_i+v I\succeq0$.

For fixed signs the weights on either spin lie in the cube $[0,h]^m$ cut by a sum cap $L$. At a vertex at most one weight lies strictly between endpoints, and then the cap is saturated. Up to permutation each list is empty, $(h)$, or $(h,L-h)$ with zeros omitted. Pad absent neighbors using independent singlet dimers. Their charged terms have zero expectation, so the lower bound on the larger problem also holds on the smaller. Every neighbor is distinct by the simple-graph condition. This leaves at most ten spins, including all unobserved partners. For all links use $(h,L)=(k_1,k_1+r)$. When only residual interchain links are charged use $(\ell,r)$, or skip the comparison when $r=0$.

[The proof builder](../tools/bridge_bounds.py) checks all 172 signed stars with the debits $v$ from [the input table](../quantum_ruler/data/bridges.json). Spin rotation symmetry and even size put a representative of every multiplet in the zero magnetization sector. Multiply the matrix there by a positive common denominator. A floating solve proposes integers $x_i>0$. For every row of the resulting integer matrix $H$ the verifier requires

$$ H_{ii} x_i>\sum_{j\ne i}|H_{ij}| x_j . $$

Diagonal similarity and Gershgorin prove strict positivity. Each comparison is an integer inequality. No eigenvalue tolerance or assumption about the numerical solve enters the proof.

### Entropy and the four-site inference

With mean triplet probability $q$, subadditivity and maximal mixing within each sector give $2s\le H_2(q)+q\log3$, with natural logarithms. In particular

$$
\gamma q-2\theta s\ge-\theta\log(1+3e^{-\gamma/\theta})\ge -3\theta e^{-\gamma/\theta}.
$$

For the ground floor use the all-link star at $j=j_0$. For the free floor use $j=j_0-0.110$ and reserve $\gamma=0.110$ meV for the entropy term. The respective floors are $-3j_1/8-v/2$ and $-3j_1/8-(v+3\theta e^{-\gamma/\theta})/2$, with the corresponding debits.

For the four-spin test take $t_0=0.615$ and use $W_i=d_{B_i A_{i+1}}+t_0(T_i+T_{i+1})$ as in the [local proof](quartet.md). The along-chain terms $\sum k_i W_i$ consume at most $2t_0 k_1$ of each dimer penalty. Apply the residual-only star with $j=j_0-2t_0 k_1-\gamma$, choosing the better certified reserve from $0.150,0.190$ meV. For $r=0$ use $v=0$ and $\gamma=j_0-2t_0 k_1$. Combining gives

$$
\frac1M\sum_i k_i\langle W_i\rangle\le
-2(D-\epsilon)+v+3\theta e^{-\gamma/\theta}.
$$

A negative right hand side forces the **aligned, $k_i$-weighted mean** of the reduced four-site states to be genuine. Divide its magnitude by $k_1 b(t_0)$ for a weight floor in every pure decomposition of that mean. This also lower-bounds the weighted mean of the individual genuine weights by convexity. A claim about every specific quartet requires equivalence. The formulas do not sum GME probabilities of overlapping marginals as if they were independent.

### Why the cross pairs are separable in the symmetric case

Use the all-link star with $j=j_0-0.225$. The remaining $\gamma=0.225$ meV and the entropy tangent $2s\le 3.5q+3e^{-3.5}$ give

$$q\le\frac{v+3\theta e^{-3.5}-2(D-\epsilon)}{\gamma-3.5\theta}$$

when the denominator is positive. The strong singlet fraction $1-q$ implies mean concurrence at least $\max(0,1-2q)$ by the singlet overlap bound.

A tighter cross-pair bound follows from two exact positive matrices. Index three dimers $0,1,2$ in translation order. For opposite roles,

$$
\frac{3}{2}\frac{T_0+7T_1+T_2}{9}
 +\frac{d_{B_0 A_1}+d_{B_1 A_2}}2 \succeq -\frac1{10}I.
$$

For identical roles with central dimer 1,

$$
\frac98 T_1+\frac{d_{A_0 A_1}+d_{A_1 A_2}}2 \succeq -\frac18 I .
$$

The second uses only four spins. Both comparisons use exact rational Schur complements with null rows checked explicitly. Swapping the two roles in every dimer gives the other pairs. Under equivalent translations and identical mean dimer occupations their singlet probabilities are at most $1/2-(3/2)(1/10-q)$ and $1/2-(9/8)(1/9-q)$ respectively. Spin rotation invariance turns those ceilings into separability for $q\le0.1$. In a translation-invariant infinite chain the same proof applies to **any fixed nonzero spacing** by choosing dimers $0,h,2h$. On a ring these must be three distinct dimers. For inequivalent chains the bounds apply to correspondingly aligned averages, with the symmetry and sampling hypotheses checked for that average.

### Hot comparison. A direct separable expansion

Select any two complete dimers and trace out the rest. We prove separability **between** the dimers. Set $\beta=1/\theta$. Take the internal strong bonds as $H_A,H_B$ and the Hamiltonian of the remaining spins as $H_E$. Factor out the exterior partition function. Sandwich the unnormalized reduced thermal operator by $e^{\beta H_A/2}\otimes e^{\beta H_B/2}$. This is an invertible local filter for this bipartition. After filtering, the zeroth term in the time-ordered exponential expansion is the identity.

Here is the norm accounting. Expand each remaining spin dot as three products of Pauli matrices with coefficient $1/4$. After the sandwich, a Pauli insertion on a selected dimer at normalized imaginary time $s\in[0,1]$ is conjugated by $e^{\beta(s-1/2)H_i}$. Its norm is at most $e^{\beta j_1|s-1/2|}$ by the diameter of $H_i$. In the exterior trace the normalized Gibbs powers between insertions have nonnegative exponents summing to one. Schatten Hölder bounds the trace magnitude by one, using the operator norm for each Pauli. With exactly one exterior insertion it vanishes by cyclicity and spin rotation symmetry of the exterior Gibbs state, even in the presence of arbitrary internal insertions.

Write $w\in[0,k_1]$ for the absolute link between the selected dimers, zero if absent. Links leaving them have total magnitude at most $4(k_1+r)-2w$. Put $f(z)=(e^z-1)/z$ with $f(0)=1$ and

$$
a=\tfrac{3\beta}4 f(\beta j_1),\quad
b=\tfrac{3\beta}4 f(\beta j_1/2),\quad
x=aw,\quad y=b[4(k_1+r)-2w].
$$

These are integrated insertion budgets, with two dressed factors for the internal link and one for an external link. At orders $m,n$ in the two link types, summing all interleavings of the time integrals gives the bound $x^m y^n/(m!n!)$. Remove $n=1$ and the identity. The sum of coefficient magnitudes times products of local operator norms is at most

$$ C=e^x(e^y-y)-1 . $$

**If $C\le1$, the state is separable.** To see why, normalize each nonidentity local factor to be a contraction and put complex phases into those factors. Take Hermitian parts since the total is Hermitian. For contractions $A,B$, $I+\operatorname{Re}(A\otimes B)$ is separable as an unnormalized positive operator. Each square contraction is a convex combination of unitaries by singular value decomposition and mixing the diagonal singular values from signs. For unitaries the operator is diagonal in a product eigenbasis with entries $1+\cos\phi\ge0$. The identity can therefore pay for each Hermitian term. Any unspent identity is separable too. Closedness covers the integral and series limits. Undo the local filter.

For $4a(k_1+r)\le4$, $C$ is convex in $w$ since the second derivative divided by $e^x$ is $(a-2b)^2 e^y+4ab-a^2y\ge0$. Test the two endpoints. For the two spins **within** one dimer repeat without the filter, with $x=3\beta j_1/4$ and $y=3\beta\,2(k_1+r)/4$. At 7 K both bounds are below one for every profile and decrease on warming. Tracing out partners in the first test covers any cross-dimer pair. These conclusions do not assert that the whole crystal is fully separable.

The software uses $0.086173\le k_B\le0.086174$ meV/K, a positive Taylor series with a geometric tail for positive exponentials, and the reciprocal of a positive partial sum for negative ones. Cases beyond the sufficient bounds return `open`. See [Bakshi and collaborators](https://arxiv.org/abs/2403.16850) for broader high-temperature results and [the energy-witness literature](quartet.md#context) for the low-temperature context.

## Replay

```sh
python3 -S -m quantum_ruler bridges --temperature 0.30
python3 -S -m quantum_ruler bridges --temperature 7 --profile narrow
python3 -S -m quantum_ruler work-audit --extra 0.001
python3 -m tools.verify bridges
```

The first three commands read precomputed star debits. The fourth rebuilds every local positivity check. [The reference report](../reports/atlas.json) includes twelve temperatures per profile and three upward allowances per work audit.
