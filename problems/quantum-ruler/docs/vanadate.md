# A change on the copper chains that turn by 62°

In **BaNa₂Cu(VO₄)₂** the proposed strong chain direction changes by about 62° between neighboring layers. Follow that direction in each layer. Take a uniformly chosen triple of consecutive copper spins, put them in chain order, and average their reduced density matrices. This is a well-defined **three-spin state** even when the material is not homogeneous. The end sites are two chain steps apart, nominally 11.014 Å on the straight chains.

**Under the explicit endpoint assumptions below, this averaged state must change from genuinely three-way entangled to biseparable.** A biseparable state is a mixture of states split across any of the three cuts. The cut can change in the mixture. In a separate count, at least **21.00% of the actual intrachain bonds** must have entangled pair marginals at the cold endpoint and separable pair marginals at the warm endpoint.

**One printed integral cannot support that interpretation.** We found a quantitative inconsistency if the reported entropy is read as an increment from 2 K as written. Our endpoint result instead asks what follows if a separate measurement or corrected reduction supports the stated **total** entropy at 20 K. The discrepancy needs resolution. We make no unconditional claim of a measured change.

[Endpoint assumptions](../examples/vanadate.json) · [Result](../reports/vanadate.json) · [Separate integral audit](../reports/heat-audit.json) · [Source values](../quantum_ruler/data/chains.json) · [Instrument](../quantum_ruler/vanadate.py) · [Exact proof](../tools/chain_bounds.py)

## 1. What the experiment reports

[Sebastian et al.](https://doi.org/10.1103/PhysRevB.103.064413) study the layered spin-half orthovanadate by susceptibility, magnetometry, heat capacity, resonance and nuclear magnetic resonance. The [first page](https://arxiv.org/pdf/2101.05120#page=1) identifies the changing chain direction and reports magnetic order below about 0.25 K. The [band calculation and Table I](https://arxiv.org/pdf/2101.05120#page=9) place both a strong and a much weaker path at the same Cu–Cu distance of 5.507 Å. A distance alone cannot identify which link carries the inferred structure.

The [magnetization fit](https://arxiv.org/pdf/2101.05120#page=10) uses $J/k_B=5.5$ K and a 5% paramagnetic contribution. The susceptibility fit gives about 5.6 K. The authors estimate an effective interchain scale of about 0.1 K and report a calculated dominant exchange near 6.8 K. An effective interchain scale does not cap the sum of all omitted interactions per spin. Neither the chain population nor its error budget can be identified with a fit fraction without further checks.

The [heat-capacity discussion and Fig. 6](https://arxiv.org/pdf/2101.05120#page=6) report a peak near $C_{\rm mag}/R=0.323$ and approximately 5.83 J/mol K at 20 K after a phonon subtraction. The printed integral has lower limit **2 K**, while the measurement extends to 0.4 K. We checked the preprint and the [accepted manuscript, PDF page 7](https://link.aps.org/accepted/10.1103/PhysRevB.103.064413#page=7). We have no original bin table or independent verification of the numerical integration window. The central value is already above the spin-half maximum $R\log 2=5.7631463\ldots$ J/mol K.

## 2. Test the literal integral before using it

Assume a fixed zero-field spin Hamiltonian, an upper bound $m$ on $C_{\rm mag}/R$, nonnegative magnetic heat and a total available heat at most $Q$ in kelvin per spin. For $0<T_a<T_b$ one has
$$
 \Delta S=\int_{T_a}^{T_b}\frac{C_{\rm mag}(T)}{T}\,dT
 \le Rm\log\frac{\min(T_b,T_a+Q/m)}{T_a}. \tag{1}
$$
This is sharp for the two scalar budgets. Place all the heat at the lowest possible temperatures at the maximum permitted rate. Moving any amount of heat to a higher temperature decreases the integral. Equivalently integrate by parts using the cumulative bound $\int_{T_a}^{T}C_{\rm mag}/R\le\min(Q,m(T-T_a))$.

Here is an independent heat ceiling for a family of models. Measure energy divided by $k_B$ in kelvin. The infinite-temperature energy of the ideal Heisenberg spin model is zero. At positive temperature its mean energy for a fixed Hamiltonian can only increase toward that reference on heating. The ground energy per spin of a long uniform antiferromagnetic chain is at least $-0.45639 J$ by the eight-site comparison below. If $J\le J_+$ and the remaining terms can lower the ground energy relative to the infinite-temperature trace by at most $b_+$ K per spin, take
$$
 Q=0.45639J_++b_+ .
$$
A bound on the total spectral diameter of all other interactions divided by spin count suffices for $b_+$. The same upper limit works if a subset of the counted spins have no ideal exchange. A temperature-dependent effective Hamiltonian, a hidden heat contribution, phonon subtraction errors, or incorrect spin counting may invalidate this argument.

| Stress test | $J_+$ | $b_+$ | $m$ | Upper increment from 2 to 20 K in J/mol K |
|---|---:|---:|---:|---:|
| Near fitted scales | 5.6 | 0.10 | 0.323 | 4.38130 |
| Larger than the magnetization fit | 6.8 | 0.35 | 0.35 | 5.18170 |
| [Worked audit](../examples/heat-audit.json) | 7 | 0.60 | 0.35 | 5.41150 |
| Wider heat peak | 7 | 0.60 | 0.40 | 5.81366 |

Even allowing 0.25 J/mol K downward on the reported number leaves 5.58 J/mol K. This exceeds the third ceiling by **more than 0.16850 J/mol K**. The last test is inconclusive. Taking 0.4 K as the lower endpoint also removes the third contradiction. This cannot distinguish a typesetting issue, other processing choices or a failure of the tested budgets. A verified positive increment would itself lower-bound total entropy, since entropy at the start cannot be negative. The particular increment tested here conflicts with the budgets. An unreported entropy baseline could matter. No endpoint result uses an inconsistency as evidence of entanglement.

## 3. A different, conditional endpoint test

The following simultaneous hypotheses are the inputs to `qr-chain/1`.

* At least a fraction $r=0.95$ of the spin halves are on the specified long chains at both endpoints. Take the limit along even periodic chains with lengths tending to infinity. The number of backbone links equals the number of backbone spins. The remaining spins can have arbitrary states and correlations. The inferred links are counted **only along the proposed strong chains**.
* At the cold point take spin temperature $T\le0.4$ K and a uniform ideal antiferromagnetic exchange $J\ge5.5$ K, with a total trial-state comparison cost $b\le0.08$ K per backbone spin as defined below. This is a stringent example. We show a range of alternatives. The temperature is the reported measurement floor, with the equilibrium interpretation as an assumption.
* At the warm point require **total spin entropy** at least 5.58 J/mol K at 20 K, including any unmeasured baseline. Treat the reported 5.83 as a candidate approximate total only under this reinterpretation. The 0.25 allowance must cover the entire downward correction including the temperature assignment and transfer from the crystal to its spins. Reading the number literally as the increment in section 2 cannot supply this premise.
* For the warm three-site conclusion, assume time reversal invariance of the aligned mean. Zero-field equilibrium with a time-reversal invariant Hamiltonian in a finite sample supports this. Check spontaneous symmetry breaking and domain selection in a bulk interpretation. The bond count and concurrence results do not need time reversal or spin rotation symmetry.

These hypotheses, suggested by different parts of one study, are sensitivity tests. They are not inferred confidence intervals. In particular a nominal 0.1 K interchain scale does not establish the 0.08 K cost.

| Cold cost $b$ in K | Cold mean $-\langle\mathbf S_i\cdot\mathbf S_{i+1}\rangle$ floor | Genuine weight floor on the cold triple mean | Fraction of physical links losing entanglement | Mean concurrence drop |
|---:|---:|---:|---:|---:|
| 0 | 0.42929 | 25.95% | 25.57% | 0.33227 |
| 0.08 | 0.40964 | 5.38% | 21.00% | 0.29298 |
| 0.10 | 0.40499 | 0.51% | 19.92% | 0.28368 |
| 0.20 | 0.38222 | open | 14.62% | 0.23813 |
| 0.30 | 0.36012 | open | 9.49% | 0.19394 |
| 0.40 | 0.33884 | open | 4.54% | 0.15138 |

All percentages and drops in this table are lower limits. At the worked cost 0.08 K, the warm three-site test tolerates a downward correction of 0.28283 J/mol K. The pair loss test still forces a positive floor for corrections below 0.48867 J/mol K. Both upper thresholds also require a physical input. The debit must first reach $5.83-R\log 2$ (about 0.066854 J/mol K). A floor that overlaps the numerical enclosure of the maximum leaves the result open. These sensitivities hold the other inputs fixed.

The measured heat window starts **above** the stated ordering temperature. The atlas also computes hypothetical cold points at 0.20 and 0.25 K. They use the same inequality on either side of the reported ordering scale. They do not demonstrate a discontinuity or locate the temperature at which the entanglement changes.

## 4. Cold bound on the mean bond energy

Write $H_0=\sum_i\mathbf S_i\cdot\mathbf S_{i+1}$ on the backbone, $N$ for the number of its spins, $g=-\langle H_0\rangle/N$ and $s_B$ for its entropy per spin in nats. Split the full Hamiltonian as $J H_0+H_E+V$ with $H_E$ on the other degrees of freedom. Choose an ideal chain trial of energy per spin at most $-a$, $a=0.44067$, and tensor it with the actual exterior marginal. The required debit is an upper bound on
$$
 \big(\langle V\rangle_{\rm trial}-\langle V\rangle_{\rm actual}\big)/N .
$$
The spectral diameter of $V$ divided by $N$ is sufficient. A verified free-energy excess per backbone spin can be added for an imperfect equilibrium state. Terms wholly in the exterior cancel. By entropy subadditivity and the Gibbs variational principle, discarding the nonnegative entropy of the trial on the chain,
$$
 g\ge a-b/J-(T/J)s_B .
$$
The dimensionless pressure $p(k)$ per spin of the eight-site periodic chain at auxiliary inverse temperature $k\ge0$ upper-bounds the long-chain pressure by the [spatial trace argument](geometry.md#columns). Relative entropy gives $s_B\le p(k)-k g$ without assuming the backbone marginal is thermal. Therefore for $kT<J$,
$$
 g\ge a-\frac{b+T[p(k)-ka]}{J-kT}. \tag{2}
$$
The bracket in the numerator is nonnegative. Use the smallest $J$ and largest $T$ and take the best of the checked rows. At $b=0.08$ the choice $k=3$ gives $g\ge0.409646837209$.

### The constants in (2)

Write $F_n$ for the ground energy of the ideal open chain of $n$ spins. For even $n\ge4$, split at lengths $n/2-1,n/2+1$ and apply the [reflected time-reversed copy inequality](geometry.md#mirror-copies). There is one matched crossing bond. It gives $2F_n\ge F_{n-2}+F_{n+2}$. The increments between successive even lengths decrease, so the limiting energy per spin is at most $(F_8-F_6)/2$. Closing large trial segments costs a vanishing amount per spin. This gives $a$ above. The other comparison, the eight-site periodic ground energy per spin, supplies the lower bound $-0.45639$ for section 2.

The [integer verifier](../tools/chain_bounds.py) handles these constants and the six-site inequality below. On an even chain rotate alternate sites by $\pi$ about $z$. The operator $M=\sum w_i P_{s,i}$, a nonnegative weighted sum of singlet projectors, then has entrywise nonnegative matrices. Its largest eigenvalue in the full space occurs in the zero-magnetization sector because an integer-spin multiplet has a representative there before rotation and the rotation preserves magnetization. The checker generates a positive integer vector by matrix powers. For $x>0$ the minimum and maximum of $(Mx)_i/x_i$ enclose the spectral radius, by row sums after diagonal similarity or iteration of entrywise bounds. All comparisons are rational. The ground energy of $\sum w_i\mathbf S_i\cdot\mathbf S_{i+1}$ is $\sum w_i/4-\lambda_{\max}(M)$.

For the pressure, trace the powers of $M$ through degree 168 with all magnetization multiplicities. Set $u=k\sum w_i$. The remainder in $\operatorname{tr}\exp(k M)$ is bounded by $2^n u^{169}/[169!(1-u/170)]$. Subtract $u/4$ from the logarithm and divide by $n$. The logarithm is enclosed by a power-of-two reduction and the series for $2\operatorname{atanh}((x-1)/(x+1))$ on $[1,2]$.

### An explicit compatible example for the endpoint bounds

The lower bounds in section 3 are simultaneously possible in the spin model. For a pure chain specimen with $J=5.5$ K and $V=0$, at 20 K the dimensionless inverse temperature is $x=0.275$. Write $p$ for the actual pressure per spin. A product of four-site open Gibbs blocks has zero magnetization on each site, so its omitted bond expectations vanish. The Gibbs variational principle gives $p(x)\ge p_{\rm open,4}(x)\ge0.698690$. The periodic comparison gives $p(1.5x)\le0.710022$. Convexity and $s=p-xp'$ imply
$$
 s\ge 3p(x)-2p(1.5x)\ge0.676026 .
$$
The result is above 5.62079 J/mol K. These calculations are verified by the same integer trace checker. The example satisfies the **total** entropy floor. It does not purport to fit the full heat curve, fix the lower integration limit or model the three-dimensional ordering.

## 5. Count the links and test the triple

For each bond let $z_i=-\langle\mathbf S_i\cdot\mathbf S_{i+1}\rangle-1/4$. A positive $z_i$ forces an entangled pair. The singlet witness gives mean concurrence at least $[2g-1/2]_+$. Bounding each $z_i$ by $1/2$ would give the same numerical floor on the **fraction** of entangled links. We can improve the count because the two ends of a strongly entangled pair are shared with other links.

Use a window of five edges and six sites. For every position,
$$
 z_i+0.262(z_{i-1}+z_{i+1})+0.012(z_{i-2}+z_{i+2})\le0.43. \tag{3}
$$
The maximum left side is at most 0.429865 by the integer matrix argument in section 4. The coefficients were selected by a numerical search, then verified at these fixed rational values. Sum (3) only over sites with $z_i>0$. Each positive $z_i$ appears with coefficient at least one. Each nonpositive term appears with coefficient at most $2(0.262+0.012)<1$. Thus the summed left side is at least $\sum z_i$. The actual entangled bond fraction is at least
$$
 f_c\ge\frac{[g-1/4]_+}{0.43}. \tag{4}
$$
No translation equivalence or simultaneous measurement of individual links is assumed. A negative $z_i$ is not evidence of separability.

For the aligned triple, use the three-site energy witness of [Gühne, Tóth and Briegel, Theorem 1](https://arxiv.org/pdf/quant-ph/0502160#page=2). Order each triple along the chain, up to reversal. If aligning frames across layers use the same rotation on all three sites of each triple. The expectation of the negative sum of its two spin dots is then $2g$. On biseparable states it is at most
$$
 B=(1+\sqrt5)/4.
$$
For the middle site split off the maximum is $1/2$. Splitting off either outer spin leaves a spin dot on the remaining pair with an added local field of magnitude $1/2$, whose minimum is $-B$ by the two-dimensional zero-magnetization block. Mixed splits obey the same bound. The unrestricted maximum is one by coupling the two outer spins to the middle spin. In any pure decomposition of the aligned triple mean the weight on genuinely entangled triples is therefore at least $[(2g-B)/(1-B)]_+$. The same lower bound applies to the fraction of physical cold triples that are genuinely entangled. A biseparable triple contributes at most $B$ to the average score and every other triple contributes at most one. This witness concerns the reduced three-spin state, even if other spins are traced out.

## 6. What the warm entropy can eliminate

Let $s$ be a lower bound on total entropy per spin, $L=\log2$ and $\Delta=(L-s)/r$. One can assign every bit of the allowed entropy deficit to the backbone. Thus the mean deficit per chain site is at most $\Delta$, even if the other spins have maximal entropy. Cutting one edge on each long ring changes a vanishing fraction of the count. By [the path lemma](entropy.md) and [the sharp local concurrence bound](amount.md), the warm entangled fraction and mean concurrence along the chains obey
$$
 f_w\le\Delta/(L-\tfrac12\log3),\qquad
 \overline C_w\le\Delta/\log(1+\sqrt2).
$$
The worked example gives $f_w\le0.16119725$ and $\overline C_w\le0.02630755$. Subtract the first from (4) to bound how many **of the same bonds** must lose their entanglement. This allows every possible overlap between the cold and warm sets. The pair mean at any fixed step along the chain is separable when $\Delta\le L-\frac12\log3$.

### Why the triple is biseparable

Write $\rho$ for the uniformly aligned warm three-spin mean. Its entropy is at least $3(L-\Delta)$. One proof uses all translates of the three-site window. Each backbone spin occurs exactly three times. In a fixed ordering, expand each window entropy by the chain rule, then condition each spin on all earlier spins of the backbone. Strong subadditivity makes this a lower bound. Each such conditional entropy occurs three times, so the window entropies sum to at least three times the backbone entropy. Alignment by permutations or local rotations preserves entropy. Concavity gives the result for the mean. This argument works for any fixed three distinct offsets along the chain, with the time reversal hypothesis required for the mean under test.

Here are two steps that convert this lower bound into a positive biseparability result.

**A ball of biseparable states.** For three spin halves assume $\rho$ is invariant under reversing all spins by the antiunitary time reversal operator. Odd Pauli products have zero mean. Write $T$ for the 27 real means of the two-site Pauli products on the three pairs. Then
$$
 q=\|T\|^2=8\operatorname{tr}\rho^2-1.
$$
We claim that **$q\le5/27$ implies biseparability**. For any real coefficient vector $w$ of length one form the operator $W$ from the same products. Select as $BC$ the pair with the largest sum $v$ of squared coefficients, at least $1/3$. Put a pure spin on the remaining site $A$ with Bloch direction $n$. The compressed $K_n=\langle n|W|n\rangle$ on $BC$ is traceless. The $BC$ terms are unchanged. The other two sets compress to local fields. Averaging over the three coordinate directions and using Pauli orthogonality gives
$$
 \mathbb E_n\operatorname{tr}K_n^2/4=v+(1-v)/3\ge5/9 .
$$
For a traceless four-dimensional Hermitian matrix with largest eigenvalue $M$, the sum of squares is at most $12 M^2$. Indeed the four differences from $M$ are nonnegative with sum $4M$. Thus some product across $A|BC$ has score at least $\sqrt{5/27}$. Mixing with its time reverse preserves that score and removes all odd moments. The convex set of two-site moment vectors of time-reversal-invariant biseparable states therefore reaches at least $\sqrt{5/27}$ in every unit direction. By the separating hyperplane theorem it contains the entire ball of that radius. The two-site vector determines the whole invariant state. This proves the claim. This specific argument uses the three-spin symmetry and allows all three bipartitions. For general separable balls see [Gurvits and Barnum](https://arxiv.org/abs/quant-ph/0302102).

**Converting purity to entropy.** For three spin halves the time reversal operator squares to $-I$. It pairs orthogonal eigenvectors of the same eigenvalue. Write the eight eigenvalues as two copies of $p_i/2$ for $i=1,2,3,4$. The $p_i$ form a probability vector, $q=4\sum_i p_i^2-1$ and the entropy deficit $3L-S(\rho)=\sum_i p_i\log(4p_i)$. For $q\ge5/27$ the least possible deficit occurs at equality, by mixing toward the uniform vector. No probability can vanish there since that would require $q\ge1/3$. At the constrained extremum $\log p_i$ is affine in $p_i$ by Lagrange multipliers. There can be only two distinct values. If $k$ entries take the larger one, their total is
$$
 x_k=\frac{k+\sqrt{k(4-k)\,5/27}}4,\quad
 d_k=x_k\log(4x_k/k)+(1-x_k)\log[4(1-x_k)/(4-k)] .
$$
Take the minimum over $k=1,2,3$. The [rational code](../quantum_ruler/vanadate.py) rounds $x_k$ down toward $k/4$ before lower-bounding the logs. The minimum is above **0.08202976624**. In the worked example $3\Delta\le0.06956033502$. The warm triple mean is consequently biseparable. No claim of full three-site separability follows. Unlike the change in the bond count, a change of this averaged triple does not locate a particular triple whose status changed.

## How a measurement can settle it

1. Publish the magnetic heat bins from 0.4 K to 20 K and the baseline below the first bin. Specify the integration code, the temperature of the first included sample and whether a constant was added. Use independent phonon or nonmagnetic reference checks. A **lower** total entropy limit of 5.55 J/mol K would already suffice for the warm triple criterion at $r=0.95$.
2. At the cold point, measure the equal-time spin correlation along the strong direction on an oriented crystal, including its absolute normalization, missing spectral weight and orientation assignment between layers. A mean negative dot above $(1+\sqrt5)/8\approx0.40451$ directly tests the triple. For a pair loss alone it is enough that $g>1/4+0.43 f_w^{\rm upper}$. With 5.58 J/mol K this means $g>0.31932$. A direct bound avoids the cold exchange transfer in (2).
3. Test time reversal or bound odd moments on the warm aligned marginal. The two-spin results survive the removal of this hypothesis. If seeking a change **on crossing the ordering transition**, obtain these inputs at temperatures bracketing 0.25 K. The 20 K result cannot localize a boundary.

## Reproduce

```sh
python3 -S -m quantum_ruler verify examples/heat-audit.json reports/heat-audit.json
python3 -S -m quantum_ruler verify examples/vanadate.json reports/vanadate.json
python3 -S -m tools.chain_bounds
python3 -m unittest tests.test_vanadate -v
```

The first contract, `qr-heat-audit/1`, tests an **increment** with upper heat and exchange budgets. The second, `qr-chain/1`, uses a **total** entropy floor at the warm point and a lower exchange at the cold point. They can be run independently. The [finite matrix tests](../tests/test_vanadate.py) check the ring and path constants, the pair count, all three cuts of the witness, time reversal, the supporting-direction proof and the heat integral.
