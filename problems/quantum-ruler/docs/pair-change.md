# When did the same bonds lose their entanglement?

A drop in **amount** and a change to **zero** answer different questions. The distinction survives a temperature scan even if the largest reported pair correlation is almost perfect.

* **Amount.** For the [copper nitrate data and calibration assumptions](#the-measured-input-and-its-limits), suppose every warm pair is invariant under common spin rotations. The pairs can be different. The mean concurrence must decrease by at least **0.082465** from the coldest point to the warmest. At least 8.24% of the matched sampling weight must experience a decrease. The mean can decrease while all the originally entangled pairs remain entangled.
* **Loss.** Suppose instead that a future measurement bounds the root mean square deviation of the warm correlation tensors from one common isotropic tensor by **2%** of that tensor's norm and local spin means vanish. At least **24.20%** of the matched sampling weight must go from entangled to separable. The sharp tolerance for any such positive floor is about **7.459%**. The archive does **not** establish this tensor condition.
* **Counterexample.** Two populations of individually rotation-invariant pairs fit the same seven bands and cold calibration while retaining exactly the same entangled identities at both endpoints. Their relative spread is slightly above that boundary. Resolving just the bulk average tensor would miss the variation.

These are independent tests. Neither requires a thermal Hamiltonian. A separate [thermal transfer](series.md) uses a warm Hamiltonian without the cold calibration. Every percentage here is a fraction of sampling **weight**. Equal weights turn it into a fraction of physical bonds. The word “loss” means the initial pair marginal was entangled and the final pair marginal is separable. There is no statement about the intermediate trajectory, the spins' correlations with the rest of the crystal, or a thermodynamic singularity.

[Calculator](../quantum_ruler/pair_change.py) · [Design input](../examples/pair-change.json) · [Report](../reports/pair-change.json) · [Tensor example](../examples/tensor.json) · [Tests](../tests/test_pair_change.py)

## The measured input and its limits

Use a fixed matching of spin halves with weights $w_i\ge0$ summing to one. For one pair write $g=-\langle\mathbf S_A\cdot\mathbf S_B\rangle$ and $p=1/4+g$ for its singlet probability. A row measures the weighted mean of $g$. Individual $g$ can be negative. Write $[l_j,h_j]$ for intervals of the reported **positive mean** magnitudes in the [seven-temperature file](series.md#1-fix-the-physical-meaning-of-the-table), using twice the listed errors. Multiply by a common unknown gain $s>0$. At the last point allow a relative gain error $d$ so its scale can lie in $s[1-d,1+d]$. The central case uses $d=0$.

Use a separate lower bound $a=0.50$ on the first physical mean. This needs a total absolute error no larger than 0.40 on the reported 0.3 K dot product of $-0.9(2)$ in [Xu et al.](https://arxiv.org/pdf/cond-mat/9908201#page=5). The central value is unphysical. This is a sensitivity analysis under simultaneous bands, sample transfer and common sampling. The two data products need not be statistically independent. The error caps have no asserted coverage probability. Without the anchor or another scale constraint, choosing a small positive gain makes the entire series compatible with separable pairs.

For a final row $n$, the entire feasible gain interval from the mean bands and the physical range is
$$
 \frac a{h_0}\le s\le
 \frac{3/4}{\max(l_0,\ldots,l_{n-1},(1-d)l_n)} .
$$
At $a=0$ the left endpoint is only a limit. Empty intersections are inconsistent. Define
$$
 f(s)=[2\max(a,s l_0)-1/2]_+,\qquad
 y(s)=\min(3/4,s(1+d)h_n).
$$
The cold mean concurrence and the weight on entangled cold pairs are each at least $f(s)$ by the singlet witness. The largest possible mean warm magnitude is $y(s)$. These extremes are compatible. To attain the first, for positive $f$ take singlets on weight $f$ and rotation-invariant pairs with $g=1/4$ on the rest. For $f=0$ use uniform separable rotation-invariant pairs at the required mean. All intermediate rows can use independent rotation-invariant pair states. Nothing requires a continuous evolution between the measured rows.

## 1. A sharp decrease in mean concurrence

If a pair is invariant under common spin rotations, its concurrence is $[2p-1]_+\le p$. It suffices to assume just $C_i\le p_i$ on all but at most weight $\epsilon$ of the warm pairs. The other warm pairs may be arbitrary. Hence the largest possible warm mean concurrence at the given gain is
$$
 u(s)=\min(1,1/4+y(s)+\epsilon).
$$
Put singlets on weight $1/4+y(s)$, maximally entangled triplet vectors on as much of the remaining weight as the exception budget allows and the uniform triplet mixture elsewhere. This proves sharpness. The minimum mean decrease is $\min_s(f(s)-u(s))$, attained at an endpoint or a kink since both functions are piecewise linear. Its positive part is also the sharp lower limit on the weight of pairs with **strictly smaller** concurrence. Indeed a decrease is at most one and the two sets of unit-concurrence pairs in the constructions can be nested. If the cold mean is at most $1/4$, its concurrence can be uniformly zero.

For the common-gain case the minimizing scale is $s=0.50/l_0\approx0.6967593$. Here $f=0.50$ and $u\approx0.4175347$ without exceptions. Even **simultaneously** allowing a 10% warm gain drift and 5% exceptional sampling weight leaves a mean decrease exceeding 0.01571. Spin rotation symmetry is a hypothesis about each nonexceptional marginal. Symmetry of a bulk average is insufficient.

## 2. Sharp warm-state bound without rotational invariance

Let $P$ be the singlet projector. Write
$$
 W_y=(1/4+y)P+(1/4-y/3)(I-P).
$$
This is the rotation-invariant state at mean negative dot $y$. The purity of a state is the sum of the squared eigenvalues. The squared Hilbert–Schmidt norm of a matrix is the sum of squared absolute entries. For any collection of warm pair marginals $\rho_i$ with weighted mean magnitude $y$, define
$$
 B=\sum_i w_i\|\rho_i-W_y\|_2^2
   =\sum_i w_i\operatorname{tr}\rho_i^2-\frac14-\frac43 y^2. \tag{1}
$$
The equality uses the fixed mean singlet probability in the cross term. This quantity sees both variation between pairs and deviations from spin rotation symmetry. It uses the mean of the purities of the separate marginals. Taking the purity of the averaged marginal loses information.

**Theorem.** At $0\le y<1/4$ the infimum of $B$ among samples with at least weight $x$ of entangled warm pairs is
$$
 \Phi(x,y)=
 \begin{cases}
 \dfrac{x(1-4y)^2}{12(1-x)} & x\le4y,\\[4pt]
 \dfrac{x-16y^2}{12} & x\ge4y.
 \end{cases} \tag{2}
$$
For $x>0$ this is an infimum only. At $y=1/4$ the infimum is zero, likewise strict for positive $x$. At $y>1/4$ identical entangled pairs can already have zero excess.

### Proof

For any single pair with magnitude $g$, the least possible purity is $1/4+4g^2/3$ by averaging over common rotations. An entangled two-qubit pair additionally has purity **strictly above $1/3$**. By the [two-qubit partial transpose criterion](https://arxiv.org/abs/quant-ph/9605038) a negative eigenvalue of the partial transpose is necessary for entanglement. The other three eigenvalues then sum to more than one. Cauchy–Schwarz bounds their sum of squares below by more than $1/3$. Partial transpose preserves that sum of squares for the whole matrix.

Let weight $x$ be entangled, with group means $g_E,g_R$ on the entangled and remaining pairs. By convexity the average purity is at least
$$
 \frac14+\frac43\{x\max(1/16,g_E^2)+(1-x)g_R^2\}.
$$
For $x\ge4y$ the minimum of this expression occurs at $g_E=y/x$, $g_R=0$. For $0<x<4y$ it occurs at $g_E=1/4$, $g_R=(y-x/4)/(1-x)$. To see this, below $1/4$ the remaining mean moves toward zero as $g_E$ increases to the boundary, and above $1/4$ the weighted quadratic increases as $g_E$ moves farther from $y$. Subtract the purity of $W_y$. The result increases with the required fraction. For $x>0$ the equality conditions require the entangled group to have purity exactly $1/3$, which is impossible. The endpoint $x=0$ is attained by the uniform separable state.

For sharpness, when $0<x<4y$ put $W_{1/4+\eta}$ on the first fraction and $W_{(y-x(1/4+\eta))/(1-x)}$ on the rest for arbitrarily small positive $\eta$. When $x\ge4y$, $x>0$, rotate the first state's singlet axis by a one-spin unitary so its actual singlet probability is $1/4+y/x$. This is possible since the probability varies continuously from the smallest triplet eigenvalue to the largest eigenvalue of $W_{1/4+\eta}$. For example vary a local diagonal phase to move the maximally entangled eigenvector from the singlet to an orthogonal triplet. Put the maximally mixed state on the rest. These give exactly the required mean and approach (2). All use zero local moments. Products across the disjoint matched bonds realize the specified marginal states together. Sharpness permits arbitrarily divisible weights or their macroscopic limits. Known finite counts or additional lattice constraints can make a stronger bound possible.

### Identical or heterogeneous pairs

For an excess ceiling $B\le b$ and $0\le y<1/4$, inverting (2) gives the sharp supremum of entangled weight
$$
 E(b,y)=
 \begin{cases}
 \dfrac{12b}{12b+(1-4y)^2} & 3b\le y(1-4y),\\[4pt]
 \min(1,12b+16y^2) & 3b\ge y(1-4y).
 \end{cases}
$$
This is nondecreasing in both inputs. At $y=1/4$ it is zero for $b=0$ and one otherwise. For $y>1/4$ it equals one. If **all warm pairs are identical**, only fractions zero and one are possible. For $y\le1/4$ all such pairs are separable whenever $b\le 1/12-4y^2/3$. The rotated examples prove this boundary is sharp too.

## 3. Solve the scale uncertainty once for both endpoints

Allow a single combined budget
$$
 b(y)=a_0^2+\tfrac43 r^2 y^2
$$
in (1), with $a_0,r\ge0$. The absolute allowance $a_0$ and relative allowance $r$ are explained below. The sharp infimum of sampling weight entangled at the cold point and separable at the warm one is
$$
 L=\inf_s [f(s)-E(b(y(s)),y(s))]_+. \tag{3}
$$
This follows by nesting the populations in the constructions above. We can place as much as possible of the warm entangled set inside the cold one. The result also holds if all warm pairs must be identical, using the binary version of $E$. The code reports the infimum separately from whether **every** sample has a strictly positive loss. At equality with (2) each sample can have some loss even if no positive common floor is possible.

For the worked case $r=0.02,a_0=d=0$ the lowest cold fraction is 0.50 while the highest warm fraction is about 0.73238. Subtracting separately optimized values would give no result. Those extremes require different gains. With a single common gain (3) gives
$$
 0.2420213181\le L\le0.2420213182 .
$$
The constructions optimize over the specified information only. If a particular experiment supplies further tensor boxes, its feasible subset may be smaller.

### An exact numerical decision

To certify $L\ge t$ for positive $t$, put $x=f(s)-t$ and require $x\ge0$ and $b(y)\le\Phi(x,y)$ at **every** gain. For $t=0$ and strictly positive cold floor, the same comparison tests whether some loss is unavoidable. Handle $y\ge1/4$ directly as above. Split the gain interval at the kink of $f$ and at $x=4y$ on each affine piece. In the two cases of (2), test the signs of
$$
 x(1-4y)^2-12b(y)(1-x),\qquad x-16y^2-12b(y).
$$
These polynomials have degree at most three. For $P(s)=a_3s^3+a_2s^2+a_1s+a_0'$ with $a_3>0$, let $\Delta=a_2^2-3a_3a_1$. When $\Delta>0$, the only candidate interior minimum is $s_*=(-a_2+\sqrt\Delta)/(3a_3)$. Its value times $27a_3^2$ equals
$$
 2a_2^3-9a_3a_2a_1+27a_3^2 a_0'-2\Delta^{3/2}.
$$
Check location and sign by rational comparisons and squaring with sign guards. Endpoints and lower-degree cases are elementary. The program uses bisection on an integer grid to enclose the sharp infimum to $10^{-10}$. It also computes the critical absolute or relative allowance with the other set to zero.

| Warm gain drift | Absolute RMS boundary | Relative RMS boundary | Relative boundary if identical warm pairs |
|---:|---:|---:|---:|
| none | 0.02127562 | 7.45919% | 15.59672% |
| 0.5% | 0.01247663 | 4.35252% | 11.89909% |
| 1% | 0.00367764 | 1.27660% | 6.43624% |
| 1.3% | no guarantee | no guarantee | no guarantee |

These are rounded sensitivities. Use the exact report for decisions. The sharp boundary pertains to the combined spread constraint alone. It is not an estimated property of the sample.

### An explicit near-boundary sample with no loss

For the archived bands set $s=(3/4)/\max_j l_j$ and $x=2s l_0-1/2\approx0.97440273$. Use $W_{3/4}$ on fraction $x$ and $W_{1/4}$ on the rest at the cold point. At the warm point use $W_{0.2500001}$ on **the same** fraction $x$ and $W_{(s h_n-0.2500001x)/(1-x)}$ on the rest. For the middle rows use $W_{s l_j}$ uniformly. Every endpoint and intermediate mean lies inside its band. The warm excess is below 0.000452683. The root mean square is below 0.0213. The two populations are internally rotation invariant, but the average conceals the difference between them. See `pair_change.no_loss_example` in the [atlas record](../reports/atlas.json).

## 4. A measurable tensor criterion

Express a pair state in Pauli coordinates. Let $u_i,v_i$ be the one-spin Bloch vectors and $(T_i)_{ab}=\langle\sigma_A^a\sigma_B^b\rangle_i$ in a common physical spin frame. Then $y=-\sum w_i\operatorname{tr} T_i/4$. Pauli orthogonality gives
$$
 B=\tfrac14\sum_i w_i
 \left(\|u_i\|^2+\|v_i\|^2+\|T_i+\tfrac43 yI\|_F^2\right).
$$
A sufficient $a_0$ bounds half the root mean square combined one-spin norm. Time reversal invariance of each pair would give zero, but a vanishing **bulk** magnetization alone does not. For $y>0$ a sufficient $r$ bounds
$$
 \left(\frac{\sum_i w_i\|T_i+4yI/3\|_F^2}{16y^2/3}\right)^{1/2}.
$$
This ratio cancels a common positive tensor gain. The absolute scalar anchor is still needed in (3).

**Why local moments matter even for a perfect tensor measurement.** Take the largest allowed common gain and let $y=s h_n=0.24701365\ldots$. On equal weights of the warm bonds choose
$$
 W_y\pm0.1(|00\rangle\langle00|-|11\rangle\langle11|).
$$
Both states are positive since $1/4-y/3>0.1$. Each has precisely the correlation tensor of $W_y$. Their local moments cancel on averaging. Yet each has a negative partial-transpose principal minor $(1/4-y/3)^2-0.01-(2y/3)^2<0$. Thus every warm bond can be entangled even with zero tensor spread and zero bulk magnetization. The [matrix test](../tests/test_pair_change.py) checks all nine tensor entries for both signs. The allowance $a_0$ matters separately.

**A proposed measurement.** Resolve the full spin tensor at the intradimer displacement for each crystallographic or otherwise identifiable class. A single-crystal polarized neutron experiment would need sufficient nonparallel scattering vectors and polarization channels to invert the magnetic projections, including off-diagonal and possible antisymmetric terms. Carry uncertainty in those projections, the $g$ tensor, backgrounds, other displacements, missing energies, form factor and absolute spin frame through to simultaneous component bounds. This is a specification for a reduction. No claim is made that existing unpolarized scattering can supply those inputs.

For class means $T_j$ with total class weights $W_j$, the resolved relative squared term is
$$
 \frac{3\sum_j W_j\|T_j\|_F^2}{(\sum_j W_j\operatorname{tr}T_j)^2}-1.
$$
The denominator before squaring must have fixed negative sign. The maximum over entrywise intervals occurs at a vertex. For any convex combination, divide the weighted tensor vector by minus its mean trace. This is a convex combination of the corresponding vertex vectors with coefficients reweighted by minus their traces. Its squared norm cannot exceed the maximum. For off-diagonal entries independently choose the endpoint of largest magnitude. The code enumerates the remaining diagonal choices for up to five classes.

Unresolved variation **within** classes adds in quadrature by the variance decomposition. It must be independently bounded in the same relative units. For example, use independent structural and spectroscopic checks of disorder or a justified equivalence assumption within each class. Treating every microscopic state as equal to its class average without support can give a false verdict. Alternatively, site-resolved platforms can estimate mean pair purity by measuring the swap on two independent copies of the *same* pair label and then averaging. Substituting independent labels would instead estimate purity of the mean state.

The [prospective two-class example](../examples/tensor.json) has diagonal centers $-1.005,-0.995$ with half-width 0.006 and off-diagonal half-width 0.005 centered at zero. All entries share one arbitrary scale. The [checked resolved squared term](../reports/tensor.json) is at most 0.000171. An additional within-class relative RMS of at most 1% gives $r\le0.01646208$. With zero local means this meets the 2% target. Feeding the actual upper limit 0.016462077634 into (3) gives a stronger **32.47%** lower bound on sampling weight that loses entanglement. We do not claim that this is optimal given the full component boxes. These are illustrative component tolerances and a separate assumption about hidden variation. They were not measured in the source archive.

## Replay

```sh
python3 -S -m quantum_ruler analyze examples/tensor.json
python3 -S -m quantum_ruler verify examples/tensor.json reports/tensor.json
python3 -S -m quantum_ruler analyze examples/pair-change.json
python3 -S -m quantum_ruler verify examples/pair-change.json reports/pair-change.json
python3 -m unittest tests.test_pair_change -v
```

`qr-tensor/1` uses row-major Pauli tensors in one spin frame. The outputs `relative_rms` and `absolute_rms` can be used as upper limits in `qr-pair-change/1` for the same sampling scheme. In the latter contract the temperature intervals are increasing and disjoint. Use normalized magnitudes before gain, an absolute first-row lower bound `cold_anchor`, and the relative drift allowance for the final row only. A zero anchor permits arbitrarily small gains. Set `identical_warm_pairs` only with independent justification. The extremal samples are mathematical constructions, separate from the experimental input.
