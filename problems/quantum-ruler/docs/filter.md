# A field can hide an unavoidable structure

At strictly positive temperature, a uniform field coupled to a conserved spin component multiplies a **finite** Gibbs operator on both sides by a product of invertible one-site filters. A state cannot cross in or out of the class of mixtures of independent legs by this operation. No lower bound on the **amount** of entanglement survives from invertibility alone.

There is a thermodynamic-limit pitfall. The filter on a whole crystal becomes singular as the volume grows. A sequence of entangled states can converge to a product. We instead construct a **finite** filter whose Zeeman compensation changes gradually at each end. It proves a local obstruction to leg separability that survives the limit, with an explicit, possibly very small, weight.

[Calculator](../quantum_ruler/field_filter.py) · [40 T example](../examples/field-filter.json) · [Report](../reports/field-filter.json) · [Matrix checks](../tests/test_field_filter.py) · [Warm decomposition](hot-legs.md)

## A concrete prediction and its limit

Use the uniform two-exchange spin-half model of [DIMPY](thermal.md), with no anisotropy or interladder terms. Take the field along the $a$ axis with the [resonance calibration](sweep.md#what-is-known-for-dimpy) $2.125\le g_a\le2.135$. Use the same positive spin temperature for the entire equilibrium state. These are hypotheses. The field examples extrapolate a model. No neutron or magnetization run is claimed to have measured a microscopic factor.

| Temperature | Field | Rungs in a required rectangle | Size of a sufficient finite window in rungs |
|---:|---:|---:|---:|
| 70 mK | 40 T | 1 | 7,120 |
| 70 mK | 40 T | 24 | 18,704 |
| 70 mK | 40 T | 167 | 2,542,438 |
| 1.5 K | 40 T | 12 | 118,972 |
| 2.73 K | 40 T | 1 | 9,711,432 |

For **each** row consider the original reduced state on a window of the stated size in the periodic bulk limit. In every pure-state ensemble, some positive weight must put all spins of a consecutive rectangle of the reported length in one product factor. Other spins in that window may also belong to it. Its position may vary. The reduced state of the rectangle alone need not be entangled. These are sufficient window sizes, not minimum sizes.

In the 167-rung example the 5,084,876-spin window is at trace distance at most $5.084876\times10^{-74}$ from a fully polarized product. Even an optimal collective measurement of independent copies would require **over $4.5\times 10^{73}$ copies** to distinguish those two possibilities with 95% success at equal prior probabilities. The exact support condition is extraordinarily fragile. It cannot substantiate experimental detection at these settings.

The model has a second, distinct result. At every temperature at least 46.1 K the two whole legs are [separable](hot-legs.md). The two proofs force a change of classification between the cold and warm regimes. They leave the intermediate temperatures open. The statements concern positive temperature. At zero temperature the polarized ground state above saturation is a product. The limits of zero temperature and invertible filtering cannot be interchanged.

## 1. What holds exactly for a finite crystal

Write $J$ for the leg exchange in meV, $H$ for the zero-field Hamiltonian in energy units, $M=\sum_i S_i^z$, $b=g_a\mu_B|B|$ for the Zeeman energy per unit of spin, $\theta=k_BT$ and $\beta=1/\theta$. Choose the spin coordinate along the field. If $[H,M]=0$, then
$$
 e^{-\beta(H-bM)}=e^{\beta bM/2}e^{-\beta H}e^{\beta bM/2}.
$$
The factors on the two sides are tensor products of nonsingular single-spin matrices. Each maps every pure product partition to the same partition, with a new positive normalization. Applying its inverse proves equivalence for the **existence** of decompositions over any allowed collection of partitions. Finite positive temperatures, spatially uniform coupling and the commutator condition matter. Anisotropies that violate the conservation law or fields that change other terms in the Hamiltonian can change the answer.

Partial traces need not preserve this equivalence. A filter on a discarded system changes the reduced state. Thus measurements of particular pairs, magnetization and the size of a certified lower bound can change strongly with field.

## 2. A local comparison that does not commute

The following matrix inequality lets us replace a global filter by a finite one. For finite Hermitian matrices $A,K$ define
$$
 X=e^{K/2}e^Ae^{K/2},\qquad
 \sigma=X/\operatorname{tr}X,\qquad \tau=e^{A+K}/\operatorname{tr}e^{A+K}.
$$
Let $D(\sigma\Vert\tau)=\operatorname{tr}\sigma(\log\sigma-\log\tau)$ be relative entropy in nats. Then
$$
 0\le D(\sigma\Vert\tau)\le
 \operatorname{tr}\sigma\left[\tfrac12(e^{K/2}A e^{-K/2}+e^{-K/2}A e^{K/2})-A\right]. \tag{1}
$$

**Proof.** Let $|i\rangle$ diagonalize $A$ with eigenvalues $a_i$. Define $w_i=\langle i|e^K|i\rangle$ and $|\phi_i\rangle=e^{K/2}|i\rangle/\sqrt{w_i}$. The two states $\sigma$ and $e^K/\operatorname{tr}e^K$ are mixtures of the same projectors on $\phi_i$, with probabilities $p_i=e^{a_i}w_i/\operatorname{tr}X$ and $q_i=w_i/\operatorname{tr}e^K$. Joint convexity of relative entropy bounds their relative entropy by $\sum p_i\log(p_i/q_i)$. Hence
$$
 D(\sigma\Vert\tau)\le
 \sum_i p_i a_i-\operatorname{tr}\sigma A+
 \log\frac{\operatorname{tr}e^{A+K}}{\operatorname{tr}X}.
$$
The logarithm is nonpositive by the Golden–Thompson inequality. The real number $\sum p_i a_i$ equals $\operatorname{tr}\sigma e^{K/2}A e^{-K/2}$. Take the Hermitian part to obtain (1).

For completeness, two ways to check the matrix inequalities used here are as follows.

* For positive definite matrices, $D(R\Vert S)$ equals the quadratic form of $-\log(L_S R_R^{-1})$ on $R^{1/2}$ in the Hilbert–Schmidt inner product. Here $L$ and $R$ with subscripts mean left and right multiplication. For $R=\sum R_i$, $S=\sum S_i$ compress the direct sum of these positive operators $L_{S_i}R_{R_i}^{-1}$ by the isometry $U:X\mapsto\bigoplus X R^{-1/2}R_i^{1/2}$. Its compression is $L_S R_R^{-1}$. The inverse of a compression is bounded above by the compression of the inverse by a Schur complement. Integrate this inequality for the resolvents to get $-\log(U^\dagger T U)\le U^\dagger(-\log T)U$. Evaluate on $R^{1/2}$ and regularize by continuity. This gives the mixture inequality for the projectors above. Nonnegativity for equal traces follows from $-\log s\ge1-s$.
* Write $A^{(n)},K^{(n)}$ for sums over $n$ independent copies. Pinch $e^{A^{(n)}}$ onto the eigenspaces of $K^{(n)}$. The positive input is bounded by the pinched matrix times the number of distinct eigenvalues, at most $(n+1)^{\dim K}$. This follows by Cauchy–Schwarz on the blocks. Apply the operator-monotone logarithm, add $K^{(n)}$ and take the trace exponential, which is monotone by eigenvalue comparison. The pinched matrix commutes with $K^{(n)}$ and its trace against $e^{K^{(n)}}$ is unchanged. Take $n$th roots and send $n$ to infinity. This gives the stated Golden–Thompson bound. Log monotonicity follows by the same inverse integral.

## 3. Compensate the field on a finite interval

Take an even core of $m\ge16$ consecutive columns of a much larger periodic ladder. Let $s_i=1$ on the core, decreasing on each side by $1/L$ per step until it reaches zero, and zero beyond. This uses $m+2(L-1)$ columns. Write $M_i=S_{i,A}^z+S_{i,B}^z$. Apply the contraction
$$
 F=\exp\!\left[-\tfrac{\beta b}2 \sum_i s_i(M_i+I)\right].
$$
This is a product of one-site operations with nonzero success probability at least $\exp[-2\beta b(m+L-1)]$. Its conditional output has the form $\sigma$ from (1) with $A=-\beta H$ and $K=\beta b\sum_i(1-s_i)M_i$. Only horizontal spin-exchange terms at a change of $s_i$ contribute to (1).

On one such bond the hopping part is $(S_i^+S_{i+1}^-+S_i^-S_{i+1}^+)/2$, of norm $1/2$. Conjugation by $e^{K/2}$ multiplies the two directions by reciprocal exponentials. Taking the Hermitian part multiplies both by $\cosh(\beta b/(2L))$. Each ramp has $L$ steps and each step has two leg bonds. Thus
$$
 D(\sigma\Vert\tau)\le\beta J G,\qquad
 G=2L[\cosh(\beta b/(2L))-1].
$$
The reference $\tau$ is the thermal state with the **spatially varying** field, zero on the core. There is no assumption that applying the local filter gives $\tau$ exactly.

## 4. Recover a zero-field energy test in the core

For a state $\rho$ let $\mathcal F(\rho)=\langle H_\mathrm{ref}\rangle_\rho-\theta S(\rho)$, where $H_\mathrm{ref}=-(A+K)/\beta$. The relative entropy comparison means that $\mathcal F(\sigma)$ exceeds its minimum by at most $JG$. Split the reference Hamiltonian into a zero-field periodic core, the exterior and an error term removing the two artificial closing bonds and restoring four bonds to the exterior. Its spectral diameter is at most $6J$. The two cuts should have distinct exterior neighbors, which holds on all sufficiently large rings.

Use the [trial state](thermal.md#a-state-we-can-actually-prepare-mathematically) on the periodic core tensored with the actual exterior marginal of $\sigma$. Compare free energies, discard the trial entropy and apply entropy subadditivity to $\sigma$. The exterior contributions cancel. With $u$ the energy of the periodic core per spin divided by $J$, $s$ its entropy per spin and $t(r)$ the zero-field trial value in the same units, this gives
$$
 u-\frac{\theta}{J}s\le t(r)+\frac1m+\frac{6+G}{2m}. \tag{2}
$$
The $1/m$ is the cost of closing the trial segment. The last term includes the physical cuts and compensation. The resulting test on $\sigma$ uses the actual reduced core state and the actual periodic-core operator, even though these two need not form a thermal pair.

The [pressure comparison](thermal.md#entropy) bounds $s$ by $p_a(r)+a u$ at an auxiliary dimensionless inverse temperature $a$. Apply the same two ratio intervals, trials and pressure rows as in the [zero-field checker](../quantum_ruler/geometry.py). If the bulk energy excess over the ground comparison is at most $\delta$ at zero field, reusing the chosen rows in (2) adds at most
$$
 \frac{4+G/2}{m d},\qquad
 d=\min_{\rm chosen}\{1-a k_BT/1.36\}>0
$$
with $k_B$ rounded upward in meV/K. The program also recomputes the finite certificate, giving an excess $\delta_m$ no larger than this relaxed bound.

In the [rectangle theorem](geometry.md#shape-theorem) write $\gamma_h$ for the coefficient of the energy excess in the probability bound for a run of $h$ whole rungs. It equals the reciprocal of the split-rung cost for $h=1$. For larger $h$ add $\max(8,h-1)$ divided by the mean of the two end costs. A periodic core has at most $h-1$ starting positions that would cross the artificial bond. Discard them even if they are all successful. The mean fraction of genuine physical starts, normalized by $m$, is bounded below by
$$
 P\ge 1-\gamma_h\delta_m-\frac{h-1}{m}. \tag{3}
$$
For a fixed field and positive temperature, every strict bulk bound $1-\gamma_h\delta>0$ survives by choosing $L$ finite and $m$ large enough. The software uses a simple choice. Write $v$ for an upper bound on $\beta b$, $a_0=\gamma_h/[d(1-\gamma_h\delta)]$. Set $L$ to at least $1,v/2,v\sqrt{a_0/8}$ and bound $\cosh x-1$ above by $x^2/[2(1-x^2/12)]$ at $x=v/(2L)\le1$. The latter follows by comparing successive Taylor terms. Choose $m$ even and greater than twice
$$
 a_0(4+G/2)+(h-1)/(1-\gamma_h\delta).
$$
This retains at least half the bulk margin. The choice is sufficient without any size optimization.

The filter and the subsequent trace can be applied to any pure ensemble of the original finite window. For the trace, resolve the discarded systems in a tensor product basis. Neither operation can join distinct factors in a pure component. Weighting (3) by the success probability gives a lower limit in **every original decomposition**. Filter success on each component is at most one. This is why a component with a shared rectangle must already exist. The bound uses only a finite window and is uniform in the larger period. The filtered energy and normalization are continuous in the window state, with the denominator bounded away from zero at fixed settings. Therefore the proof holds in every local limit of these periodic Gibbs states.

## 5. Why the effect can be inaccessible

In a field exceeding the exchange scale, let $\Delta=b-2J-J_\perp>0$ and let $p$ be the probability that a spin points opposite the field. Translation and leg exchange give the same probability at every site. Relative to the fully polarized vector, a bond of exchange $j$ contributes $-jP_s$. The singlet projector is bounded by the sum of the two down-spin projectors. Thus the energy per spin exceeds the polarized value by at least $\Delta p$.

Free energy comparison with the polarized vector and the binary entropy bound on each site give
$$
 \Delta p\le\theta H_2(p)\le\theta p(1-\log p),\qquad
 p\le \exp(1-\Delta/\theta).
$$
For the original, unfiltered window of $n$ spins, a union bound makes its overlap with the all-up product at least $1-np$. The uniform Gibbs state commutes with every global rotation about the field. Tracing out the exterior leaves invariance under such rotations on the window. The all-up vector is alone in its magnetization sector, so it is an eigenvector of the window state, with eigenvalue $a\ge 1-np$. For $N$ independent copies the trace distance from the corresponding product is **exactly** $1-a^N$, by subtracting the two diagonal probability distributions in the eigenbasis. This reasoning also holds in the local limit.

With equal prior probabilities the optimal binary decision succeeds with probability $(1+D)/2$ for trace distance $D$. Thus at least 95% success requires $a^N\le 0.1$. If $np\le q<1$ with $q>0$, we get
$$
 N\ge\frac{\log 10}{-\log(1-q)}\ge \frac{(1-q)\log 10}{q}.
$$
The last inequality follows by bounding the integrand $1/(1-x)$ on $[0,q]$. Even the weaker union bound gives $Nq\ge0.9$.

At 40 T the lower Zeeman energy exceeds the largest exchange scale by 1.120055 meV. At 70 mK the down-spin bound is below $10^{-80}$. Taking $q=5{,}084{,}876\times10^{-80}$ in this inequality gives the copy bound above. The [worked example](../reports/field-filter.json) has $m=2,259,758$, $L=141,341$ and $P\ge0.002265376512$ **after filtering**. The conservative success lower bound is $10^{-1709115237}$. This last number is a lower bound on the hypothetical filter's success, not an estimate of laboratory yield. The independent discrimination limit uses the unfiltered state and applies even to a collective measurement. It concerns detecting the state from copies of the specified window. It does not restrict inference based on trusting a Hamiltonian or probing other observables at different fields.

## Reproduce

```sh
python3 -S -m quantum_ruler analyze examples/field-filter.json
python3 -S -m quantum_ruler verify examples/field-filter.json reports/field-filter.json
python3 -m unittest tests.test_field_filter -v
```

The input `qr-field-filter/1` takes a fixed positive spin temperature, the magnitude of a common field and the target number of rungs. The profile fixes the exchange, $g$ and conversion intervals. It does not estimate those quantities from the counts. Decimal exponents are reported as integers. An upper exponent $k$ for distance means at most $10^{-k}$, a lower exponent $l$ for copies means at least $10^l$, and a success lower exponent $s$ means probability at least $10^{-s}$. An exponent of zero on the distance or copy output gives only the trivial bound. Logarithm bounds use $\log(10)=3\log 2+\log(5/4)$ with a positive series and geometric tail.
