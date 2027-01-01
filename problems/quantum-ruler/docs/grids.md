# A distance test with alternating momentum grids

Can twelve momentum settings rule out entanglement confined to five lattice spacings? The answer can be yes, even with an unknown common gain and even if **every two-site marginal at the targeted separations is separable**. This chapter gives the test, its exact ambiguity, and a physical positive control.

## The intermediate quantity

Label each spin by an integer coordinate $x_i$. It can be the nearest-neighbor index on a line, the projection onto a crystallographic translation, or a binary indicator for a designated side of a cut. Take $N$ spins and a fixed spin component. At momentum $q$, use the two Hermitian quadratures of

$$
O(q)=\frac1{\sqrt N}\sum_i e^{i(qx_i+\phi_i)} S_i.
$$

The additional phases $\phi_i$ are fixed as the grid shifts. Write $S(q)$ for the sum of the two second moments, and $F(q)$ for one quarter of the sum of their Fisher informations. For any proposed pure product ensemble, put

$$
P(q)=\mathbb E\frac1N\sum_{ij}
   \cos(q(x_i-x_j)+\phi_i-\phi_j)\,\operatorname{Cov}_{\psi}(S_i,S_j).
$$

The covariance is calculated inside the pure ensemble vector, before mixing. The spins commute on different sites. This is the ensemble mean of the two variances. By convexity of the Fisher information and the variance bound,

$$
 F(q)\le P(q)\le S(q).
$$

The middle quantity has a decisive property. If spins $i,j$ are in **different factors** in a component, their term vanishes in that component. Unrestricted classical fluctuations in a mixture can contribute to $S$ and do not restore this term in $P$. No translation symmetry, cluster connectivity or bound on the number of factors has been assumed.

## Select a displacement with finitely many settings

For integer $m\ge1$, take two grids with $j=0,\ldots,m-1$. Their momenta in radians are

$$
 q_{\rm even}(j)=2\pi j/m+\delta,\qquad
 q_{\rm odd}(j)=\pi(2j+1)/m+\delta.
$$

Use equal weights within each grid. The same kernel of $\delta$, the same components and any additional phases must be used on both. The roots of unity sum gives

$$
\frac1m\sum_j(e^{i q_{\rm odd}(j)d}-e^{i q_{\rm even}(j)d})
=-2 e^{i\delta d}\,[d\equiv m\pmod{2m}].
$$

Consequently, if every factor avoids pairs at odd multiples of $m$, then the two averages of $P$ agree, and

$$
 \overline F_{\rm odd}\le \overline S_{\rm even}.
$$

The implication holds for a mixture of such partitions. A strict violation forces some pair at one of the separations $m,3m,5m,\ldots$ into a common factor with positive ensemble weight. This is a lower span of $m$ in the chosen coordinate. It does not single out $m$. On a ring the interpretation in shortest distances requires circumference divisible by $2m$ or a fresh check of periodic aliases. On a crystal with multiple sites per cell use the correct basis phases. A reciprocal translation can change them. Coordinate labels that are not experimentally addressable give mathematical tests only.

The case $m=1$ with coordinate zero or one for the two legs is precisely the relative parity test. More generally any bipartition with matched plus and minus probes works. With integer row labels on a plane the test concerns the number of row spacings. Factors can extend arbitrarily far in the direction along each row. A single irregular translation of one grid relative to the other can invalidate the cancellation. Either bound the discrepancy in intensity units or measure a matched response.

[comb.json](../examples/comb.json) uses schema `qr-comb/1`. `period` is $m$ and `coordinate` states the indexing convention. The pair of integrated signals are the odd and even **grid means**, in the common units of [the relative parity contract](experiments.md). The same thermal filter floor and even-tail budget apply. The code checks nonnegative signal and response bounds and supplies an exact dual or contradiction witness. The physical matching of the grids and the calibration of the tail remain experimental responsibilities.

## A control beyond entangled pairs

Place a copy of the [four-spin singlet control](experiments.md) at sites $(j,j+1,j+6,j+7)$ for $j=0,2,4$ in each twelve-site cell. Use independent copies of the 0.5 meV projector Hamiltonian at 0.30 K. For $m=6$ the grid cancels every off-site term except the two opposite-site terms per plaquette. Each corresponding ground-state dot product is $-13/98$. Their marginals are separable by spin rotation symmetry. The thermal state mixes the projector with the maximally mixed state. It retains separability of the opposite-site marginals. More distant odd multiples of six lie on independent plaquettes.

For a common shift $|\delta|\le0.01\pi$, the inelastic grid means at 0.5 meV are

$$
\left(\frac14\pm\frac{13}{294}\cos(6\delta)\right)
\frac{1+x}{1+15x},\qquad x=\exp[-0.5/(k_BT)],
$$

where the plus sign is the odd grid. This follows by projecting each spin mode out of the singlet and adding the reverse transition. The unobserved elastic contribution is bounded by $15x$ times the maximum static weight per plaquette, at most one in the per-spin units. With a gain of 1000 and 5% symmetric mixing these signals lie strictly in the example intervals. The verified [certificate](../reports/comb.json) even allows 3–7% mixing and a 9% even-tail budget. Its lower margin is 40.199990312 in the arbitrary common units. Removing the tail cap changes the verdict to unresolved.

## Resolve one exact offset

For a full momentum period use a signed weight $w(q)$. A lower bound on its integral against $P$ follows by integrating $w F$ where $w\ge0$ and $w S$ where $w<0$. This often needs less inelastic weight than applying the same thermal filter everywhere.

For a chain and $w=\pm\cos(dq)$ with $d>0$, the integral is the signed spatial mean of the within-component covariance at separation $d$. This follows by Fourier orthogonality, with $\phi_i=0$. For the two-row ladder use $w$ on the even measure and $-w$ on the odd measure. The result is twice the signed mean across the two rows at offset $d$, averaging both signs of the offset. It also works at $d=0$ on a ladder. Each absolute covariance is at most $1/4$, and zero across separate factors. Hence multiply a positive lower bound by **four on a chain or two on a ladder** to obtain a lower bound on the fraction of target pairs sharing a factor, averaged over components and positions.

The `positive_lower` and `negative_lower` fields in [spectrum reports](spectroscopy.md) are the signed integral bounds before these factors are applied. With a minimum coefficient $a$ in a cell and thermal filter floor $t$, use $at$ for positive $a$ and $a$ otherwise. This is valid even across a sign change. A full-support residual cell is allowed to contribute adversely. All reported tests use the same simultaneous data region. Looking for an offset among them costs no additional statistical coverage when that region has joint coverage from the outset.

A sign reversal of one leg by a spin rotation interchanges odd and even signals for one axis. [The tests](../tests/test_grids.py) include such a control. A one-sided antiferromagnetic difference test then misses a shared factor that the signed Fourier test finds. These controls are exact model examples. No material measurement was used to set their signal levels.
