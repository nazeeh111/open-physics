# Independent review of the stress triangle criterion

I reviewed packet **51e81a915122ec78afe9879dff075ad1eeb495449f11e4e206b63a9ff49f5e31** using `stack+ review show` and its file views. Line numbers below refer to that packet.

## Intended result and verdict

For one reconstructed phase, the reflected tensor sum should bound the full energy edge if a normalized integrated three-point estimate holds at all needed physical scales and the starting value is strictly small. The moment criterion must handle the nonzero null orbit separately. The finite-distance counterexamples should respect the translation law. To settle P12 one would still need the resulting strict infrared estimates for each group in the specified Wilson theory.

**I found no blocking error in the conditional theorems.** I recommend two clarifications. The paper explicitly leaves the Wilson estimates open at lines 681–704. Its interval examples and the numerical checks below provide no proof or disproof of the Yang–Mills gap.

## Findings

1. **Minor, but important for quoting the result.** Lines 34–36 and 62–64 compress the inverse-moment condition. The integrals in lines 244–265 run over $s>0$, while the separate coefficient $a$ in lines 196–226 can give an $r^{-6}$ contribution. A bounded $K$ alone does not exclude that contribution.

   A concrete check is a free massless scalar with the local improvement $\lambda(\eta_{\mu\nu}\Box-\partial_\mu\partial_\nu)\phi$, with $\lambda$ in mass units. It has zero translation flux. Orthogonality of one- and two-particle states leaves the timelike measures unchanged and adds $a=4\lambda^2$, hence $120\lambda^2/(\pi^2R^6)$ in $F$. The cubic expansion has only the canonical part and terms with two linear insertions. Wick scaling gives $\int |W|\le C(R^{-9}+\lambda^2R^{-7})$. The linear insertion at the middle connects by at least one third derivative of the propagator, integrable on the distant three-plane. A canonical insertion at the middle has two such edges. With $GJ$ of order $R^{-9}(1+\lambda^2R^2)^{3/2}$, $K$ stays bounded. The timelike moment of the canonical scalar still diverges, so this check does not contradict the theorem.

   **Resolution.** State in the abstract that the sufficient spectral test excludes a nonzero light-cone term and requires a finite common inverse moment of the two timelike measures. An equivalent phrasing is the single position-space tail integral in lines 155–159, which already counts the null orbit.

2. **Minor quantifier ambiguity.** Lines 74–88 refer to bounded label norms. The cited [slab definition and bound](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OS/Slabs.lean#L109-L113) fix a maximum degree $D$ in addition to the norm bound. The companion free-field proof at lines 819–846 also allows constants to depend on the fixed field types. For example, with ordinary derivative labels the heat-padded norm squared of $\partial_t^n\phi$ in the massless theory is proportional to $\Gamma(2n+2)/(2d)^{2n+2}$ at padding $d$. Unit coefficients on arbitrarily high derivatives give no common bound.

   **Resolution.** Specify uniformity in positions for each fixed finite list of label multiplets. Every use of a rotated word involves just such a list. No uniformity as the polynomial degree grows in lines 627–670 is needed.

## Proof checks

- **Density and the phase.** The comparison in lines 116–125 uses $m\le M_{\rm sum}\le M_{ee}\le2m$. In the companion Ward proof, lines 158–178 transfer an energy exclusion to every tensor component. Lines 224–323 rotate a transverse direction, glue the two heat continuations to the strip on their real overlaps, and get decay at every rate below $\mu/2$. The strip estimate in lines 186–220 has the required factor of $1/2$ when the middle face is at $R/2$. A nonzero weight on any compact interval inside $(0,\mu/2)$ would violate the differentiated reflected-word bound. Density then kills the projection on the full Hilbert space. Nontriviality of $\Omega^\perp$ and exhaustion by $[1/j,j]$ give a bounded positive-energy witness. In the proposed application the selected trace coefficient supplies nontriviality, as explained in the companion at lines 585–599.
- **Spectral representation.** Lines 169–242 assume a positive Lorentz-covariant mass-shell disintegration and the correspondence to reflected Euclidean components. For $s>0$ the boosted spatial metric for this ordinary norm is $\operatorname{diag}(1,1,h)$ with $h=1+2|\mathbf p|^2/s$. The full symmetric square has trace $3+2h+h^2$, the scalar part $(2+h^2)/3$. Subtraction gives the stated traceless weight. The measure convention matters. Relative to [Karateev, equations (3.49) and (6.15)](https://arxiv.org/pdf/2012.08538), the scalar projector measure is one third the trace measure and the spin-two projector measure absorbs the factor $s^2$. For null momentum the positive range makes each unipotent null rotation unitarizable, hence trivial there. The common fixed space on symmetric tensors is generated by the metric and $pp$. Transversality retains only $pp$ with norm squared $4E^4$. Centering eliminates the vacuum atom. The derivative numerators for the two radial weights are $-5q^2+8q-4$ and $-5q^2$. Both have the required sign. The radial shell factor is $\sqrt{E^2-s}/(4\pi^2)$. The low-energy moment thus has weight $s^{-2}s^{-1-\gamma}$. This extends the inverse-square restriction in the companion trace paper at lines 56–81.
- **Midpoint flux.** Lines 269–308 take the sharp box at fixed $D$ before sending $D$ to infinity. The near face enters $F'$ with a minus sign. Each far face costs $O(D^3)$ and one centered tensor contributes $O(D^{-3})$. The other half of the heat acts on a fixed projected vector and tends strongly to zero. Spatial shifts commute with the heat and preserve the norm, so this extra decay is uniform on each face. The absolute integral is invoked only where $K$ is finite.
- **Normalization and iteration.** The half-distance integrals of the majorants are $\pi^2 R^3/32$ for $(1+4|x|^2/R^2)^{-3}$ and $4\pi^2/R^5$ for $d_R^{-8}$. I obtain $\alpha=2^8\pi^2/(6\cdot32)=4\pi^2/3$, $B=4^\gamma\alpha K_0$, and $-\lim t^{-1}\log Y(t)=M/2$. This gives the claimed lower bound on $m$ and its contraposition in lines 310–337. The sharper tail proof in lines 344–369 uses $-G'\le K_0J/2$ and integration to infinity, giving $\pi^2K_0/2$ for the supremum recurrence. In physical length units $GJ$ and $\int |W|$ both have degree $-9$.
- **Summability and noncircularity.** In lines 376–433 the gapped estimate inside $|x|\le2R$ uses bounded fixed shifts of $F$ by log convexity. The outer integral decays as at most $C(1+R)^2e^{-2MR}$, controlled by positive spectral weight below $3M/2$. The same fixed-shift bound and $F(R/2+1)\le G(R)G(2)$ bound $G(R)/F(R/2)$ away from zero, justifying the maximum with 1. Its logarithm telescopes with the weights $2^{-j}$. The polynomial cost contributes $3\log r+O(1)$, giving $-Mr/2+7\log r+O(1)$ after adding $\log Y(r)$. This argument assumes a gap only in the converse. A signed ratio $-F'/(GJ)$ would already suffice for the forward recurrence since it is bounded by $K$. Control of either ratio at arbitrarily large doubled distances is additional input.

## Free-field countertests

**Canonical tensor, lines 453–522.** With the propagator $1/(4\pi^2 |z|^2)$ the derivative covariance is $(I-4\hat z\hat z^{\mathsf T})/(2\pi^2|z|^4)$. I expanded all 16 signed external pairs. For the sign convention of the Ward identity this gives

$$
F(R)=\frac{12}{\pi^4R^8},\qquad
W_R(x)=\frac{43+8u}{2\pi^6 R^4 d_R(x)^8},\qquad
u=\frac{R^2}{4d_R(x)^2}.
$$

The $d_R^{-8}$ weighted mean of $u$ is $5/8$, so $\int |W|=96/(\pi^4R^9)$ and $K=1/\sqrt3$. This saturates the claimed limsup. Direct matrix evaluations at $(R,|x|)=(1,0),(2,1),(5,12),(1,1000)$ agreed. In the massive case each transverse diagonal contributes half the squared Hilbert–Schmidt norm even with a derivative–mass cross term because its sign is constant on that block. The eight connected Wick assignments cancel the three factors $1/2$ and the species inequality is termwise. These checks support the uniform bound $16(2/3)^{3/2}$.

**Improved massive tensor, lines 524–618.** With the shell normalization in the paper the pair integral at lines 553–559 has prefactor $1/[32(2\pi)^6]$. The Gaussian limit uses $\mathbb E|u-v|^4=60b^2$ for independent three-dimensional normal vectors of covariance $bI$. It gives $c=15b^3/(64\pi^3)$ and $c'=b\sqrt{2/15}$, in agreement with line 617. The Laplacian term has zero integral and $L^1$ norm $O(F/R)$ by the two momentum estimates and Plancherel. The canonical term has nonnegative diagonal expectations in the external two-particle states. The triangle inequality in both directions therefore controls taking the absolute value.

I also compared independent numerical integrations at $b=1$. In momentum space I used $u=R(\omega_k-1)$, $v=R(\omega_l-1)$ and the angular average of the squared polynomial, which is $[(\omega_k-\omega_l)^2+|k|^2+|l|^2]^2+4|k|^2|l|^2/3$. In position space the separated equation gives the Euclidean insertion $\frac12:\!(\phi\partial_i\partial_j\phi-\partial_i\phi\partial_j\phi)\!:$ in this convention. I contracted it on all three vertices with radial derivatives of $K_1(d)/(4\pi^2d)$ using $(d^{-1}\partial_d)^n[K_1(d)/d]=(-1)^nK_{n+1}(d)/d^{n+1}$. For spatial integration I set $w^2=2d_R-R$ and extracted the common exponentials. The following values are numerical checks.

| $R$ | $e^{2R}R^5 F(R)$ | $-F'/F$ from momenta | $\int W/F$ from positions | $K/R$ from positions |
|---:|---:|---:|---:|---:|
| 1 | 0.19442728 | 9.01356464 | 9.01356464 | 1.029684 |
| 5 | 0.01949118 | 3.16852066 | 3.16852066 | 0.439818 |
| 20 | 0.00976922 | 2.26251058 | 2.26251058 | 0.374313 |
| 200 | 0.00775956 | 2.02513068 | 2.02513068 | 0.365653 |
| 2000 | 0.00757882 | 2.00250131 | 2.00250131 | 0.365195 |
| analytic limit | 0.00755895 | 2 | 2 | 0.365148 |

At $R=1$ the insertion changed sign, with $W(0)\approx 2.617725$ and $W(|x|=2.5)\approx-2.44424\cdot10^{-7}$. Midpoint quadrature on $0\le w\le8$ at 256 and 512 nodes gave $\int|W|/\int W$ of 1.00016283 and 1.00016298. This explains why replacing the absolute ratio by its signed counterpart throughout the massive example would require care. These numbers have no rigorous interval error bounds.

**Finite range, lines 620–679.** Moving the extra Laplacians to the plateau test is legitimate by subtraction of two admissible translation windows. The projected pair measure has no atom at zero by the collinearity test. After symmetrizing at $\pm\sqrt s$, Cauchy–Schwarz gives an exponential moment for any exponent below $l/2$, sufficient for analytic Fourier uniqueness. Each polynomial has fixed finite degree. There is no control uniform in the resulting choice of stress. Indeed the gapless conclusion forces $\sup_{j\ge1}K(2^jr)\ge1/(\alpha Y(r))$ at each such small starting value. The extra sector changes the field content, a limitation the manuscript records.

## Inputs and limits

I read the four pinned files in full.

| Packet path | SHA-256 |
|---|---|
| work/reviews/requirements.md | 1f1d914987d7b752a9b460a3141166a3a6dae22d0ce1c9fff6d48c1f6d6b6bc2 |
| work/ir-stress/stress-triangles.tex | adb7e25b6d2fc517448d4d3658afd66aec84175d808ba1fb2adbb5fc499d71f4 |
| open-physics/problems/yang-mills-existence-mass-gap/paper/ward-gap.tex | 7031ba179bcc1a51dfd3111d7a184f21fe7f8d18b7ebf8650bcf57245e795d22 |
| open-physics/problems/yang-mills-existence-mass-gap/paper/trace-spectrum.tex | f4d492d7a7b27ec8165415139ece7ee31b3d157a46d234669c670b4c78867fe0 |

I inspected the [cited October submission at the pinned revision](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028). In checks/AcceptanceSpec.lean, lines 61–108 and 129–176 distinguish the mixed table, the selected trace and the translation law on one witness. Under submission/YM, Euclid/Stress.lean 57–94 gives the tensor and window conventions, OS/Schwinger.lean 68–107 the reflected words and shifts, OS/Slabs.lean 101–154 the buffered operator rules and Phase/Mixture.lean 127–148 the selected heat and slabs. EveryPhase/Pack.lean 120–132 and 201–212 identify the selected structures and bound the operators. EveryPhase/Tensor.lean 19–50 and 190–230 and EveryPhase/Implement.lean 81–116 fix the Wick factors and continued tensor laws. Independent/Core.lean 49–63 takes a shrinking radius. This supplies no normalized estimate for triangles with all three sides increasing.

My source check concerns these interfaces and the packet's mathematical arguments. I did not rebuild the upstream Lean development, independently construct its vacuum, or prove any cutoff limit or uniform Yang–Mills infrared bound. No changes were made to the manuscripts.
