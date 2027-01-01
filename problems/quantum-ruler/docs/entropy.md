# Which pairs can survive the measured magnetic entropy?

Consider a fixed displacement between two spins. Its translates form a family of paths in an ordinary crystal with one spin half per primitive cell. A large magnetic entropy limits how many links on those paths can have entangled reduced states. **At 79.25% of the maximum spin entropy, every fixed-displacement average is separable.** In a translation-invariant state that settles every individual pair, at any fixed finite separation. It does not exclude entanglement involving three or more spins.

In a ladder with rung translations and leg interchange the same conclusion holds for all pairs **except possibly the rungs**. At 89.63% the rungs are separable too. No spin rotation symmetry, particular exchange model or zero magnetization is assumed. These are sufficient thresholds, rounded upward.

[Bounds on total concurrence](amount.md) · [Proof checker](../tools/entropy_bounds.py) · [Instrument](../quantum_ruler/entropy_paths.py) · [Direct tests](../tests/test_entropy_paths.py) · [Rare-earth measurements](levels.md) · [Calorimetry design](../examples/entropy.json) · [Two-isotherm design](../examples/entropy-work.json)

## The quantity that carries spatial information

Use natural logarithms and let $S(\rho)=-\operatorname{tr}\rho\log\rho$ be the von Neumann entropy. Divide magnetic entropy per mole of spin halves by $R=8.31446261815324$ J/mol K to obtain nats per spin. Define
$$
 L=\log 2,\qquad c=\tfrac12\log 3,\qquad \gamma=L-c\approx0.1438410362.
$$
For a pair put
$$
 j(A,B)=S(AB)-\tfrac12[S(A)+S(B)].
$$
This is the average of the two conditional entropies. By [strong subadditivity](https://www.numdam.org/article/RCP25_1973__19__A5_0.pdf) each is concave in the joint state. To see this, keep a classical register labeling the states in a mixture. Conditioning also on that register gives the weighted mean of conditional entropies. Dropping the register can only increase it. The function $j$ is invariant under local unitaries and exchange of the sites. Subadditivity gives $j\le L$.

**Pair lemma.** Every entangled two-qubit state has $j<c$. The supremum is sharp, including when both marginal entropies are unrestricted. The two-way average matters. The analogous one-way assertion fails in a [four-dimensional example](../tests/test_entropy_paths.py).

For comparison, the ordinary pair entropy of an entangled pair is consequently below $L+c$. The relation between two-qubit entropy and mixed-state entanglement has a substantial literature, including [Wei et al.](https://doi.org/10.1103/PhysRevA.67.022110). Here we use the stronger condition on $j$ to count **overlapping pairs**. We make no claim of priority.

## Why one measurement can constrain all distances

On a path with ordered sites $1,\ldots,m$, the entropy chain rule and strong subadditivity imply
$$
 S(1\ldots m)\le S(1)+\sum_{i=1}^{m-1} [S(i,i+1)-S(i)] .
$$
Average with the reverse ordering. The endpoints contribute at most $L$ together and the link terms sum to $\sum_i j(i,i+1)$. Use subadditivity across paths and isolated sites. For **any** state of $N$ spins and any undirected graph $F$ made of disjoint paths on these spins,
$$
 NL-S(\rho)\ge\sum_{e\in F}(L-j_e)
      \ge\gamma\,\#\{e\in F:\rho_e\text{ is entangled}\}. \tag{1}
$$
A path may have length one. Longer paths can have adjacent entangled pairs. In a cycle remove one link. Do not sum (1) for different paths through the same vertices without an additional weighting argument. Each test of a different displacement can reuse the same entropy bound.

If the mean of the pair marginals on $F$ is entangled, concavity gives $\sum j_e\le |F|j(\overline\rho)<c|F|$. One may align the pairs by any fixed edge-specific local rotations and swaps before averaging. This is sometimes stronger than counting entangled edges. Even a small number of entangled pairs could coexist with a separable average.

| Question in the bulk | Edges tested per spin | Sufficient entropy in nats per spin | Sufficient J/mol K |
|---|---:|---:|---:|
| Exclude an entangled mean on paths covering the bulk | 1 | 0.549307 | 4.56719 |
| Exclude an entangled mean on a perfect matching | 1/2 | 0.621227 | 5.16517 |
| Exclude entanglement on half of a perfect matching, at positive excess over the threshold | 1/4 | 0.657187 | 5.46416 |

Each entry tests $s\ge L-\gamma |F|/N$. For the count interpretation in the last row (1) gives at most half at equality. Raw entropy above $L$ per spin is incompatible with an isolated spin-half interpretation. This is a calibration warning. If the supplied floor overlaps the numerical enclosure of this capacity, the program withholds a conclusion.

### The quantifiers in a crystal

Take growing bulk windows with entropy per spin at least $s$ in the limit. For any **fixed** nonzero displacement of a Bravais lattice with one spin per cell, the bonds inside an open box form paths. The omitted boundary is subextensive, so $|F|/N\to1$. At $s\ge c$, every limit of the equally weighted, aligned pair averages is separable, by continuity of $j$ and the strict pair lemma. No state symmetry is needed for this average. With a translation-invariant state all those pair marginals agree. This proves individual separability at every fixed displacement. Defects, domains or unit cell enlargement can defeat the individual interpretation. A statement for a fixed separation does not test a sequence of separations growing with system size.

For a ladder with a common translation along the legs, the translates of a cross-leg pair make a matching. The translates of a same-leg pair make paths on half the sites. Their density is $1/2$ in either case. With leg exchange, the two rows of same-leg paths can be used together. For a nonzero offset $h$ across the legs use both $A_i B_{i+h}$ and $B_i A_{i+h}$. Their union is a collection of paths advancing by $2h$ every two steps. These tests reach density one. At offset zero the two sets coincide so the rung test retains density $1/2$. An interchange that also shifts columns requires checking the actual orbit geometry. The labels `ladder`, `symmetric-ladder` and `bravais` in the code assume the respective **state** symmetries just described. A spin-only ladder model may support them. Crystallographic similarity alone is insufficient.

In any geometry, the density of entangled edges in a chosen family of disjoint paths is at most $(L-s)/\gamma$ per spin. Twice this bounds the fraction of sites that can be covered by a matching of entangled pairs. These counts use no symmetry. The status `open` leaves the qualitative symmetry test undecided. Its numerical density cap can still be informative.

## Proof of the pair lemma

By the [two-qubit partial transpose theorem](https://arxiv.org/abs/quant-ph/9605038) an entangled state has a negative partial-transpose expectation in a vector with two nonzero Schmidt coefficients. Choose local bases so the associated witness is the partial transpose of the projector on $a|00\rangle+b|11\rangle$, with $a,b>0$. Its only nondiagonal entries connect $01$ to $10$ and are both $ab$. Average the state over simultaneous diagonal phase rotations of both spins, then average with its site interchange. Both operations preserve the witness expectation and do not decrease $j$. A local phase fixes the sign of the remaining real coherence. In the basis $00,01,10,11$ we are left with
$$
 \rho=\tfrac12
 \begin{pmatrix}
 r+m&0&0&0\\
 0&1-r&t&0\\
 0&t&1-r&0\\
 0&0&0&r-m
 \end{pmatrix},\qquad
 |m|\le r,\quad 0\le t\le1-r,\quad t^2>r^2-m^2 .
$$
The last inequality follows by taking the partial transpose. In particular $r<1$.

Let $h$ be binary entropy in nats and put $D(x)=L-h((1+x)/2)$. Diagonalization gives
$$
 j=h(r)+D(m)-rD(m/r)-(1-r)D(t/(1-r)). \tag{2}
$$
Use continuous limits at a zero denominator. We give an elementary enclosure that retains equality at the optimum on the separable boundary. Write $u=m^2$. The power series
$$
 D(x)=\sum_{k\ge1}\frac{x^{2k}}{2k(2k-1)}
$$
follows by integrating $\operatorname{atanh}x$. In $D(m)-rD(m/r)$ all coefficients in $u$ are nonpositive, so two terms suffice for an upper bound. As a function of $x^2$, $D(x)$ is convex. Its tangent at $x^2=1/4$ is $d+cx^2$ with $d=5c/4-L$. Apply that tangent to the last term, using the strict inequality on $t^2$. This yields
$$
 j<h(r)-d(1-r)-\frac{cr^2}{1-r}
   +\left(\frac c{1-r}-\frac{1-r}{2r}\right)u
   -\frac{r^{-3}-1}{12}u^2. \tag{3}
$$

* For $0<r\le9/25$ the coefficient of $u$ is nonpositive. The first three terms form a strictly concave function of $r$ with derivative zero and value $c$ at $r=1/3$. The case $r=0$ follows directly from (2).
* For $r\ge4/5$ discard both nonpositive contributions to $h(r)$ in (2). Then $j\le h(4/5)\le L-2(4/5-1/2)^2<c$.
* In the middle put $v=u/r^2\in[0,1]$. Use $h(r)\le L-2(r-1/2)^2$, $L<0.69315$, $d>-0.0066$, $c>0.549$. In replacing $c$ combine its two occurrences as $-c(r^2-u)/(1-r)$. Multiply 0.549 minus the resulting upper bound by $1-r$ to get
$$
 (1-r)[0.549-0.69315+2(r-1/2)^2-0.0066(1-r)]
 +0.549r^2(1-v)+r(1-r)^2 v/2+(r-r^4)(1-r)v^2/12.
$$
The polynomial is positive. To check, express it in the Bernstein basis of degree five in $r$ on each interval and degree two on $0\le v\le1$. The basis on a rescaled unit interval is $\binom nk x^k(1-x)^{n-k}$ and sums to one. On $[9/25,11/25]$ the smallest of the 18 coefficients is $3997/3125000$. On $[11/25,4/5]$ the minimum is $577331/187500000$. [The checker](../tools/entropy_bounds.py) obtains all coefficients by exact rational interpolation and verifies the logarithm comparisons by positive series with a tail.

Finally $r=1/3,m=0,t\downarrow1/3$ from above approaches $j=c$ with entangled states. This proves local sharpness. A crystal with entangled edges on an entire long path can have further compatibility constraints. We do not assert sharpness of the path threshold for all lattices.

## A disjoint matching with a correlation measurement

Use the entire spin population and a fixed equal-weight perfect matching. If the warm average $-\langle\mathbf S_A\cdot\mathbf S_B\rangle$ is at least $y\ge0$, the singlet probability averages at least $1/4+y$. The entropy deficit of any pair with this magnitude is at least
$$
 d_2(y)=p\log(4p)+(1-p)\log(4(1-p)/3),\quad p=1/4+y .
$$
Averaging over common rotations maximizes entropy at a fixed singlet weight. This function extends to $y\in[-1/4,3/4]$, is convex with minimum at zero and $d_2(1/4)=\gamma$. An entangled pair needs deficit strictly above $\gamma$ even when singlet probability is small.

If at least fraction $x$ is entangled and $0\le y<1/4$, the mean pair deficit has sharp infimum
$$
 D_{\min}(x,y)=x\gamma+
 \begin{cases}
 (1-x)d_2((y-x/4)/(1-x)) & x<4y,\\
 0 & x\ge4y .
 \end{cases} \tag{4}
$$
For $y\ge1/4$ it is $d_2(y)$. To prove this, choose weight $x$ among the entangled pairs. If their group mean $z$ is at most $1/4$, charge $\gamma$ and let the rest have mean at least $(y-xz)/(1-x)$. The cheapest positive residual occurs at $z=1/4$ unless zero already suffices. If $z>1/4$, convexity of $d_2$ makes any further increase more costly than leaving the same magnitude with the lower-mean group. Once the residual reaches zero, increasing $z$ cannot help either. The case $x=1$ uses the entangled-pair bound directly. For sharpness use the [limiting pair populations](pair-change.md#proof) with rotation-invariant pairs or local rotations of them and take their product. Entropy then adds. The limit is over divisible weights or macroscopic counts.

By subadditivity (4) cannot exceed $2(L-s)$. The calculator bounds the possible warm fraction by rational bisection using one-sided log enclosures. A cold magnitude floor $a$ requires at least $[2a-1/2]_+$ cold entangled pairs by the singlet witness. Subtract the warm upper bound and clip at zero. At a cold floor of 0.50 and a hypothetical warm entropy of 0.660 nats per spin, the loss floor is 3.91%. Adding a warm magnitude floor of 0.153 raises it to 15.82%. A warm magnitude floor of 0.18 is inconsistent with that entropy. No state conclusion is made from inconsistent premises. At a capacity boundary the code withholds a verdict if the directed logarithm bounds cannot distinguish the sides. The tests are necessary conditions for consistency. They need not decide collective feasibility.

For a translation-invariant Bravais sample with a fixed matching of finite displacements, some displacement must reach the matching mean (or approach it in a limit). Twirling together both spins on that pair can only increase $j$ and preserves their dot product. Since the twirled state has maximally mixed marginals, the path test therefore also requires $s\le L-d_2(y)$. In every symmetry mode, a conclusion excluding all entangled pairs sets the warm entangled fraction and warm concurrence on any such matching to zero. See [the separate amount proof](amount.md) for concurrence ceilings when some entangled pairs are still possible.

## Two experimental routes

**Magnetic heat.** Start with any valid lower bound on magnetic entropy per mole of spins. At a single fixed field supply nonnegative lower bounds on heat absorbed over disjoint temperature intervals ending at $T_i$. For nonnegative heat contributions the entropy added is at least $\sum Q_i/T_i$. Gaps cost nothing in this lower bound. Subtract a total allowance for remaining errors. This needs a justified magnetic subsystem or an independent entropy-transfer bound. Total crystal heat cannot be treated as spin heat. The [example](../examples/entropy.json) is a design with one missing interval. It would give 4.67363 J/mol K and exclude entangled nonrung pairs on a symmetric ladder. This is not a DIMPY heat measurement.

**Paired work.** With a fixed spin Hamiltonian at each applied field, let $W(T)=\int_0^{B_h}M(T,B)\,dB=F(T,0)-F(T,B_h)$ per mole. The magnetization must be conjugate to the same field variable and the paths must be reversible isotherms. For $T_1<T_2$,
$$
 \frac{W(T_1)-W(T_2)}{T_2-T_1}
 =\frac1{T_2-T_1}\int_{T_1}^{T_2}[S(T,0)-S(T,B_h)]\,dT
 \le S(T_2,0).
$$
This uses nonnegative entropy in the reference field and monotone zero-field entropy. Saturation and a fitted value of the polarized exchange energy are unnecessary. Preserve negative portions of the difference curve. Temperature offsets, units, field path, background, irreversible heating and errors between samples must all fit within the budget. A pulsed-field trace does not automatically satisfy this contract.

As a design for copper nitrate at 6.5 and 7 K, combining a cold magnitude floor of 0.50 from the separate 0.3 K experiment with a warm entropy above 5.46416 J/mol K suffices for a loss. Here the 0.50 requires the absolute ±0.40 assumption on the [Xu fit](evidence.md#copper-nitrate--two-pinned-tables-and-an-independent-calibration-question). The [worked input](../examples/entropy-work.json) proposes a lower area difference of 2.743 J/mol with a further 0.003 J/mol debit. The [result](../reports/entropy-work.json) is 5.48 J/mol K and at least 2.6495% loss in a uniformly sampled matching. That precision is demanding. An isolated-dimer calculation in the tests only checks the scale of the proposed signal. Neither area has been measured here.

## Replay

```sh
python3 -S -m quantum_ruler analyze examples/entropy.json
python3 -S -m quantum_ruler verify examples/entropy-work.json reports/entropy-work.json
python3 -m tools.verify entropy
python3 -m unittest tests.test_entropy_paths -v
```

In `qr-entropy/1` use one route, `heat` or `work`. A reported total at the endpoint can be entered as the baseline with no bins, with its entire downward allowance in the debit. For a perfect matching, `cold_magnitude_lower` and `warm_magnitude_lower` must be independently valid for the same population. A zero warm bound is sufficient for the unconditional entropy-only cap, since that cap follows directly from (1). All site and pair counts assume the specified spin census.
