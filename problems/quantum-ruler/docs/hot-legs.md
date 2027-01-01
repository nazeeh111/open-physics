# A thermal state that can be separated down the middle

**At every temperature at least 46.1 K the two legs of the fitted DIMPY ladder admit a separable description.** This is a sufficient temperature, not an estimate of the exact boundary. The proof applies to every finite periodic length of at least three rungs, every open ladder, and the bulk limit in the sense below. It explicitly constructs a mixture of products of whole-leg states. The spins within one leg can still be quantum correlated. The mixture can have arbitrary classical correlations.

This answers the reverse of the low-temperature [shape question](geometry.md). It takes both a cold exclusion and a warm existence proof to establish a change. A calculation that fails to find a cold witness at 50 K would leave the warm question open.

[Calculator](../quantum_ruler/hot_legs.py) · [Physical assumptions](../examples/hot-legs.json) · [Checked numbers](../reports/hot-legs.json) · [Tests with small rings](../tests/test_hot_legs.py)

## What is being assumed about DIMPY?

Use two spin-half Heisenberg chains with one rung exchange between partners. Treat the [reported exchange ranges](evidence.md#dimpy--a-strong-leg-ladder) as simultaneous intervals. The leg exchange lies between 1.36 and 1.48 meV and the rung exchange between 0.80 and 0.84 meV. Assume the spin-only Gibbs state and no other couplings. The warm proof uses just the two upper ends. The [neutron study](https://arxiv.org/abs/1306.1671) used 50 and 110 K as background settings. Both fall in the guaranteed region **of this model**. A background measurement does not establish leg separability experimentally.

The two-exchange calculation at 70 mK requires a factor spanning at least 193 complete consecutive rungs in the periodic bulk limit. At 1.5 K it requires at least 13. In particular the legs cannot be separate, even if their internal states are unrestricted. The [finite-temperature estimate](thermal.md) supplies the cold energy comparison. The high-temperature construction here provides a separable decomposition on the very same cut. It does not imply a singularity in the free energy, a unique crossing temperature, monotonicity in temperature, or full separability across all spins.

For a finite system a uniform Zeeman field along a conserved spin component acts by an invertible product filter on this Gibbs state at positive temperature. The existence or nonexistence of a separable decomposition is unchanged. Existence in every finite ring also gives existence in its limit. The reverse argument, transferring **nonexistence** to an infinite system, needs a separate [finite-region calculation](filter.md).

## General statement

Let $H=H_A+H_B+\sum_i V_i$ on two finite legs with identical column labels. Either both have nearest-neighbor bonds on a path or both have them on a cycle. The local Hilbert spaces may have any finite dimensions. On each leg first assign all one-site terms to incident edges in fixed shares, then **sum all contributions on each physical edge**. The resulting single Hermitian bond operator on each edge must have spectral diameter at most $J$. A bound on the individual summands is insufficient. For a single column use zero leg Hamiltonians. The rung operator $V_i$ is a sum of real multiples of products $P\otimes Q$ of Hermitian contractions on the two sites of that column. Let $R$ upper-bound the sum of absolute coefficients on each rung. Multiple products within a rung need not commute. No sign or translation assumption is made.

For spin halves a leg term $j\,\mathbf S_i\cdot\mathbf S_{i+1}$ has diameter $|j|$. A rung of exchange $k$ has $R=3|k|/4$ by taking three Pauli products. For inverse temperature $\beta$ choose upper bounds
$$
 x\ge\beta J,\qquad t\ge\beta R.
$$
The following scalar test suffices for separability across $A|B$. Every quantity in it is a bound, so fixed $x,t$ cover all smaller couplings and all higher temperatures.

1. Construct nonnegative activities $\lambda_m$ for an interval of length $m$ as in (1) below. Write $\omega_m$ for the odd terms of its one-insertion activity.
2. Let $q_n=\exp(\sum_{m=1}^n\lambda_m)$, $q=\lim q_n$, $A_0=1$, $A_n=q_n A_{n-1}$, $B_n=(q-q_n)A_{n-1}$ for $n\ge1$, and $B(z)=\sum_{n\ge1} B_n z^n$.
3. At some real $z>1$ require $B(z)<1$ and
$$
 W(z)=1-z+\frac{qz-1}{1-B(z)}-\sum_{m\ge1}\omega_m z^m\le z-1 .
$$
For a periodic ladder require additionally $W'(z)\le1$. A failure of this certificate does not prove entanglement.

## 1. Remove the internal interactions by a filter

Write $H_0=H_A+H_B$. Act on the unnormalized state with $e^{\beta H_0/2}$ on both sides. This filter factors between the two legs. It is invertible and preserves the cone of separable operators in both directions. The resulting operator has the time-ordered expansion
$$
 Y=e^{\beta H_0/2}e^{-\beta H}e^{\beta H_0/2}
 =\mathcal T\exp\left[-\beta\int_{-1/2}^{1/2}\sum_i
 e^{s\beta H_0}V_i e^{-s\beta H_0}\,ds\right].
$$
One can verify this by differentiating the interaction-picture propagator. Expand each insertion into nested commutators, separately on the two legs. Products on a leg may spread along that leg. They never change into a nonproduct between legs. We bound a product term by the absolute coefficient times the product of the two operator norms. Costs add and multiply under sums and products. The finite-dimensional series are absolutely convergent.

### A count of growth on one side of an interval

Start on one leg at a single column. Commutation with the combined operator on any one physical edge has norm cost at most $J$ times the prior norm. Subtract the midpoint of the bond spectrum before using the two terms of the commutator. Keep the whole interval visited, even if some commutators vanish or remove a site. With left and right growth $l,r$ there are $l+r$ internal bonds and one possible new bond at either boundary.

At $v=x|s|$ the exponential generating function of this count for fixed $l,r$ is
$$
 a_{l,r}(v)=\frac{(e^v-1)^{l+r}}{l!\,r!}.
$$
Indeed its derivative is $(l+r)a_{l,r}+a_{l-1,r}+a_{l,r-1}$, taking negative-index entries as zero. It starts with a single empty history at $l=r=0$. The factorial weights in the commutator series are exactly the exponential generating weights. Endpoints of an open path only reduce this count.

On a cycle use an infinite-line lift. For each successive physical edge touching the projected visited interval, choose one lifted copy touching the current lifted interval by a fixed rule. The map is injective on edge histories because projection recovers the original sequence. It continues to work after all sites have been visited. Keep the lifted interval even when different lifts project to the same sites.

### Two legs, one column interval

For each side of the origin, the combined reach is the **maximum** of the two leg reaches. Put $u=2|s|$, $y=e^{xu/2}-1$ and
$$
 g_0(y)=1,\qquad
 g_i(y)=\frac{y^{2i}}{(i!)^2}+
 2\frac{y^i}{i!}\sum_{k=0}^{i-1}\frac{y^k}{k!}\quad(i\ge1).
$$
This enumerates two reaches with maximum $i$. Left and right multiply. On an interval of length $m$ sum over all positions of the origin. Its one-insertion cost is bounded by
$$
 \lambda_m=t\int_0^1\sum_{i=0}^{m-1}g_i(y)g_{m-1-i}(y)\,du . \tag{1}
$$
Use the power series in $u$ **before integration**. All coefficients are nonnegative. Define $\omega_m$ by integrating only its odd powers, with the same factor $t$. In a component containing exactly one insertion, odd nested degree integrates to zero because the time interval is symmetric. Thus a single insertion in isolation costs at most $\lambda_m-\omega_m$. We make no such subtraction inside a component with more than one insertion. The subtracted cost counts omitted histories in the **uniform majorant**. It is not an assumed lower bound on interactions in the sample.

## 2. Collect overlapping intervals

Group all insertions by their visited column intervals. Two intervals are linked if they share a column. On a ring take the physical projection of each interval before testing intersection. A connected component covers a contiguous set of columns, possibly the entire ring. For a nonempty set $C$ let $K_C$ be the sum for one connected component with that exact union. Terms with noncontiguous union have zero weight.

Different components act on disjoint sites. Summing over their time interleavings gives the product of the separate ordered integrals. Taking adjoints and reflecting every integration time about zero shows $K_C=K_C^\dagger$. Indeed the adjoint of a degree-$k$ commutator term of a Hermitian insertion introduces the sign $(-1)^k$, canceled by the reflection. The reversal of product order matches time ordering. In particular
$$
 Y=\sum_{\mathcal F\ {\rm disjoint}}\prod_{C\in\mathcal F}K_C .
$$
The empty product is the identity. Unoccupied sites always carry identities.

For absolute bounds one can use labeled insertions integrated over the cube with the factor $1/k!$ at order $k$. The support graph is independent of the time ordering. Thus one interval occurring $j$ times costs at most $\lambda_m^j/j!$, before the isolated odd correction. This also follows by summing the ordered simplices. On the line the absolute majorant for all families within $n$ columns is
$$
 A_n=\exp\!\left[\sum_{m=1}^n(n+1-m)\lambda_m\right].
$$
Call the weight of connected families with full union of length $m$ before subtracting the lone odd terms $U_m$. Reading from the left, the first column is either empty or starts one connected component. Thus
$$
 A_n=A_{n-1}+\sum_{m=1}^n U_m A_{n-m}.
$$
Adjacent components are allowed. They need only be disjoint. The resulting cost of $K_C$ for any proper arc or path interval is at most $w_m=U_m-\omega_m\ge0$. Any physical component on a proper arc lifts inside that arc, so this bound applies on the ring without a factor for its possible starts.

### The component that goes around the ring

On a ring of $N$ columns the unique full-set cost is at most $N\sum_{m\ge N}w_m$. To verify this, label the insertions and choose a spanning tree of their connected overlap graph deterministically. Lift the first interval, then each child by translating through a multiple of $N$ so it shares a column with the lifted parent. This is possible even for intervals that individually go round the ring. The union on the line is an interval of length $m\ge N$. Record the residue of its leftmost site and translate it to start at zero. The original labels and projected intervals are recovered by reducing modulo $N$ with that residue. Also keep each translated origin and the complete ordered sequence of lifted edges on each leg. Projecting these sequences modulo $N$ recovers the nested histories. Reaches alone would lose the order. Thus the labeled weights, including $1/k!$, inject into the stated line counts. The odd subtraction applies when the whole connected family has one insertion.

### The convergent quantity behind the test

Write $A(z)=\sum_{n\ge0}A_n z^n$. As formal power series
$$
 (1-qz)A(z)=1-B(z),\qquad
 \sum_{m\ge1} U_m z^m=1-z-\frac1{A(z)} .
$$
Eliminate $A$ before evaluation. It need not converge at the chosen $z$. The coefficients of $B$ are nonnegative and have a factorial tail as shown below. If $B(z)<1$, the geometric series in $B$ converges absolutely in a neighborhood of this $z$. The eliminated expression consequently gives $W(z)=\sum_{m\ge1}w_m z^m$ and its derivative there. No evaluation of a divergent series enters the certificate.

## 3. Pay for each component by an identity

If $K$ is Hermitian and has a sum of products representation of cost at most $w$, then $wI+K$ is separable across the legs. Indeed a contraction is a convex combination of unitaries, by singular value decomposition and expressing the diagonal singular values as a mixture of signs. For unitaries $U,V$, the operator $I+\operatorname{Re}(U\otimes V)$ is diagonal in a product basis with entries $1+\cos\theta\ge0$. Absorb phases into the contractions and take Hermitian parts of the sum. This proves the assertion for finite sums and, by closedness, for the integral and series.

Let $b_C$ denote the cost bound $w_m$ or the full-ring bound. Discard zero costs. For any subset $S$ of columns define
$$
 Q(S)=\sum_{\mathcal F\ {\rm disjoint\ in}\ S}
     (-1)^{|\mathcal F|}\prod_{C\in\mathcal F} b_C.
$$
If all these numbers are nonnegative then
$$
 Y=\sum_{\mathcal F\ {\rm disjoint}}
 Q\left(\Lambda\setminus\bigcup_{C\in\mathcal F}C\right)
 \prod_{C\in\mathcal F}(b_C I+K_C)
$$
is a separable expansion. To check the equality, keep a fixed set of $K_C$ factors and expand the remaining identities. Each nonempty family of additional disjoint components appears with all choices of signs and cancels. Only the empty extra family survives.

On a path, $Q$ factors on disconnected sets. For a length-$n$ interval,
$$
 Q_n=Q_{n-1}-\sum_{m=1}^n w_m Q_{n-m},\qquad Q_0=1 .
$$
Induction gives $Q_n\ge Q_{n-1}/z>0$ because $W(z)\le z-1$. On a ring proper subsets are path unions. For the full ring delete a marked column and use the path ratios. There are $m$ proper arcs of length $m$ containing that site. The negative charge divided by $Q_{N-1}$ is at most
$$
 \sum_{m<N}m w_m z^{m-1}+N z^{N-1}\sum_{m\ge N} w_m
 \le W'(z)\le1 .
$$
This establishes every required sign. Removing the initial invertible leg filters completes the proof. For a local limit of finite systems, all finite reduced restrictions remain separable across the leg cut by closedness. The limit is also in the local weak closure of convex mixtures of whole-leg products, by extending the finite components outside their windows with auxiliary product states.

## Numerical enclosure

The [implementation](../quantum_ruler/hot_legs.py) uses exact rationals and outward integer rounding. It encloses the first 15 single-interval integrals. For $a=x/2$ bound $e^{au}-1$ below coefficientwise by its degree-six Taylor polynomial. For the upper polynomial use the same first five terms and replace every remaining power $u^k$ by $u^6$ on the unit interval. Products have nonnegative coefficients. Integrate monomials exactly with outward rounding. The lower polynomial supplies the odd subtraction. Positive exponentials use the [42-term series and geometric tail](../quantum_ruler/bridges.py).

For $y\ge0$, $g_i(y)\le(2y+y^2)^i/i!$, by comparing coefficients. With $a_0=2(e^x-1)$ this gives $\lambda_{n+1}\le t a_0^n/n!$. For general finite $x$ choose a truncation $L$ large enough that $L+1>a_0$ and, for the evaluation below, $L+1>qa_0z$. The implementation uses $L=15$ with explicit range and ratio checks. For $n\ge L$ put $D=t/(1-a_0/(L+1))$. Then $\sum_{j>n}\lambda_j\le D a_0^n/n!$. Use this tail at $L$ to enclose $q$. Below $L$ use $B_n=A_n[\exp(\sum_{j>n}\lambda_j)-1]$. For $n\ge L$ use
$$
 B_n\le q^n\sum_{j>n}\lambda_j\le D(qa_0)^n/n!.
$$
The tail of $B(z)$ is at most $F/(1-r)$ with $F=D(qa_0 z)^L/L!$ and $r=qa_0z/(L+1)<1$. The derivative tail is at most $F[L/(1-r)+r/(1-r)^2]/z$. The upper evaluations use
$$
 W'(z)=-1+\frac q{1-B(z)}+\frac{(qz-1)B'(z)}{(1-B(z))^2}
          -\sum_m m\omega_m z^{m-1}.
$$
At $z=1.70$ the verified values give these conservative upper bounds.

| Temperature floor | $W(z)$, compare with 0.70 | $W'(z)$, compare with 1 | Decision |
|---:|---:|---:|---|
| 46 K | 0.702061 | 1.002255 | Open |
| 46.1 K | 0.696539 | 0.990156 | Separable legs |
| 50 K | 0.533568 | 0.657923 | Separable legs |
| 110 K | 0.129451 | 0.087680 | Separable legs |

The distinction from high-temperature results such as [Bakshi et al.](https://arxiv.org/abs/2403.16850) is the target cut and the treatment of the strong leg interactions by invertible filters. This is a sufficient criterion for one cut. The bounds are not asserted to be optimal.

```sh
python3 -S -m quantum_ruler verify examples/hot-legs.json reports/hot-legs.json
python3 -m unittest tests.test_hot_legs -v
```

The `qr-hot-legs/1` input must specify the *spectral diameter* bound per leg bond and the *sum of product norms* per rung in meV, plus a temperature floor in kelvin and a test argument $z>1$. The [tests](../tests/test_hot_legs.py) enumerate growth histories through nine commutators, compare integrated activities with independent quadrature, enumerate connected families on short rings and reconstruct cluster matrices from full finite Gibbs operators. A failed test is a reason to revisit the assumptions or proof. A positive partial transpose on a small ring would not by itself prove the result.
