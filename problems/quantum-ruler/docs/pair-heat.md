# Is a particular bond still entangled?

**The reduced state of one selected pair** can be certified on either side of a thermal change even when the rest of the magnet is unknown. Take a spin-half pair with isotropic antiferromagnetic exchange and bounded couplings to its surroundings. The following bounds allow an interacting, polarized and asymmetric environment. They require a thermal state of the entire system. They do not require equal pairs or spin rotation symmetry.

[Run the example](../examples/pair-heat.json) · [Checked report](../reports/pair-heat.json) · [Calculator](../quantum_ruler/pair_heat.py) · [Direct matrix checks](../tests/test_pair_heat.py) · [Application to measured rows](series.md)

## What changes in the copper nitrate models?

Use each strong-bond interval from the [three exchange scenarios](bridges.md#three-explicit-interaction-hypotheses). For this test all other contacts of either selected spin have only an **upper** budget $L=k_1+r$ in meV. They can be anisotropic and the two spins must have disjoint exterior neighbors for the first three temperature columns. No other terms may touch this pair. These are modeling assumptions, including the transfer of fitted quantities to local couplings.

| Exchange profile | $L$ per spin | Concurrence at 3.99 ± 0.05 K | At 4.19 K | At 5.05 K | Near 7 K, width alone |
|---|---:|---:|---:|---|---|
| dispersion | 0.162 | ≥ 0.01233 | ≥ 0.000505 | separable | separable |
| narrow | 0.126 | ≥ 0.042 | ≥ 0.02673 | separable | separable |
| aggregate | 0.130 | ≥ 0.054 | ≥ 0.03888 | separable | separable |

The last column uses the final point in `CopperNitrate_SdotS.dat` at 7.005510718789406788 K ± 0.05 K, tested over the enclosing interval [6.9555, 7.0556] K and allows a contact diameter of $2L$ with no disjointness condition. At 4.20 K the dispersion certificate is inconclusive. At 5.04 K so is the aggregate certificate. For a finite system with fixed interactions, continuity implies a change of pair status between the two common test temperatures. The bounds do not locate a unique onset, prove monotonicity or identify a thermodynamic phase transition. Every result applies only to the chosen pair. A [four-spin bridge](bridges.md) can contain quantum correlations even if all its cross pairs are separable.

## 1. One pair against an arbitrary environment

Use spin components $\mathbf S=\boldsymbol\sigma/2$ and write $P=|s\rangle\langle s|=I/4-\mathbf S_A\cdot\mathbf S_B$ for the singlet projector. Up to scalar shifts let
$$
 H=-J P+H_E+V+W,\qquad V=\sum_{a=x,y,z}(S_A^a X_a+S_B^a Y_a),\qquad J\ge0 .
$$
$H_E,X_a,Y_a$ act on the exterior and are Hermitian. Identities in those operators allow local fields. The defect $W$ may be arbitrary with spectral diameter at most $\delta$. Shift by a scalar to arrange $0\preceq W\preceq\delta I$. The result holds for every finite environment and every local limit of the resulting pairs with the same bounds. It need not hold for an arbitrary nonequilibrium reduced state.

Set $\beta=1/(k_BT)$, $k=\beta J$, $Z=3+e^k$, $f=e^k/Z$, $\eta=e^{-\beta H_E}/Z_E$ and $\tau=(e^{kP}/Z)\otimes\eta$. Thus $f$ is the isolated singlet probability. Let $R$ bound the ratio
$$
 \frac{\operatorname{tr}\exp[-\beta(-JP+H_E+V)]}{Z Z_E}\le R.
$$
The same ceiling holds with $W$ added by eigenvalue monotonicity. Define $A=Z R e^{\beta\delta}$. If $\rho$ is the actual pair marginal, $p=\operatorname{tr}P\rho$ and $C$ its concurrence, then
$$
 \boxed{\frac{e^k}{A}\le p\le1-\frac{3}{A},\qquad
  [2p-1]_+\le C\le[1-6/A]_+.} \tag{1}
$$
Here $[x]_+=\max(0,x)$. Both bounds coincide for an isolated pair with $R=1$ and $\delta=0$. A zero upper bound proves separability. The separately refined singlet ceiling in section 3 cannot simply be substituted for $1-3/A$ in the concurrence bound.

### Proof of (1)

For any unit pair vector $u$, resolve the exterior trace in an eigenbasis of $H_E$. Scalar Jensen in the spectral measure of $H$ on each such product vector bounds its exponential expectation from below by the exponential of its mean. Average over the exterior with weights from $\eta$ and apply Jensen again. With $p_u=\langle u|\rho|u\rangle$ this gives
$$
 p_u\ge A^{-1}\exp\!\left(k|\langle s|u\rangle|^2
     -\beta\operatorname{tr}[(|u\rangle\langle u|\otimes\eta)V]\right).
$$
Every maximally entangled vector has zero one-spin moments, so $p_u\ge1/A$ for each such vector and $p_s\ge e^k/A$. Completing to a maximally entangled basis also gives $p_u\le1-3/A$. For complementary product vectors $v=|a b\rangle$ and $w=|a^\perp b^\perp\rangle$ in local bases, their moments cancel. Thus $\sqrt{p_v p_w}\ge1/A$.

For clarity, a bound on maximally entangled overlaps alone would usually be insufficient. Use the [filtered witness characterization](order.md#concurrence-and-a-family-of-witnesses). The negative expectation that realizes positive concurrence has a negative unit eigenvalue on a maximally entangled vector $u$, a positive unit eigenvalue on an orthogonal maximally entangled vector $u'$ and eigenvalues $z,1/z$ on two complementary product vectors, $z>0$. Its negative expectation is bounded by
$$
 p_u-p_{u'}-z p_v-p_w/z\le (1-3/A)-1/A-2/A.
$$
This covers all local filters. The unfiltered singlet witness gives the lower bound. Full rank at positive temperature suffices for the finite argument and continuity handles limits.

### A contact diameter with no geometry assumption

In `width` mode take $w$ at least the spectral diameter of the **entire** $V$. By the [Golden–Thompson inequality](filter.md#2-a-local-comparison-that-does-not-commute), it suffices to bound $\operatorname{tr}\tau e^{-\beta V}$. In the spectral measure of $V$ under $\tau$ its mean is zero. The second derivative of the log moment generating function is the variance after exponential tilting. All these distributions have support of width at most $w$, hence variance at most $w^2/4$ by centering at the midpoint. Integrating twice proves
$$
 R=\exp[(\beta w)^2/8]\quad\text{is sufficient.}
$$
This and (1) also explain the linear penalty for the unrestricted defect and the quadratic penalty for contacts involving one pair site at a time.

## 2. More structure in the contacts

In `exchange` and `distinct` modes the interactions in $V$ are real $3\times3$ exchange matrices $K$ in $\mathbf S_i^{\mathsf T}K\mathbf S_j$, with $i=A$ or $B$ and $j$ an exterior spin half. Sum their matrix operator norms, separately for each endpoint. Each sum is at most $L$. Include any separate, nonconforming terms in $W$. By singular value decomposition every matrix of norm at most one is a convex combination of orthogonal matrices. Expand the diagonal singular values as means of signs. Each orthogonal matrix is a rotation or its negative. A unit contact is therefore a mixture of signed spin dots with one spin rotated. Its norm is at most $3/4$ and its spectral diameter at most one. Thus $\|V\|\le 3L/2$ and the previous $w=2L$ applies.

In `distinct` mode no exterior spin is contacted by both endpoints. Set $x=\beta L$ and
$$
 a=\frac{e^{3x/4}+3e^{-x/4}}{4},\qquad b=e^{3x/4}-e^{-x/4}.
$$
We can also take
$$
 R=a^2+\tfrac14 b^2(f-1/4). \tag{2}
$$

**Proof.** Each endpoint is a mixture of single contacts of full weight $L$, allowing zero or averaging opposite signs for slack. For no contacts use the zero operator. The trace exponential of an affine Hermitian family is convex. For example its second derivative is the integral of the trace of two copies of the perturbation between nonnegative exponential powers, hence nonnegative. It suffices to bound the partition ratio at all pairs of extreme contacts. Use Golden–Thompson against $\tau$ there. The two contacts commute since their supports are disjoint. Each exponential is a scalar times the identity plus a multiple of a rotated spin dot. Their coefficients in absolute value are bounded by $a,b$, respectively. For the reversed sign use the same formulas at $-x$ and compare Taylor coefficients, which are nonnegative at $x\ge0$. These bounds also cover an absent contact.

The single spin-dot expectations vanish. For the product term use $\langle S_A^i S_B^j\rangle_\tau=-(f-1/4)\delta_{ij}/3$. The remaining rotated spin dot on the two exterior spins has norm $3/4$ even in a correlated bath. This gives (2). The code takes the smaller of the applicable upper bounds.

## 3. A signed second-order estimate for a warm reference

The [temperature calibration audit](series.md) needs a tighter interval for the singlet probability. Use either exchange model with $W=0$, $0\le k\le1$ and $x\le1$. No disjointness or bath symmetry is needed. The reference average of $V$ vanishes. Convexity bounds the actual partition function below by $Z Z_E$.

Expand the centered numerator $\operatorname{tr}(P-fI)e^{-\beta H}/(Z Z_E)$ in powers of $V$. Its constant and linear terms vanish. Equivalently it is the derivative of the normalized partition function with respect to $k$ at fixed $\beta,V,H_E$. For $0\le u\le1$ put
$$
 A_\pm(u)=\tfrac14\sum_a\operatorname{tr}
   \eta^{1-u}(X_a\pm Y_a)\eta^u(X_a\pm Y_a).
$$
These functions lie in $[0,3L^2/4]$. In the eigenbasis of $\eta$ apply the weighted arithmetic-geometric mean inequality to the two probability powers, and use $\|X_a\|,\|Y_a\|\le L/2$.

The quadratic term **before** differentiation is
$$
 \frac{\beta^2}{2Z}\int_0^1
  [(e^{k(1-u)}+e^{ku})A_-(u)+2A_+(u)]\,du .
$$
Indeed cyclicity and $u\leftrightarrow1-u$ symmetry reduce the ordered exponential integral to half the single integral of $\operatorname{tr}\tau^{1-u}V\tau^u V$. The three vectors $2 S_A^a|s\rangle=-2 S_B^a|s\rangle$ are an orthonormal triplet basis. On the triplet subspace each compressed spin is half the spin-one generator, whose squared trace per direction is two. These identities give the two channels.

After differentiation the coefficient of $A_+$ is negative. The other kernel is
$$
 K(u)=\frac{(1-u-f)e^{k(1-u)}+(u-f)e^{ku}}{Z}.
$$
It is nonnegative since $f\le1/2$ and the larger exponential multiplies the larger coefficient. Its integral equals
$$
 I=\frac{2}{Z}\sum_{m\ge0}\frac{k^m}{m!}
 \left(\frac1{m+2}-\frac f{m+1}\right).
$$
Hence the quadratic term of the centered numerator lies in $[-3x^2 f/(4Z),\,3x^2 I/8]$.

### Why the higher-order bound survives a large exterior

For $n\ge2$ and nonnegative $s_j$ summing to one,
$$
 \left|\operatorname{tr}(P-fI)\tau^{s_0}V\tau^{s_1}\cdots V\tau^{s_n}\right|
 \le (1-f)\operatorname{tr}(\tau V^2)\|V\|^{n-2}. \tag{3}
$$
To see this, allow arbitrary imaginary shifts of the $s_j$. At a vertex of the simplex all real weight is in one power. Split that power of $\tau$ into two square roots. The adjacent two copies of $V$ have Hilbert–Schmidt factors of norm $\sqrt{\operatorname{tr}(\tau V^2)}$. Any adjacent imaginary powers are unitary and commute with the square roots. The possible adjacent $P-fI$ also commutes with them and costs at most $1-f$. Bound the remaining factors by operator norm. Apply the three-lines theorem along the segment between any two real points already bounded for every imaginary shift. The function is analytic in the segment parameter on a vertical strip and uniformly bounded there by finite dimension. Imaginary translations only shift the unitary powers. Iterating convex combinations of vertices proves (3).

Finally $\operatorname{tr}(\tau V^2)\le L^2[3/8+(f-1/4)/2]$. The two diagonal sums use the maximally mixed one-spin marginals and $\|X_a\|,\|Y_a\|\le L/2$. For the cross terms use the reference spin correlations from section 2. The integration simplex has volume $1/n!$. The sum of absolute contributions at $n\ge3$ is therefore at most
$$
 E=(1-f)\left[\tfrac38+\tfrac12(f-\tfrac14)\right]\tfrac49
       [e^{3x/2}-1-3x/2-(3x/2)^2/2].
$$
Divide the centered numerator by the actual partition ratio, at least one. A valid two-sided result is
$$
 f-\frac{3x^2 f}{4Z}-E\le p\le f+\frac{3x^2 I}{8}+E. \tag{4}
$$
The calculator intersects (4) and (1) for the singlet probability. Only the upper bound proved with all filtered witnesses is used on concurrence.

## Replay and numerical limits

```sh
python3 -S -m quantum_ruler analyze examples/pair-heat.json
python3 -S -m quantum_ruler verify examples/pair-heat.json reports/pair-heat.json
python3 -m unittest tests.test_pair_heat -v
```

In `qr-pair-heat/1`, temperatures and $J$ are intervals. The same field `budget_meV` means $w$ in `width` and $L$ **per endpoint** otherwise. `extra_width_meV` is $\delta$. Check for double counting, missing bonds and sample transfer. The energy conversion is $0.086173\le k_B\le0.086174$ meV/K.

The implementation uses rational intervals. For exponentials it splits the argument into equal pieces of size at most four, uses degrees 31 and 42 for the lower and upper sums, bounds the upper remainder by a geometric series and rounds outward. The response kernel uses 30 nonnegative terms with a geometric tail, lowering $Z,f$ in the subtracted expression for an upper bound. The code encloses products of positive factors separately. Large dimensionless inputs outside the numerical screens return open. Finite matrix tests exercise asymmetric and complex environments and shared contacts. They are checks of the implementation. The proof is independent of those examples.

This is a derivation for the stated hypotheses. No literature priority or experimental identification of a transition is asserted.
