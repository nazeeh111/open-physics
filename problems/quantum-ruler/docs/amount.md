# How much concurrence can one entropy budget support?

For a spin-half magnet let $C_{ij}$ be the concurrence of the **physical two-spin marginal**, between zero for a separable state and one for a maximally entangled pair. Use natural logarithms. For a state on $N$ spins of entropy $S$, the following inequalities do not require translation symmetry, a Hamiltonian, low polarization or equivalent bonds.
$$
 \sum_{ij\in F} C_{ij} \le
 \frac{N\log2-S}{\log(1+\sqrt2)},\qquad
 \sum_{ij\in M} C_{ij} \le
 \frac{N\log2-S}{\log((3+\sqrt5)/2)} . \tag{1}
$$
$F$ is any collection of disjoint paths and $M$ is a matching of disjoint pairs. Neighboring links in a path share a site. Each inequality applies to a chosen set of edges. Entropy cannot be spent independently on several directions and the resulting upper limits interpreted as one joint constraint on their union.

[Calorimetry and paired work](entropy.md) · [Conditional selection of two ion levels](levels.md) · [Independent numerical checks](../tests/test_amount.py)

An example illustrates the difference between a count and an amount. The [paired work design](../reports/entropy-work.json) would place mean concurrence on a perfect warm matching below 0.07077. The specified cold anchor gives at least 0.50. Thus the mean must drop by at least 0.42923, whereas only about 2.65% of matched pairs are forced to go all the way to zero by the separate entropy count. No such precision work curve was analyzed here.

## The two sharp local coefficients

Write $L=\log 2$ and $j(A,B)=S(AB)-[S(A)+S(B)]/2$. For every two-qubit state,
$$
 j+\log(1+\sqrt2)\,C\le L,\qquad
 S(AB)+\log((3+\sqrt5)/2)\,C\le2L . \tag{2}
$$
Each coefficient of $C$ is the largest possible with the given right side. The [path chain rule](entropy.md#why-one-measurement-can-constrain-all-distances) and subadditivity for the matching prove (1). Products attain the matching coefficient. We do not infer joint attainability of the path coefficient on an entire long chain.

### 1. A four-dimensional reduction

Separable states satisfy (2) by subadditivity. For a full-rank entangled state use the optimal [determinant-one filtered witness](order.md#concurrence-and-a-family-of-witnesses) in its local bases. It has diagonal $z,0,0,1/z$ and unit entries at $(01,10)$ and $(10,01)$. Its negative expectation equals $C$. Mix identical phase shifts on both qubits, then mix with the site-interchanged state. These operations preserve this witness and cannot increase concurrence by its convexity and invariance. The witness lower bound guarantees equality. Both entropies in (2) can only increase, by concavity of $j$ and of joint entropy. After a local phase flip the state has form
$$
 \tfrac12\begin{pmatrix}
  r+m&0&0&0\\
  0&1-r&t&0\\
  0&t&1-r&0\\
  0&0&0&r-m
 \end{pmatrix},\qquad |m|\le r,\quad 0\le t\le1-r .
$$
The [Wootters formula](https://arxiv.org/abs/quant-ph/9709029) gives $C=t-\sqrt{r^2-m^2}>0$. Indeed the four square roots in that formula are $(1-r\pm t)/2$ and twice the value $\sqrt{r^2-m^2}/2$. Full-rank approximation and continuity cover singular inputs.

### 2. Controlling the unequal populations

Write $h$ for binary entropy, $H(x)=h((1+x)/2)$. Then
$$
 H(x)\le L\sqrt{1-x^2},\qquad -1\le x\le1.
$$
One proof uses $x=\tanh u$, $u\ge0$. The derivative of $H(\tanh u)\cosh u$ has the sign of $\tanh u\log(2\cosh u)-u$. This is nonpositive since $u\coth u-\log(2\cosh u)$ decreases to zero. Differentiate and use $\tanh u\le u$. At $u=0$ the ratio is $L$.

For any $k\ge L$, diagonalizing the two blocks gives
$$
 \begin{aligned}
 S(AB)+k C
 &= h(r)+rH(m/r)-k\sqrt{r^2-m^2}\\
 &\quad +(1-r)H(t/(1-r))+kt\\
 &\le h(r)+(1-r)\log(2\cosh k).
 \end{aligned} \tag{3}
$$
The first two terms after $h(r)$ sum to at most zero. For the other block maximize $H(x)+kx$ at $x=\tanh k$. The two marginal entropies equal $H(m)\ge H(r)$. Equality is possible in all these bounds at $m=r$, $t=(1-r)\tanh k$.

### 3. Optimize the remaining population

For the joint entropy, (3) is maximized at $r=1/(1+2\cosh k)$ with value $\log(1+2\cosh k)$. Put $k=\log((3+\sqrt5)/2)$ to get $\cosh k=3/2$. This proves the second part of (2). For the conditional average subtract $H(r)$ from the right side of (3). The derivative is
$$
 \log\frac{\sqrt{1-r^2}}{2r\cosh k}.
$$
It is decreasing and vanishes at $r_*=1/\sqrt{1+4\cosh^2 k}$. Substitution gives a maximum of
$$
 \log\!\left(\frac{1+\sqrt{1+4\cosh^2 k}}{2}\right).
$$
At $k=\log(1+\sqrt2)$ this equals $\log 2$, proving the first part. The two choices of $k$ exceed $L$. For $j$ take $r=m=1/3,t=\sqrt2/3$. For $S(AB)$ take $r=m=1/4,t=\sqrt5/4$. The respective equalities occur with strictly positive concurrence, proving sharpness.

This derivation uses the known local-filter form and two-qubit concurrence. Related mixed-state optimizations include [Wei et al.](https://doi.org/10.1103/PhysRevA.67.022110). The distinction between full and conditional entropy is essential when going from disjoint pairs to paths.

## Applying the bound

With conditional doublet selection, multiply each concurrence by its probability of successful selection, as in [the level-counting proof](levels.md#1-the-entropy-cost-after-local-selection). Concavity of $j$ permits averaging unobserved flags. For the worked KYbSe₂ hypothesis the mean concurrence conditional on selection, averaged with the actual success weights at **one fixed displacement**, is at most **0.14205** even without a translation-invariant state. The displacement-average density matrix itself is separable. Convexity allows both statements to hold.

The code uses outward bounds for square roots and logarithms. It uses the lower bounds for the two positive coefficients when dividing an entropy deficit. A positive loss or mean decrease from a cold anchor depends on that calibration as well as the warm entropy hypothesis.
