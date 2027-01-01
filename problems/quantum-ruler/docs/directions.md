# What a peak says about the number and separation of spins

A magnetic neutron detector usually combines spin directions. If we know the combination, we can test it directly. Here are two results for spin one-half.

* An average over three orthogonal directions gives stronger bounds on the size of a required factor. They hold for arbitrary spatial phases, mixed states and arbitrary factor shapes, with no symmetry imposed on the pure vectors in a decomposition.
* On a triangular lattice an explicit search over small patches gives a bound on **diameter**. This also handles waves measured slightly away from a Brillouin-zone corner. Two spin directions can already be enough.

These are statements about a calibrated observable. Converting a particular neutron reduction to that observable requires separate checks in [the evidence ledger](evidence.md). The material calculations in this release are sensitivity tests.

## Definitions

Use $N$ spin halves. For site phases $\theta_i$ and a unit direction $u$, put
$X_u=\sum_i \cos\theta_i\,S_i^u$ and $Y_u=\sum_i \sin\theta_i\,S_i^u$. Write

$$
f_u=\frac{F_Q(X_u)+F_Q(Y_u)}N,\qquad
D_p=\frac{1}{p}\sum_{a=1}^p f_{u_a}
$$

for $p$ orthogonal unit directions. The two quadratures count the Fourier wave once. In scattering this entails the appropriate average over opposite momenta. Use $F_Q=4\,\mathrm{Var}$ on pure states. Equilibrium spectroscopy uses the [thermal filter](spectroscopy.md). The three-axis quantity is the common spin-half convention of dividing the trace of the Fisher density by three. The two-axis quantity is the mean over the transverse plane with equal weights.

For each momentum use a fixed positive spin response with unit trace. An energy-dependent or site-dependent response cannot be put in this form without a reduction or conservative bounds. Taking a nonnegative normalized average over momenta preserves every upper bound uniform on their support. The response may rotate between wavevectors. An instrument window in recorded momentum does not by itself bound true momentum.

## The size bound

Suppose there is a decomposition into products with no pure factor bigger than $k$. Then

$$
D_1\le B_1(k)=k,\qquad
D_2\le B_2(k)=\frac{k+2}{2}-\frac{[k\ {\rm odd}]}{2k},
$$

$$D_3\le B_3(k)=\frac{k+4}{3}-\frac{2[k\ {\rm odd}]}{3k}\quad(k\ge2),
\qquad B_3(1)=2/3.$$

Square brackets denote an indicator, one if the condition holds and zero otherwise. The strict inequality $D_p>B_p(k)$ forces depth at least $k+1$. The bounds are nondecreasing in $k$. For a factor entirely included in the measurement, replace $B_3(3)$ by two using the [centered trimer bound](#why-the-spin-trace-can-skip-depth-three). For a general positive direction matrix with ordered eigenvalues $a\ge b\ge c\ge0$ adding to one, use

$$(a-b)B_1+2(b-c)B_2+3c B_3.$$

Indeed the response is a convex combination of the first axis, the average of the first two and the full average. This construction also works for the diameter caps below. These upper bounds need not be tight when combined.

### Proof

Quantum Fisher information is convex. In a pure product the variance of each sum is additive over factors. For a factor of $n$ spins, replacing each variance by its second moment gives an upper bound from the largest eigenvalue of

$$
H_p=\sum_{i,j}\cos(\theta_i-\theta_j)
       \sum_{a=1}^p S_i^{u_a} S_j^{u_a}.
$$

The normalization of this bound per site of the factor is $4/(pn)$. For one direction all spins commute and the phasor sum of $n$ numbers of modulus $1/2$ has squared modulus at most $n^2/4$.

For two directions choose them as $x,y$. The diagonal part is $n/2$. The remaining matrix in the $z$ basis exchanges opposite spins with amplitude $\cos(\theta_i-\theta_j)$. Replace a vector by its componentwise absolute value and all these hopping amplitudes by 1. Its expectation can only increase. The comparison operator is $J_x^2+J_y^2$ with $J$ the total spin of the factor. Its maximum is $(n/2)(n/2+1)-[n\ {\rm odd}]/4$. This proves $B_2$.

For three directions write $c_{ij}=\cos(\theta_i-\theta_j)$ and $p_{ij}$ for the singlet probability. For any set of $m\ge1$ other spins at one site $i$,

$$
\sum_{j\ {\rm in\ set}} p_{ij}
= m/4-\left\langle{\bf S}_i\cdot\sum_j{\bf S}_j\right\rangle
\le (m+1)/2.
$$

This follows by coupling spin one-half to a total spin $s\le m/2$, for which the product is at least $-(s+1)/2$. Choose the set of neighbors with $p_{ij}>1/2$. Thus $w_{ij}=\max(0,2p_{ij}-1)$ is a fractional matching, meaning its weights incident on any site sum to at most one.

Using $z=\sum_i e^{i\theta_i}$ gives

$$
\langle H_3\rangle=\frac n2+\frac{|z|^2}{4}-2\sum_{i<j} c_{ij}p_{ij}
\le\frac{n^2}{4}+\frac n2-\frac12\sum_{i<j}(1-|c_{ij}|)
+\sum_{i<j:\ c_{ij}<0} w_{ij}.
$$

For positive cosines drop the last negative term in the equality, and for negative ones use $2p_{ij}\le1+w_{ij}$ and $|c_{ij}|\le1$. The final sum is at most $n/2$. For odd $n$ we can save a further $1/2$.

* If the negative-cosine graph is bipartite, sum its degrees on the smaller side. The last sum is at most $(n-1)/2$.
* Otherwise choose any anchor and classify the other unit phasors by the sign of their scalar product with that anchor. Put zeros on the nonnegative side with the anchor. There is a negative edge within a side. The anchor and its two endpoints, after possibly reversing the anchor, have all three pairwise scalar products nonpositive. The squared norm of their sum is nonnegative. Hence these three absolute scalar products sum to at most $3/2$. Already their contribution to the subtracted term is at least $3/4$.

This proves the stated ceiling for all $n\ge2$. A pure single spin has summed variance $3/4-1/4=1/2$, giving $2/3$ per site. Take the site-weighted average over factors, then the ensemble average. The proof also bounds the expected factor size seen by a uniformly chosen site from below by $3D_3-4$ or $2D_2-2$ respectively.

### Why the spin trace can skip depth three

The uncentered calculation gives $19/9$ for three sites. For a complete three-site factor we can do better by subtracting the unavoidable local means. The result is that **a normalized trace strictly larger than two forces a factor of at least four spins**, at arbitrary spatial phases. A product of singlet pairs at opposite phases attains two. The jump is specific to the equally weighted three-axis response.

Here is the main step of the [trimer proof](../paper/scan.tex). For a pure trimer write $s_i=\langle{\bf S}_i\rangle$, $C_{ij}=\langle{\bf S}_i\cdot{\bf S}_j\rangle-s_i\cdot s_j$ and $c_{ij}=\cos(\theta_i-\theta_j)$. The six variances sum to

$$V=9/4-\sum_i |s_i|^2+2\sum_{i<j} c_{ij} C_{ij}.$$

The connected correlations lie in $[-3/4,1/4]$. When their signs cannot be aligned by site signs, the pair bounds and total spin give $V\le17/4$. Otherwise the maximum is bounded by a signed sum of three spins. The nontrivial choice has one minus sign. Couple the first two spins to spin one, then couple to the third. A rotation aligns the projected spin-half doublet with the positive magnetic axis. Subtracting a free offset $h$ in this direction and diagonalizing the two-dimensional block gives the exact maximum over pure trimers,

$$\min_{0\le h\le1/2}\left[13/4-h+h^2+\sqrt{9/4-2h+4h^2}\right]=4.4507437\ldots < 9/2.$$

After multiplication by $4/9$ this is strictly below two. Convexity of Fisher information and additivity in pure products now give $B_3(3)=2$ for the full-system question. If a fourth site outside the region can purify the trimer, the rotation step need not work. In that case retain $19/9$.

### Spatial selection by averaging

Suppose spatial phases can be varied by regional shifts with $\mathbb E e^{i(\phi_r-\phi_s)}=0$ for every distinct pair of regions, with no aliases. For example a complete, uniform discrete Fourier average transverse to a family of parallel chains does this for different chains. The same direction matrix and the same longitudinal kernel must be used throughout the average. Apply convexity first, then average the pure variances. All cross-region terms vanish. The proof now applies to **the intersection of each factor with each region**, even if other sites in the factor belong to other regions. One-site and three-site intersections can be mixed. Use $B_3(1)=1$ and $B_3(3)=19/9$ for this version.

Consequently a sufficiently high transverse average can guarantee at least $k+1$ spins of one factor on the **same chain**, spanning at least $k$ steps on a line. For ordered sites of a large ring take the shortest containing interval. There is no assertion that every intervening spin belongs to the factor. Without this averaging, a large factor could instead spread between many chains. The record field `intersection_if_dephased` is the conditional intersection test. A narrow transverse cut in a neutron experiment does not justify it.

## Triangular lattice at finite resolution

Coordinates $(x,y)$ are integers on basis vectors of length $a$ at 120 degrees. Squared lengths in units of $a^2$ are $x^2+y^2-xy$. Take $\theta=2\pi(hx+ky)$ and the closed window $|h-1/3|,|k-1/3|\le1/40$ in reciprocal lattice units. The following upper bounds hold for products in which **each factor lies in one layer and has diameter strictly below the stated value**. Different components can choose different layers, positions and shapes. Even disconnected sets are included.

| Diameter strictly below | One direction | Two equal directions | Trace divided by three |
|---|---:|---:|---:|
| $\sqrt7\,a$ | 4.51 | 3.14 | 2.51 |
| $3a$ | 5.15 | 3.42 | 2.82 |

A violation forces some weight on a larger diameter or a factor touching multiple layers. Uniform dephasing between layers instead gives the bound on a single layer intersection. A simultaneous violation of the size and diameter limits with the **same statistic** forces both properties on the same factor. Every factor obeying either restriction would contribute at most the larger cap. With layer dephasing use the intersection size cap.

### Reproduce the finite proof

Run `python -m tools.verify triangle`. The [checker](../tools/triangular.py) uses the following construction.

1. For squared length strictly below $s$ each pair has integer squared length at most $s-1$. This bounds each coordinate difference in magnitude by $\lfloor\sqrt{4(s-1)/3}\rfloor$. Translate the coordinate minima to zero. Enumerate every clique in that finite box, skipping only sets of size one to three which obey the universal caps. Quotient by translation, swapping coordinates and reversing both coordinates. These preserve the diameter and the supremum on this window since cosines are even. The counts for $s=7,9$ are 29 and 329, respectively. There are at most nine sites.
2. Grid the momentum box with mesh $d$. For each vertex round each pair cosine to an even multiple of $2^{-40}$ with a certified error at most $10^{-9}$ using the alternating Taylor bounds in the spectral module. The off-site part of $H_p$ is a sum over unordered pairs of twice their $p$-direction product times the cosine. The norm of that product including the two is at most $p/2$. After normalization the rounding cost is at most $(n-1)10^{-9}$.
3. One axis uses all sign strings up to global reversal. Two axes preserve total $S^z$, so test all sectors up to spin inversion. Three axes give a rotation scalar and every total-spin representation has a member with $S^z=0$ or $1/2$ up to sign. Only the central sector is needed. In each matrix the on-site contribution after normalization is one. For a proposed cap on the remaining term, subtract the integer matrix from the downward-rounded scalar cap times identity, giving $M$. A floating Cholesky factor only proposes an integer array $X$. The checker proves $M-XX^T$ has nonnegative diagonal and is diagonally dominant using signed 64-bit integers. Its explicit bounds limit dimension to 126, entries of $X$ to $8\cdot2^{20}$ and entries of $M$ to $52\cdot2^{40}$. The row absolute sums, including the intermediate dot products, fit.
4. Linear interpolation on an interval has error at most $\|f''\|_\infty d^2/8$. Interpolate first in one coordinate, then in the other. Each cosine error is bounded by $\pi^2 d^2(\Delta x^2+\Delta y^2)/2$. The normalized operator error is at most $10d^2\sum_{i<j}(\Delta x^2+\Delta y^2)/n$ using $\pi^2<10$. The largest eigenvalue of the interpolated matrix is at most the largest of the four vertex bounds by convexity. Both the rounding and interpolation costs are subtracted from the proposed cap **before** testing the vertices. A failed coarse grid is retried with a finer grid. Every shape must pass at some grid.

As a check on the scale of the result, six neighbors around a vacant center have three sites of each of two phases. At the corner the three-axis operator is $J_1^2+J_2^2-{\bf J}_1\cdot{\bf J}_2$. Coupling two spins $3/2$ to zero gives $D_3=2.5$ on a pure block. Any proposed limit below that would fail. The finite-window cap 2.51 is close to this obstruction.

## Experimental interpretation and prior work

For an ideal unpolarized in-plane measurement with $g_x=g_y=g_{ab}$ and $g_z=g_c$, average equally over the symmetry-related scattering directions with **the same spatial phase kernels up to reversal**. The normalized effective spin weights are

$$
\left(\frac1{2(1+t^2)},\frac1{2(1+t^2)},\frac{t^2}{1+t^2}\right),\qquad t=g_c/g_{ab}.
$$

The average in-plane transverse projector is half the identity on that plane. The perpendicular component has unit weight. `star` uses $t=3/5$ and `star-box` covers $3/8\le t\le6/7$. As functions of the last weight, the nested caps are piecewise affine. At equal weights the trace bound is lowest, so the maximum on this interval occurs at an endpoint. The direction matrix must hold pointwise after matching reduced momenta and polarization, or its discrepancy must be budgeted. Rotation of an entire finite bin can change which spatial Fourier component it tests. Folding symmetry-related intensities does not by itself establish the hypothesis. For **fully separable** spins only the averaged direction matrix matters since the singleton variance sum is independent of phase. The exact separable cap is one minus its smallest eigenvalue.

Averaged Fisher witnesses have a history in quantum metrology, including [Hyllus et al.](https://arxiv.org/abs/1006.4366). [Yan et al.](https://arxiv.org/abs/2612.37741) obtain the even expression $(k+4)/3$ at the staggered wavevector for a singlet under different measurement assumptions. Here both quadratures and the specified component average are essential. The proof uses singlet sharing, related to weighted spin-star bounds in [quantum Max Cut](https://doi.org/10.4230/LIPIcs.ICALP.2024.105). The all-phase odd-size correction, spatial selection and finite patch computations are derived here. This is a research result to check independently. No priority claim is made.
