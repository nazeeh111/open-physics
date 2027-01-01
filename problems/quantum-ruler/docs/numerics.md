# Numerical proof boundary

The search may change with machine arithmetic. To reproduce the result it suffices to exceed the stated one-sided thresholds. The admissible state space and the final inequalities never depend on a floating convergence flag.

## Open sections and the staggered chain

For every graph used here the reflection lemma in [the proof](geometry.md) gives a ground vector in the zero total magnetization sector. For the chain use a reflection across two opposite bonds, reversing the alternating sign. For the open rectangles use the row reflection, reversing the longitudinal fields. Both commute with total longitudinal spin. Rotating one sublattice by $\pi$ around $z$ makes the off-diagonal hopping entries nonpositive.

Write $D$ for the denominator of the integer edge and field strengths $J,h$. Define $K=2(CI-DH)$ with $C=\sum J/4+\sum |h|/2$. Each unlike spin pair contributes $J$ to the diagonal and to the exchanged neighbor. Each site aligned with its field adds $2|h|$ to the diagonal. For a positive vector $z$ and a rational $c$ with $Kz\le c z$, similarity by $\operatorname{diag}(z)$ bounds the spectral radius by $c$. Thus $E_0\ge (C-c/2)/D$. The program reconstructs every row and checks this inequality with unsigned 128-bit integers after the floating search. Row-sum caps, word lengths and the ceiling division are explicit in the source.

For a field grid with spacing $h$ and penalty $A x^2$, concavity of the ground energy before the penalty gives a lower bound by the smaller adjacent penalized endpoint minus $Ah^2/4$. Grids cover $[0,1/2]$ inclusive. The chain uses $h=1/24$, $A=r/2$. The two-rung and eight-rung rectangles use $1/64$ and $1/16$, with $A=2$ in both. The eight-rung result is divided by 16 for a per-spin cost.

## The 32-spin sector

The sector has $\binom{32}{16}=601080390$ spin strings. Translations and reflections of the ring, exchange of rows and simultaneous spin reversal preserve every row of the nonnegative comparison up to permutation. The program gives the same positive weight to members of each orbit. This reduces storage to 4,714,154 representatives. The proof requires only a single positive comparison vector. It does not assume the ground vector is symmetric.

The enumerator orders two row bit strings lexicographically. To minimize a pair under the group, first choose its row order and possible complement. Minimize the first row over the dihedral transforms, then minimize the second over **all** the transforms giving that first row. Every representative occurs because both rows are enumerated at complementary Hamming weights. The sum of group size divided by stabilizer size must equal the sector dimension. The row check regenerates each exchanged string. Each positive double is converted to an integer mantissa and exponent. Neighbor mantissas are rounded up when aligned to the current row's exponent. The final cap has denominator $2^{20}$ and uses checked 128-bit integer products. A second canonicalization procedure is sampled as a regression check. Small rings are also compared with a separate calculation that uses no orbit reduction.

## The 16-spin pressure

Eight periodic rungs give an upper bound on the thermodynamic log partition function per spin as proved by the column argument. Here every magnetization sector matters. A half translation, an axial reflection and the exchange of legs are commuting involutions. Spin reversal supplies a fourth involution in the central sector and relates opposite noncentral sectors. For each sign character, keep one signed orbit vector per compatible orbit. If a stabilizer wants negative sign the vector is zero. The vectors have disjoint supports within a character and different characters are orthogonal. The multiplicities are checked against the sector dimensions.

Let $L$ represent the integer-scaled Hamiltonian in these unnormalized orbit coordinates and let $D$ list the orbit lengths on the diagonal. Then $DL=L^T D$. The symmetric matrix $A=D^{1/2}LD^{-1/2}$ is used for numerical proposals. The solver returns an integer grid of candidate eigenvalues $\Lambda$ and a rational matrix $Y$ of orbit amplitudes. Set $B=D^{1/2}Y$. A coarser rounded copy of $Y$ gives a Gershgorin lower bound of 0.81 on the squared singular values of the corresponding coarse $B$. Its Frobenius difference from $B$ is bounded by 0.1. Thus the smallest singular value of $B$ is at least 0.8.

Form the residual $R=AB-B\Lambda=D^{1/2}(LY-Y\Lambda)$ exactly before rounding its magnitudes up. If $B=UP$ is its polar decomposition, $M=U^TAU-\Lambda$ solves

$$MP+PM=U^TR+R^TU.$$

In the eigenbasis of $P$ all entrywise divisors are at least $2(0.8)$. Hence $\|M\|_2\le\|M\|_F\le\|R\|_F/0.8$. Subtracting this last upper bound from every ordered proposal gives simultaneous lower eigenvalue bounds by Weyl's inequality. No gaps or nondegeneracy are assumed.

The checker uses signed integer arrays with explicit dimension and amplitude guards. The Gram entries are exact 32-bit products since every partial dot product is bounded by Cauchy–Schwarz and the column squared norms. The residual uses 64-bit operations. Round its magnitudes up before squaring and use Python integers to combine the row totals. Eigenvalue bounds are rounded down to millionths before collecting their multiplicities. For $x\ge0$, $e^{-x}\le(1+x/2^{21})^{-2^{21}}$. Evaluate this upper bound by repeated upward-rounded fixed-point squares and bound the final log from above by a checked finite exponential series.

## All displacements in a ladder

The [pair-range proof](pairs.md) uses eight-rung rings with two added exchange patterns and open sections of two through six rungs. For the tilted ring the reversal sends column `i` to `1−i` to preserve the staggered long bond. The independent code checks coupling invariance for each permutation and every composition. [The finite-spectrum checker](../tools/transfer.py) uses the same residual argument for upper and lower eigenvalues. It checks the directed log-partition intervals in [the pressure table](../quantum_ruler/data/ranges.json). The [off-grid calculation](../quantum_ruler/pair_grid.py) uses an affine majorant and the polynomial `(u²−1)(2u+5u²)²` on each of 896 closed regions. Neither a sampled temperature grid alone nor extrapolation of a fitted correlation length would give this result.

## Reference cells at nonzero field

The four-rung open reference in [the field proof](thermal.md) has only 256 states. In the sign-rotated basis, write $X=(H/T+sI)/2^{12}$ with an arbitrary rational shift $s$ for conditioning. Check the spectral radius is at most $1/2$ by absolute row sums. For such scalar arguments $e^{-x}\le1-x+x^2$, by Taylor's theorem. Form this polynomial as a matrix and require every entry nonnegative. Raising both eigenvalue functions to the same even power preserves the spectral inequality since both are functions of $X$. Replacing each nonnegative matrix entry by an upper dyadic approximation and squaring with upward rounding preserves the entrywise upper bounds. Trace, log and undo the shift. Every multiplication has a checked no-wrap condition.
