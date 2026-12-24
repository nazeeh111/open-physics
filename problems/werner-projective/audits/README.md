# Supplemental checks

The [proof archive](../paper/arxiv/violation.tar.gz) is self-contained. These additional calculations can be run independently of its verifier. Use Python 3.11 or later with assertions enabled. Only the comparison with Prospe Labs needs a C++20 compiler with 128-bit integers.

## Direct coverage in Cartesian coordinates

Run `python3 -ESB cartesian.py` from this directory. It reads the [654 comparison records](../violation/charts.bin) and checks their digest. It assumes the individual sign guarantees of the records, which are the subject of the [two full calculations](../violation/README.md).

Use the moment reduction and the lower bound in Lemma 2.1 of the [paper](../paper/violation.pdf). This check expands the two-angle constant terms in (9) by counting walks with steps in the two variables and their inverses. The first-moment bands are those of Table 1, extending its first band down to zero as in Section 2.1. In a solid $x\in[X_0,X_1]$, $y\in[Y_0,Y_1]$, $q\in[q_0,q_1]$, the case with $s\in[s_0,s_1]$ and $\Delta<d$ requires

$$
s_0 < d+(X_1^2+Y_1^2)/4,\qquad
\Delta\le\min\{d,s_1-(X_0^2+Y_0^2)/4\}.
$$

Use the largest upper bound of all possible cases. A chart that can cover the solid must have a sufficient threshold. The program proposes a single angle $\psi$ for that entire solid. A floating-point guess only selects candidates. The certificate uses its integer multiple of $10^{-12}$ radians. With the stored centre $(a,0,c,d')$ it bounds the squared distance directly by evaluating

$$
x^2+y^2+a^2+c^2+(d')^2-2ax\cos(3\psi)
-2y\left[c\cos(q+5\psi)+d'\sin(q+5\psi)\right].
$$

This expression is convex in each amplitude. It is also convex in the phase on every accepted interval. Indeed $c\ge0$, $5|d'|\le3c$ and $|q+5\psi|\le4/5$ imply that the square bracket is at least $c/5$ by $\cos t\ge1-t^2/2$ and $|\sin t|\le|t|$. This makes the second derivative of the distance squared in $q$ nonnegative. The maximum is therefore attained at a corner. The script uses the two endpoint minima of the bracket and the endpoint maxima for the amplitudes. Since $|3\psi|\le1$ is also tested, the Taylor polynomials through degree 15 with remainder $1/16!$ and directed integer rounding suffice.

The initial phase interval extends through $0.523598775599>\pi/6$, checked by the alternating series in Machin's identity. Each bisection covers its parent, including the dividing plane. The reference run visited 80,695 nodes. It excluded 1,679 leaves by the moment bounds and covered the other 38,669 leaves using all 654 records. The smallest certified difference between the squared radius and the upper bound on squared distance was above $1.49\cdot10^{-9}$. The direct test never needs to certify a polar angle for a stored centre.

## Direct computation of the vector score

Run `python3 -ESB coordinates.py`. This test reads only the three integer tables in `matrix.json`. It uses the direction error bounds of Calculation 7.1 and evaluates the vector score without the taper multiplier formula.

Write $P=4096$, $c_j$ for the tabulated cosines extended to all $P$ longitudes, and $t'_{ii'}$ for the approximate dot product in equation (47). Here all tildes include the division by $S_0=2^{128}$. For any integer $0\le m\le12$, let

$$
A_m=\sum_{i,i'}\widetilde\omega_i\widetilde\omega_{i'}(t'_{ii'})^m .
$$

For each ordered pair of latitudes, each longitude difference occurs exactly $P$ times. Thus the binomial expansion gives

$$
A_m=P\sum_{k=0}^m\binom{m}{k}
\left(\sum_a\widetilde\omega_{Pa}\widetilde z_a^{m-k}\widetilde r_a^k\right)^2
\sum_{j=0}^{P-1} c_j^k.
$$

Let $\widetilde k(t)=\sum_j b_j t^j$ and $T_0=2^{80}$. Before flooring the entries, the all-positive signing has score $T_0\sum_j b_j A_j$ and the score using the tabulated dot products is $T_0\sum_j b_j A_{j+1}$. Replacing the dot products in the score by their exact values costs at most

$$
T_0 A_0 (5/S_0)\sum_j 2^j |b_j| < 1.
$$

This uses $|t'|\le 2$ in the coefficient polynomial and the exact directions only in the score. Now charge one unit per entry for the floor, which can only decrease the sum for positive signs. The resulting scaled vector score lies between $0.999998570172$ and $0.999998570203$. This confirms the lower bound of Theorem 1.1. The all-positive signs attain a ratio to the vector score between $0.691988222606$ and $0.691988222641$. That ratio bounds $C/Q$ from below for this matrix and strategy. It gives no lower bound on the critical visibility for all menus.

## Verify the kernel in both radial bases

Run `python3 -ESB harmonics.py`. This uses the two sets of matrices from [the proof code](../violation/README.md) and compares them with a separate polynomial expansion. For angular order $m$ the two bases differ by a triangular matrix $T$. Its rows are the odd coefficients of $P_l$ if $m$ is even, or the even coefficients of $-P_l'/l$ if $m$ is odd. In the latter case both bases carry the same extra factor $r=\sqrt{1-z^2}$. The check constructs the polynomials by expanding

$$
P_l(x)=\sum_{b=0}^l\binom lb\binom{l+b}b\left(\frac{x-1}{2}\right)^b.
$$

For each of the twelve orders it verifies the identity $A_m=T^{\mathsf T} B_m T$ between the monomial matrix and the associated Legendre matrix. It checks the three copies of $B_m$ in the block form for the latitude variation and compares the two polynomial fields at a hemisphere.

For two heights $z,w$ write $r=\sqrt{1-z^2}$, $s=\sqrt{1-w^2}$ and let $h$ be the cosine of the longitude difference. Sum the twelve forms with multipliers $1,2T_1(h),\ldots,2T_{11}(h)$, where $T_j$ now denotes a Chebyshev polynomial. The script compares this sum and its derivatives under $r\partial_z$ and $s\partial_w$ with

$$
k(a),\qquad (rw-zsh)k'(a),\qquad (sz-wrh)k'(a),\qquad a=zw+rsh .
$$

The derivative $r\partial_z$ sends $(z,r)$ to $(r,-z)$, so it preserves the degree bound, and likewise for the other height. Substitute $(z,r)=(2t,1-t^2)/(1+t^2)$ and $(w,s)=(2u,1-u^2)/(1+u^2)$. After multiplying by $(1+t^2)^{11}(1+u^2)^{11}$ each difference is a polynomial of degrees at most $22,22,11$ in $t,u,h$. Exact agreement at all $23\times23\times12$ points of a product grid proves equality everywhere by univariate interpolation in turn.

The slower command `python3 -ESBu harmonics.py --grams` also recomputes all 64 upper Gram matrices in each basis. It checks the exact endpoint vectors and transforms each monomial Gram matrix using $\operatorname{diag}(I_{10},T,T)$. Corresponding entries differ by less than $10^{-21}$ after this change of basis. The separate rounding allowances need not coincide. This last comparison is a consistency check. The two proofs of the upper bounds are in Appendix B.

## Independent comparison of the Prospe Labs estimate

For this optional comparison, supply the root of the [Prospe Labs repository at e8a2253](https://github.com/Prospe-Labs/kg-window-bounds/tree/e8a22531146017c4fb24fffcdfc763ef281f414b).

```sh
python3 -ESBu prospe.py /path/to/kg-window-bounds
```

The script pins the seven upstream data files by SHA-256, reads them as data and runs only the local `first.cpp` program. It checks the 601 intersections of the published coefficient intervals, then computes the four upper estimates from the published multiplier intervals. The first rounds upward to $1.4451348697207545$. The conversion of the first CSV follows its binary64 specification and the resulting values enter all subsequent arithmetic as exact rationals.

The direct check of the first coefficient starts with the 31 pairs in `model/J8b.json`. For the boundary-angle polynomial $q$ use the expansion of $\exp(2\mathrm i q)$ through degree 24. The [derivation and error bounds](../PRIOR.md) give $0.69198302540806860<c_1<0.69198302540806913$ before smoothing or corrections. With $T=2^{60}$, the absolute sum for the input $2q$ is below $2T$ in scaled units and the components of each term are checked against $4T$. The absolute integer convolution sums are below $8T^2$, so signed 128-bit accumulators suffice. For the final dot products, if the error in each scaled-back moment coordinate is at most $\epsilon$ and the computed coordinates have modulus at most one, $9(2\epsilon+\epsilon^2)$ covers the mixture error. This comparison uses the published enclosures above degree one and makes no assertion of optimality for other mixtures.
