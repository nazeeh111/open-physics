# Momentum summation along the paired path

I verified the Stack+ packet 915b6f6c35b021a1f1ffb611aed234f8db2ab674bf3e6e6dbeffb1adb38f4be5 under work/dynamics-resume for translated-strip.md, SHA-256 a9400ccb5000e27305ebecd9c71e66fb9bc0a729f0f25e616cb9e822318ef4fd. The temporal summation and the wrapped-phase obstruction pass. I used the proposed pointwise projected transfer comparisons at the specified lengths as hypotheses.

Fix a nontrivial spatial character $\chi$ and a coordinate translation $\tau$ with $u=|\chi(\tau)-1|\ge c/H$. The kernel from one skeleton node to the next is formed by multiplying the two projected transfer entries by the remaining backward message and normalizing in the second argument. This message is invariant under simultaneous spatial translation of both paired arrays. Hence the forward transition densities at $y$ and $\tau y$ are within $e^{2B}$, and the same holds backward. A shift at a single skeleton node changes its full density by at most $e^{4B}$. A complement joining its two endpoint arrays is unchanged by their common translation.

For $g$ in that character on node $i+1$, subtract its conditional mean under the row from $x$. The triangle inequality in row $L^2$ gives
\[
 u\|g\|_{\rm row}\le (1+e^B)\|g-P_i g(x)\|_{\rm row}.
\]
Averaging over $x$ after squaring gives the contraction of $P_i$ with $r^2=1-u^2/(1+e^B)^2$, also proving the slightly weaker value in the plan. The projections commute with the simultaneous action in the sense of intertwiners since the marginal edge laws are invariant. By conditioning on the two bounding nodes, the inner product of character functions supported through $i$ and from $j$ onwards is bounded by $r^{j-i}$ times their norms when $i\le j$. For three-node functions centered at $i$ and $j$ use $r^{\max(|j-i|-2,0)}$. Summing the lag bound by Cauchy gives the factor $5+2r/(1-r)$ for the squared norm of the sum.

Let $T_i$ shift just node $i$, $D_i=T_i-I$. Expanding $\prod_i(I+D_i)$ on the additive skeleton function $W$ leaves only single shifts and adjacent pairs. This can be grouped as
\[
      (\chi(\tau)-1)W=\sum_{i=0}^{N-1}T_{i+1}D_i W +D_N W .
\]
Each term belongs to the same character since the individual shifts commute with the common spatial translation. The term at $i$ uses at most nodes $i-1,i,i+1$. Its norm squared is at most $e^{4B}\|D_iW\|^2$ by the one-node change of density, including the last term with the weaker constant. Thus
\[
      \|W\|^2\le e^{4B}u^{-2}
               (5+2r/(1-r))\sum_i\|D_iW\|^2 .
\]
Using $1-r\ge (1-r^2)/2$ gives a bound of order $H^4 e^{6B}$ with no dependence on $N$. For a band one may decompose first, since the Gibbs form is invariant, and all conditional expectations used in the shift comparison preserve each global character.

The local replacement bound for the conditional means follows by applying the row inequality without the character on the locally augmented conditioning sigma field. Given the other skeleton arrays and the auxiliary collar endpoints when used, all still-averaged exterior variables are independent of the local region, and the statistic ignores the complement. Thus the conditional variance of the statistic after averaging is at most its mean variance when exterior variables are fixed. The short complementary arcs are handled by their exact simultaneous invariance. The same comparisons work before averaging out the relative gauges if using the full-gradient form on each local region. The temporal derivative can then be compared to the spatial form by conditioning on one advancing link at a time, as recorded in the separate bridge-block review.

For the wrapped counterexample take the initial residue as an arbitrary integer representative. Changing representatives adds a common multiple of $H$ to every lift, so does not affect the exponential. A common translation increases the lift sum by $K+1$ modulo $H(K+1)$, giving the required character. A shift at one node alone increases that sum by one modulo $H(K+1)$ unless one of its at most two incident increments crosses the end of the centered interval. With $H=2m+1$ the exceptional increments are $m$ on the incoming edge and $-m$ on the outgoing one. Each has probability at most $e^{-bm}$. At the two endpoints only one is possible. Each longer row law is convolution of the single-step probability with another probability, which preserves the same pointwise shift comparison. The squared difference is at most $4$ on any exceptional event and at most $4\pi^2/(H(K+1))^2$ otherwise. Taking $K$ of order $e^{bm/2}$ with $b>0$ fixed gives exponential smallness in $H$, incompatible with any $e^{Cb}$ times a polynomial in $H$. This does not rule out an estimate using more than the stated shift comparison or using bond additivity.

The exact script work/infrared-resume/translated_sum_check.py, SHA-256 5f773907913e7ca337280dc1ad660da44c94564e992ae5f5b849b1f7a91146f7, checked 3,998 residue paths. All obey the grouped character identity and the modulo phase formulas. Dropping the mixed terms gives 3,186 failures of the formal character-coefficient identity, and 3,542 exceptional single-site shifts changed the phase beyond the nonwrapping amount.
