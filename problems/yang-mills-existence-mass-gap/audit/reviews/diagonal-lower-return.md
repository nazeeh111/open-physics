# The crossing term and the shorter-square hypotheses

I verified Stack+ packet 56a4ae4c4076c2365619b78d6f165f69dc208a592ae8409c4078201039681db9 at the workspace root. Sections 4 and 5 of work/diagonal14/diagonal-density.tex, SHA-256 559581a391800c93c0ee02b019399d41841374eed88d53f8452643ad66277ef5, require a sign correction. The geometry and wall estimates already present prove a stronger conclusion with that correction.

## Relative entropy identity

With $Y_j=(H_j,V_j')$, the correct identity is
\[
  \operatorname{TC}((Y_j)_j)=
  \operatorname{TC}((H_j)_j)+\operatorname{TC}((V_j')_j)
  -\sum_j I(H_j;V_j')+I(H;V').
\]
Expand the log ratio of the full joint density to its product of band marginals. The density relative to the product of the two full list laws enters with positive sign, and the individual band ratios are divided out. If every variable is the same fair bit, then the left side is $(k-1)\log 2$. The signs in the original packet would give $3(k-1)\log 2$. Repeating the formula on independent shared pairs happens to miss the error.

For each horizontal entry $H_{ji}$ the preceding horizontal entries of its band and *all* vertical entries of its band have their full dependence regions in the exterior of the protecting spatial interval. The extra randomizations are independent. Thus, at fixed $r,k,n$, the sum
\[
   \sum_i I(H_{ji};H_{j,<i},V_j')
      =\operatorname{TC}(H_j)+I(H_j;V_j')
\]
is $o(V)$ by the wall estimate. The analogous bound without the second argument after the comma in the other orientation controls $\operatorname{TC}(V_j')$. This suffices for the negative terms. Discarding the positive full-list information in the corrected identity gives the cost $2cB/k$ in place of $3cB/k$. Alternatively the independent interlacing lemma gives $I(H;V')/V\le cB+o(1)$, although this upper bound is unnecessary with the corrected signs.

## Geometric and limiting checks

For $n=32k$ a band half-width equals $8\Delta$. Each ideal record projects to a half-width at most $\Delta/2$ around its center in $q$, with $O_r(1)$ extra width for rounding and local dependence. The separation is strict at large $P$ with fixed $k,r$. The horizontal omission test at $2\Delta$ drops four ideal half-integer centers. The vertical test drops five integral centers, including the two exact contacts. Even the six-entry allowance is harmless. On each retained record, the distance to its corresponding reference axis remains at least $\Delta$ after the stated bounded changes.

The horizontal slots occupy the central part of the intervals cut at $i\Delta$ with a $4d_P$ margin at both ends. The vertical slots have transverse $x$ projection of width $O_r(1)$ about $i\Delta$. Hence the horizontal protecting interval with $2d_P$ margins separates each horizontal entry from all vertical entries and its same-band neighbors. In the other orientation the vertical centers differ by $\Delta$, and the $t$ margins protect them from each other. This reasoning uses the full projected intervals, so it permits crossings in the unrestricted coordinate and on the cut of the periodic coordinate. The protected intervals are shorter than $s/2$. After the angular omissions the union of horizontal records is contained in a single $t$ slab separated on both sides from the complete reference slice, and the corresponding $x$ statement holds for the vertical list. The chain rules therefore involve only disjoint collections with finite information at fixed regulators.

The slab comparison follows from the two-slice affinity bound and the product upper bound at the positive intervening gaps. Every fixed sublist satisfies the same assumptions. In particular subtraction of the two sublist total correlations in the interlacing lemma leaves one copy of $cB$ in the $V=P^3$ normalization. This comparison is valid independently of the preceding sign correction. The decomposition against one remote representative has the signs as printed. Its two uses, first solving for the information of a whole band list and then estimating the total correlation of all such lists, each drop a nonnegative conditional total correlation.

I matched the hypotheses against the completed crossing-pressure.tex, SHA-256 f64165b2f06b53bb0ba906cb90d35a1f055350580e3a3f0687b80ff4cc310e09, and repeated-bridges.tex, SHA-256 d35b99544378d1d2725ba71cdf5ad339be141516090252c9c1f49e1d625572a3. In Theorem 8.2 of the former the interval lengths are allowed an $o(P)$ change at fixed $n>16$, the loss $\eta_r$ is independent of $n$, and the auxiliary integer time lag can be $\lfloor\sqrt P\rfloor$. This keeps all the circular gaps divergent. Rounding the center to the retained grid is bounded, and the lag preserves that grid. Both axes require the local assumptions. For Theorem 1.2 of the latter, $S=T=s=P/j_0$ gives the required strict time ratio below one and $S/h$ divisible by four. Each observation, including its fixed dependence neighborhood, is in a temporal arc of bounded width, and the spatial margin tends to infinity. The global coarse law on the smaller torus need only be used via its local observation kernels. Common bare parameters, order of regulator limits, fixed $k,r$ first, then increasing $k$ and finally $r$, are essential.

Run python3 -IB work/trace-resume/diagonal_lower_check.py, SHA-256 64bbaa22df658d1dfe4d0e89f25eb66e6219926b8adfe72d965147a1d377703e. All 100 discrete tests satisfy the corrected formula and 96 reject the reversed signs. The geometric checks cover 300 bands, 287,860 rounded regions, 600 exact threshold contacts, 272 wrapped intervals and 300 circular cuts.

## Rechecked corrected source

The revised packet cc73da83240205a31415d0eb2fc6b5a2725f7f643cf1147caaab185825145e4f at workspace root verifies. I compared the new manuscript at SHA-256 20ad30447b5db160d9deccc19cbe892ef6cdc3c9d68d3afd35173675a527a0d9 against the exact original in diagonal-density.v1. The revised lower bound and use of the hypotheses pass. Revealing the vertical records first and all horizontal records second bounds the unconditioned total correlation in each band, including the crossing term. Each chain-rule summand is the information of one record against the list of all previous ones, so data processing through the exterior applies directly. The two signs are now correct, and the remaining two reference costs give the stated $2cB/k$. Enlarging the slabs to have even gap lengths is valid by data processing and the divergent gaps. These changes resolve the defect identified in the initial packet.
