# Uniform horizon and complementary arcs in the translated-strip argument

I verified Stack+ packet 915b6f6c35b021a1f1ffb611aed234f8db2ab674bf3e6e6dbeffb1adb38f4be5 in work/dynamics-resume for translated-strip.md SHA-256 a9400ccb5000e27305ebecd9c71e66fb9bc0a729f0f25e616cb9e822318ef4fd. The reduction passes under the assumed uniform comparison of the translated endpoint kernel. It does not require a comparison across different gauge orbits unrelated by the specified translation.

## Projecting the strip

Given the complete set of spatial configurations in the two strips, the temporal link arrays across their individual steps are conditionally independent after integrating the two complementary arcs. In common frames this is the same conditional product of relative rotations as in the projected formula of compressed-path.tex. The strictly positive complementary lengths ensure each complementary factor is invariant under separate endpoint gauges. The additive projected function uses only adjacent spatial pairs, with independent rotations averaged on each pair. Its variance loss is controlled by a three-dimensional spatial comparison with constants independent of the number of pairs. For a derivative at one node, the conditional score is local to at most two incident rotation arrays, so it only sees their contributions to the sum. The projected function is independent of all advancing links in original coordinates. This validates the use of local full-gradient comparisons at spatial cost alone.

## Skeleton and collars

On each skeleton interval the normalized conditional integral of its additive terms is a function of the two bounding pairs alone. The positive endpoint weights may be coupled across the two members of a pair. They are invariant under translating both simultaneously. The backward message obtained by integrating the remaining skeleton shares that invariance by common translation of all its variables. Thus changing the arriving paired node by a spatial generator changes the row density by a factor at most \(e^{2B}\), with the reverse bound for the inverse translation and with no normalization loss. Changing one interior node in the joint law costs at most \(e^{4B}\).

At an end with a long complementary arc, the additional collar endpoints separate its middle from the active star. Given the skeleton, revealing those extra endpoints has no effect on the means of any strip contributions, since they are conditionally independent of the complementary arcs. Given the other skeleton values and these revealed endpoints, the active node therefore has its two strip kernels and two collar kernels in its conditional density, each within the single-shift factor. At a short complement the factor from that arc is exactly invariant under the simultaneous translation of the pair, regardless of its length. This includes a complement of one step. The argument works also if two length-L collars end just one step apart.

For clarity write \(A\) for the stipulated fixed skeleton and collar endpoints, \(X_i\) for the active node and \(E\) for the remaining exterior data. Given \(A\), the active region is independent of \(E\). The identity
\[
 W=\E[\bar F\mid A,X_i]
\]
uses the preceding collar observation. First averaging exterior data and then projecting the interior onto \(X_i\) yields
\[
 \E\operatorname{Var}(W\mid A)
      \le \E\operatorname{Var}(\bar F\mid A,E).
\]
For example subtract \(\E[\bar F\mid A,E]\) before the projection and use conditional independence for its projected value. This step would not follow from monotonicity of conditional variances alone. The active regions have bounded overlap and total temporal length \(O(L)\) per region, so the two-copy spatial cut pays an area factor times L and no factor in the number of skeleton nodes. The same reasoning covers \(K<L\) by conditioning only on long complementary collar endpoints, translating all active strip arrays together and using a single local variance comparison. When both complements are short the entire system has length \(O(L)\).

## Character argument

The conditional row variance controls the squared norm of the shift difference by subtracting the same row mean from both evaluations. On a nontrivial character for at least one generator with \(u\gtrsim H^{-1}\), the conditional transition norm is at most \(\sqrt{1-u^2/(2(1+e^{2B}))}\). Restricting to that character commutes with the node projections by common translation. Iterating between the ends of separated triples gives the geometric covariance bound. Adjacent or overlapping triples cost only a bounded multiple of the sum of their squared norms.

The expansion of the product of all one-node shifts, minus the identity, truncates at neighboring pairs when applied to an additive function. Every mixed increment is bounded by \((1+e^{2B})\|D_iW\|_2\) via the change of measure at node \(i+1\). These increments are again functions in the same simultaneous character because the shifts commute. Summation of the geometric covariance bound and division by \(u^2\) therefore cost at most a constant times \(H^4 e^{CB}\). This proves the claimed independence of the time horizon. The cyclic counterexample is consistent with this restriction. An initial wrap shifts every lifted position by the same multiple of H, which leaves the phase unchanged. Other wraps of individual increments account for the exceptional probability. The counterexample concerns nonadditive path functions in a shift-only criterion.

Run python3 -IB work/wilson-resume/translated_frames_check.py, SHA-256 11b629707404c784a87523a9bb8d945d5659bc531f28601aa557c086ae59cade. The exact finite tests cover 162 paired complementary-arc comparisons with short and long collars. In the long case the four-factor conditional bound is attained, and the two-factor bound fails 360 assignments. The shift expansion is verified on 124 binary paths, with 108 failures of the formula omitting mixed increments. These tests are on scalar path models, not a proof of the Wilson comparison input.
