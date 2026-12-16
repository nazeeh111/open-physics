# Adaptive signs at both endpoints of the paired skeleton

Stack+ verified packet 72d62c783654907136d137036cc04c980ea637fdbd423d9995116604f4c58696 and its ancestor in work/dynamics-resume. I read translated-symmetric.md SHA-256 4cb5bc64dbc209fa526c92f3515a04026baa12c0167a63c526ab4cc11acdbdfb. The endpoint identities and row estimate pass, assuming the stipulated simultaneous paired sum comparison and the positive complementary lengths of the earlier plan. I use the original Wilson skeleton split as checked in translated-local-return.md.

## Rowwise contraction

Writing \(q_x(y)\) for the conditional row density, the suffix factor is invariant under simultaneous translation of both output arrays. Thus at \(s=s(x,y)\) selected by the comparison, \(q_x(\tau^s y)\ge(\delta/2)q_x(y)\). Each point has at most two preimages, so the image law is bounded by \(4/\delta\) times the conditional law. On a \(\chi\) function \(g\), even for varying sign,
\[
 |g(\tau^s y)-g(y)|=|\chi-1||g(y)|.
\]
Subtract the true row mean in the two terms. The triangle inequality gives the factor \(1+2/\sqrt\delta\le3/\sqrt\delta\) multiplying the centered norm. Squaring and integrating \(x\) establishes the stated contraction with loss \(u^2\delta/9\) in squared norm. The ordinary transition intertwines the common translation, so all powers between disjoint supports retain this sector bound. A pointwise comparison of a sum on each separate unpaired row would be insufficient by the indicated row counterexample.

## The sign identities

Let \(f_\ell^+\), \(f_\ell^-\) denote translating only the second argument. Translating only the first by \(a=\pm1\) gives \(\chi^a f_\ell^{-a}\). Consequently the left increment \(H_{i-1}-f_{i-1}\) is \(f_{i-1}^+-f_{i-1}\) at plus and \(-\chi(f_{i-1}^--f_{i-1})\) at minus. The right increment \(\chi f_i-H_i\) is \(\chi f_i-f_i^+\) at plus and \(\chi f_i^--f_i\) at minus. For equal signs these are the two terms in a suffix difference, with overall factor \(-\chi\) for minus. For opposite signs one translates just the shared node in the direction chosen at the left edge, with the same overall factors. Thus all four formulas hold, and the character property of the signs follows from simultaneous invariance of the two competing kernels.

One may set \(f_\ell=0\) identically on every added collar edge. This gives exactly the same algebra at either endpoint and includes the case of a single skeleton interval. At a right collar one must translate the collar node in **both** suffixes when signs agree, leaving only the endpoint node different. At a left collar both shifts of a suffix keep the earlier node fixed. A short exterior integrated message is invariant even under translation of just the exposed endpoint, as that node contains both slice endpoints of that complementary arc. For opposite signs the new right edge has its first argument translated, and simultaneous invariance equates this to the inverse direction on the second argument, precisely the selected sign there.

On a fixed sign pattern each image is a Haar permutation with density ratio at most \(4/\delta^2\), since at most two selected edges change. The conditional mean given the remaining nodes is the same at both image exteriors. Applying the squared triangle bound, two density costs, and summing the four disjoint source patterns yields \(64\delta^{-2}\mathbb E\operatorname{Var}(W\mid A)\). All comparisons precede any integration over the extra collar node. The remaining conditional Jensen comparison and bounded overlap proceed as before, this time applied directly to the original strip test. For fixed one-sided comparisons the same sign is available at all edges, so at most one edge changes in each suffix and one factor of \(\delta^{-1}\) disappears. The final powers of \(u\) and \(\delta\) agree with the plan after summing triple covariances.

## Finite sign check

The independent control work/trace-resume/symmetric_ends_check.py SHA-256 ed09a6761dac9e7b9b3b839ba68243b2bdb6d320661790f82ba7eb90c67c754e exercises endpoint and interior shifts on a four-point cyclic group using character \(i\) and both outer collar states. All 3,584 sign-pattern identities and density inequalities passed. Omitting the factor \(-\chi\) failed in 1,792 cases. These tests use single-coordinate representative kernels for the abstract paired comparison and do not check the Wilson input.
