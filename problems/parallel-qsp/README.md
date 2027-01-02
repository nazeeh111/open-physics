# Direct factorization costs in parallel quantum signal processing

**For two threads, the worst optimal cost is $D^{1/2+o(1)}$ for arbitrary roots.** Here $2D$ is the degree of the nonnegative response. The [proof](paper/circles.pdf) gives a bound of $C_\varepsilon D^{1/2+\varepsilon}$ for every fixed $\varepsilon>0$. It applies to a single exact product. No separation, reality or height assumption is needed.

**Can the extra factor be bounded by a constant?** This remains open. The [lower examples](paper/endpoints.pdf) reach $(3.68343057\ldots+o(1))\sqrt D$. That coefficient is [sharp](paper/packets.pdf) when at most five amplitude roots lie outside $|\Re z|\le 1/\sqrt2$. A factor such as $\log D$ over the square root is still compatible with the unrestricted theorem.

**A sharp limit for a large class.** Write $\mathcal L$ for the natural log of the product of all linear-factor norms divided by the full norm, after making the amplitude monic. For $\mathcal L\le D^\delta$ with any fixed $0<\delta<2/3$, the [worst minimum divided by $\sqrt D$](paper/loss.pdf) tends to the same finite constant through even and odd degrees. It is an attained maximum over two finite lists of roots. The proof allows every root to be distinct. It gives neither an effective cutoff nor the numerical value of this maximum.

The [angular proof](paper/angles.pdf) and [varying-height proof](paper/lift.pdf) are earlier steps. The new proof detects where a split must choose a whole number of roots before rounding. It uses circles around isolated maxima. See [the proof guide](paper/circles.pdf#page=3) for how the pieces fit together.

## Where to start

- **Move a cluster of roots.** [Thirty examples](limits/) have exact optimal splits through amplitude degree 65,537. [Figure 8](paper/loss.pdf#page=28) shows how a shift of order $1/D$ can change the leading coefficient even when the loss curves look the same.

- **Prove a split at two interior peaks.** The [five-remainder test](probes/) certifies 14 exact minima through response degree 10,220. [Figure 1](paper/probes.pdf#page=1) shows why the peaks separate. Even with the best probes, a single count question cannot prove any loss on these inputs.

- **Optimize at two endpoints.** There are more than $10^{36}$ possible splits in a [degree-252 heat filter](ratios/). A 736-byte certificate plus the root list proves the optimum. The sufficient ideal trial rule falls from 226,262 for alternating assignment to 86,577. A positive mixture needs 73,780. [Lean](lean/PQSP/Ratio.lean) verifies the mathematics of the test.

- **See the problem in one graph.** On [page 2 of the Chebyshev paper](paper/powers.pdf#page=2), five samples suggest a cost near 5.04. The actual peak between them is 16.26. The [four-root example](powers/) shows how the optimum switches at power 17.
- **Check the choice of roots.** In the [eight-root example](edges/) a unique minimum slope gives the wrong split. The checker uses the whole interval. Two answers can have different costs and still give the same rounded trial count.
- **Try the heat filters.** For [2,046 distinct roots](lift/) two sorts certify the best direct split. The sufficient ideal trial rule drops from 204,945 to 80,593. A positive mixture uses 73,780. The [Lean theorem](lean/PQSP/Heat.lean) proves the continuous minimum formula for this paired family.
- **Check the general result.** The [first paper](paper/direct.pdf) proves a constructive polynomial bound. The [unrestricted power saving](tradeoffs/saving/saving.pdf) improves the [earlier near-linear estimate](paper/quantitative.pdf). The [interval count paper](paper/spread.pdf) gives an explicit power under its marker hypothesis.

- **See where the powers meet.** Beyond the [interval theorem](paper/angles.pdf), [all real roots](tradeoffs/realroots/realroots.pdf) give the sharp exponent $1/2$. This also holds for [nonreal clusters under a separation condition](tradeoffs/cones/cones.pdf). For at most [four distinct locations](tradeoffs/leading/leading.pdf), the larger limiting constant $3.68343057\ldots$ is sharp. At arbitrary width, [nearby roots in exterior sectors](tradeoffs/exterior/exterior.pdf) give the same power $\lfloor k^2/4\rfloor/k$ as the two-root lower bound.

- **Try a larger example.** [Improve a cyclic sweep](tradeoffs/factor/POLISH.md) with a separate check on the continuous interval. The [purity example](tradeoffs/factor/purity/README.md) compares assignments, approximation errors and a fixed correction to the measurement average. For sharp asymptotics see the [many-factor result](tradeoffs/manyreal/README.md) and the [improved lower construction](tradeoffs/game/README.md).
- **Check a proposed optimum.** The [comparison on 34 inputs](tradeoffs/factor/compare/README.md) verifies when changing a single group can finish a proof. The [root geometry guide](tradeoffs/START.md#which-roots-matter) explains the new estimates and examples.
- **Find the best one-question proof.** The [two continuous methods](tradeoffs/quota/README.md) agree on eleven examples. For five particular roots the best such lower bound is about 1.058 and the actual optimum is about 1.312.
- **Estimate a wide split.** The [complex-root bound](tradeoffs/frontier/README.md) takes the coefficient down to $1/3$. [Roots on the real line](tradeoffs/radial/README.md) admit a strict improvement of unknown size.
- **Use the initial loss.** [An exact formula and its first boundary](tradeoffs/alignment/alignment.pdf) apply to a limited cost of separating all the linear factors. [Try a certified split](tradeoffs/alignment/algorithm/README.md) or [compare the results for different models](tradeoffs/RESULTS.md).
- **Use distant roots.** The [small-budget algorithm](tradeoffs/compression/README.md) sorts roots by a scalar slope. A separate option allows slack in a two-factor degree cap and certifies its chosen sublist.
- **Check a split with many locations.** The [endpoint paper](paper/packets.pdf) gives the sharp constant with up to five exceptions, an asymptotic formula for three growing populations and a four-pair test for optimality. The [worked example](packets/) checks 42 locations with three pairs of evaluation points.
- **Compare measurement budgets.** The [Gaussian filter](reflection/) favors a direct product over signed Chebyshev products. At the original two-thread cap the [Chebyshev comparison](mismatch/) favors the direct product at order three and power one. Even powers and order one tie. The signed product dictionary wins on the remaining Chebyshev powers. Both comparisons use sufficient ideal trial bounds. A broader measurement model can change the winner.
- **Compare the same two strategies on different targets.** The [Gaussian filter](combs/) is cheap as a single product. A mixture using a serial term is cheaper still. For the [cosine filter](tones/), two identical factors beat every such mixture at a specified trace tolerance. The comparison includes products of arbitrary degree, cancellation and both serial parities.

## Papers and source packages

[When balanced polynomial factors cost a square root](paper/loss.pdf) · [LaTeX](paper/loss.tex) · [arXiv package](paper/arxiv/loss.tar.gz) · [Data](limits/limits.csv) · [Lean](lean/PQSP/Cluster.lean)

[Certifying optimal polynomial factors with two interior probes](paper/probes.pdf) · [LaTeX](paper/probes.tex) · [arXiv package](paper/arxiv/probes.tar.gz) · [Benchmarks](probes/windows.csv) · [Lean](lean/PQSP/Probes.lean)

[The sharp degree exponent for balanced polynomial factors on an interval](paper/circles.pdf) · [LaTeX](paper/circles.tex) · [arXiv package](paper/arxiv/circles.tar.gz) · [Run the examples](ratios/) · [Proof and software checks](AUDIT.md)

[How root heights affect balanced polynomial factors on an interval](paper/lift.pdf) · [LaTeX](paper/lift.tex) · [arXiv package](paper/arxiv/lift.tar.gz) · [Heat filters and exact checks](lift/)

[The one-half exponent for splitting a polynomial with roots on an interval](paper/angles.pdf) · [LaTeX](paper/angles.tex) · [arXiv package](paper/arxiv/angles.tar.gz) · [35 verified comparisons](edges/bounds.csv) · [Reproduce](edges/)

[Sharp costs and short optimality certificates](paper/packets.pdf) · [LaTeX](paper/packets.tex) · [arXiv package](paper/arxiv/packets.tar.gz) · [61 certified optima](packets/lines/certified.csv) · [Reproduce](packets/)

[First paper](paper/direct.pdf) · [Source](paper/arxiv/direct.tar.gz) · [LaTeX](paper/direct.tex) · [Optimizer](software/README.md) · [Lean 4](lean/README.md) · [Prior work](PRIOR.md) · [Verification record](AUDIT.md)

[Near-linear bound](paper/endpoints.pdf) · [LaTeX](paper/endpoints.tex) · [arXiv package](paper/arxiv/endpoints.tar.gz) · [Endpoint examples and search controls](reserves/) · [Half-product optimizer](joins/)

[Quantitative bounds](paper/quantitative.pdf) · [LaTeX](paper/quantitative.tex) · [arXiv package](paper/arxiv/quantitative.tar.gz) · [Binary multiplicities](countcuts/)

[Balancing roots](paper/energy.pdf) · [LaTeX](paper/energy.tex) · [arXiv package](paper/arxiv/energy.tar.gz) · [Exact quartic filters](quartic/)

[Stability and concentration](paper/stability.pdf) · [LaTeX](paper/stability.tex) · [arXiv package](paper/arxiv/stability.tar.gz) · [60 filters and worked example](rings/)

[Root allocation and exact optimization](paper/windows.pdf) · [LaTeX](paper/windows.tex) · [arXiv package](paper/arxiv/windows.tar.gz) · [Exact Gaussian splits](reflection/) · [Marker counts](markers/)

[Optimal Chebyshev powers](paper/powers.pdf) · [LaTeX](paper/powers.tex) · [arXiv package](paper/arxiv/powers.tar.gz) · [53 optimal splits](powers/certified.csv) · [27 signed comparisons](powers/pricing/certified.csv)

[Unequal degrees](paper/mismatch.pdf) · [LaTeX](paper/mismatch.tex) · [arXiv package](paper/arxiv/mismatch.tar.gz) · [Prescribed degrees](mismatch/) · [Nine-root proof](checks/nine/)

[Sparse angular meshes](paper/mesh.pdf) · [LaTeX](paper/mesh.tex) · [arXiv package](paper/arxiv/mesh.tar.gz) · [Choose a sublist](meshes/) · [Gaussian comparisons](combs/)

[When one product beats a mixture](paper/waves.pdf) · [LaTeX](paper/waves.tex) · [arXiv package](paper/arxiv/waves.tar.gz) · [Cosine comparisons](tones/)

[Interval count bound](paper/spread.pdf) · [LaTeX](paper/spread.tex) · [arXiv package](paper/arxiv/spread.tar.gz) · [Finite marker counts](markers/) · [Limiting fractions](orbits/)

**If you can choose the approximation, the cost can be bounded independently of degree.** The [fifth paper](paper/stability.pdf) keeps the degree fixed and the polynomial nonnegative on the whole real line. For an allowed uniform change $\delta$, write $L=1+\log(1/\delta)$. Some inputs force at least $c\sqrt L$ even after this change. The [mesh theorem](paper/mesh.pdf) and the perturbation in the fifth paper give $CL\log^C(10L)$ for two threads, and $C_k L^{k-1}\log^{C_k}(10L)$ for every fixed $k$. The [angular count theorem](tradeoffs/scales/scales.pdf) improves this to $[C(1+L/k)^{1-a}]^{k-1}$ with absolute constants $a>0$ and $C$. These are worst-case bounds over all degrees.

**Why it matters.** The [worked example](rings/) compares two degree-16,386 filters. Their values differ by at most $2^{-83\,609}$ on the entire interval. Both estimate the same high power of a density matrix with bias below 0.000567. Their best direct splits give 75,549,672 and 73,780 trials under the same ideal confidence rule. That is a change of about a thousandfold in the guarantee. No hardware performance is inferred.

Let $R$ be real of degree $2D$, nonnegative on the whole real line and of norm one on $[-1,1]$. Let $M=\lceil D/k\rceil$. We minimize the product of $k$ uniform norms subject to

$$
R(x)=\prod_{j=1}^k |F_j(x)|^2\quad (x\in\mathbb R),\qquad F_j\in\mathbb C[x],\quad \deg F_j\le M.
$$

Write $K_k(R)$ for this minimum and $\mathcal K_{D,k}$ for its supremum over inputs. The identity is global. All norms are on $[-1,1]$.

[Martyn, Rossi, Cheng, Liu and Chuang](https://doi.org/10.22331/q-2025-08-27-1834) already obtained polynomial measurement guarantees at fixed width by decomposing targets into sums. The question here concerns **one exact product**. All threads use the same scalar signal. [Multivariable QSP synthesis](../multivariable-qsp/README.md) is a separate problem.

Start with [a worked example](tradeoffs/START.md) or the [short paper on two quadratic slots](tradeoffs/quadratic/two.pdf). The latter proves $W(2,2)=6.639239662064\ldots$ over all complex root lists and gives the corresponding sharp law for small uniform errors. Its [code and certificates](tradeoffs/quadratic/README.md) compare every pairing at each proposed response.

The [illustrated guide](tradeoffs/guide/guide.pdf) shows how the signals change with the split. For [three locations](tradeoffs/rates/README.md) the sharp power is $\lfloor k^2/4\rfloor/k$. For [roots in a vertical strip](tradeoffs/strip/README.md) of half-width $1/\sqrt2$ the exact worst case reduces to a real partition inequality. The [divisor study](tradeoffs/shifts/README.md) asks how much the shape must change if one alters the degree using a limited number of roots.

For [up to four distinct complex roots](tradeoffs/clusters/clusters.pdf) the upper and lower powers match at exact balance, with a constant to the power $k$ allowed. The [optimizer](tradeoffs/clusters/README.md) works directly with large real-root multiplicities. Two further results concern [the number of logarithmic moments needed for polynomial control](tradeoffs/moments/moments.pdf) and [exponential control at four complex sites](tradeoffs/pressure/pressure.pdf).

For up to three locations at full capacity the [triangle algorithm](tradeoffs/triangles/README.md) gives an assignment and a small certificate. The [comparison model](tradeoffs/hidden/hidden.pdf) asks what is possible with only signs of exchanges. These comparisons are classical. For other geometries see the results on [unequal slot loads](tradeoffs/caps/caps.pdf), [more than four moving sites](tradeoffs/sites/sites.pdf) and [small sets meeting the root intervals](tradeoffs/markers/markers.pdf).

[Choose and check a factorization](tradeoffs/factor/README.md) from a coefficient list, locations or repeated roots. See the [comparison on 19 cases](tradeoffs/factor/cases/comparison.csv), [universal two-site rule](tradeoffs/near/near.pdf), [price of balancing counts](tradeoffs/radius/radius.pdf) and [certificates using lattice reduction](tradeoffs/prices/prices.pdf). For a fixed four-slot filter, [changing what is recorded](tradeoffs/readout/readout.pdf) can save millions of trials for each one still needed. Compare the [best unbiased payoff](tradeoffs/single/single.pdf) with [success-only observations](tradeoffs/bits/bits.pdf).

The [unrestricted degree bound](tradeoffs/saving/saving.pdf) improves the exponent for arbitrary complex roots at all widths. [Angular counts](tradeoffs/scales/scales.pdf) give a related approximation bound at unchanged degree. See also the [exact answer for linear amplitudes](tradeoffs/linear/linear.pdf) and the [cost of a prescribed common factor](tradeoffs/weight/weight.pdf). In the model of independent input copies, compare [block measurements](tradeoffs/blocks/blocks.pdf) and the [finite minimum bracket](tradeoffs/copies/copies.pdf).

The [two-location study](tradeoffs/twosites/README.md) optimizes the multiplicities themselves. [Few roots near the interval](tradeoffs/duality/README.md) suffice for a sharp two-factor power even if there are many different locations farther away. [Releasing common roots](tradeoffs/moves/README.md) can restore cost one. See the [four-way comparison](tradeoffs/comparison/README.md) for a fixed signal with affine factors.

The [companion on approximation and measurement](tradeoffs/README.md) makes the endpoint construction quantitative uniformly in the number of bins. It treats the loss from reoptimizing subsets, degree slack, precision, scoring all outcomes and statistical estimation. Its [factorizer and verifier](tradeoffs/software/README.md) include a matching solver for quadratic factors and separate proofs of optimality on higher-degree examples. The [Gaussian analysis](tradeoffs/paper/gausslaw.tex) classifies the cost at each fixed cap under near-best polynomial accuracy. For one walk model the [budget calculation](tradeoffs/software/gauss_budget.py) proves a minimum of 61,820 calls for the specified sufficient rule.

## What is proved

- **Necessary scales.** In the class covered by the [loss theorem](paper/loss.pdf), keeping a positive fraction of $\sqrt D$ forces $\mathcal L=O(\log D)$. For $\mathcal L=D^{\eta+o(1)}$ with $0<\eta<1$, retaining the exponent one half requires $\eta=2/3,4/5,6/7,\ldots$. The [spacing test](lean/PQSP/Spacing.lean) checks the arithmetic step. Existence at these values remains open.

- **Unrestricted roots.** The [one-half exponent](paper/circles.pdf) also holds as an upper bound with $1+\sum_z(1+|z|)^{-2}$ replacing $D$, counting amplitude roots with multiplicity. At $D=kq$ the same proof gives a joint upper coefficient $1/2$ in units of $k\log q$ by recursion. The [simultaneous estimate](tradeoffs/frontier/frontier.pdf) improves this to $1/3$ as $k,q$ both grow. The [lower construction](tradeoffs/PROOF.md) gives $1/4$. The optimal coefficient in this limit is unknown.

- **All widths.** Uniformly for $D,k\ge2$, $\log\mathcal K_{D,k}=\Theta(k\log(1+D/k))$. For $2\le k\le D$, the exchange algorithm gives $\mathcal K_{D,k}\le (400M^2)^{k-1}$. A second construction allows prescribed loads. For $k\ge D$, a classical theorem of Borwein gives the exact singleton answer. The cases $D\le1$ and $k=1$ cost one.
- **Unrestricted power saving.** The [balanced factor theorem](tradeoffs/saving/saving.pdf) gives $(Cq^{1-a})^{k-1}$ for $D=kq$ and absolute $a>0$, $C$. At the minimal cap $q=\lceil D/k\rceil$, fill vacancies with roots tending to infinity and delete them after splitting. The proof has no useful numerical threshold for the saving.
- **Varying heights.** A slope strictly below one for the graph of absolute imaginary parts suffices for the sharp two-factor exponent. The height condition in [Section 11](paper/lift.pdf) also permits independent downward changes by subpower factors. The inherited graph condition yields an upper bound at every width by binary splitting. For real roots alone see the stronger [many-factor theorem](tradeoffs/manyreal/).
- **Interval roots and a thin ellipse.** With $z=\cos(\pi(a+i b))$ up to conjugation, $0\le a\le1$ and $0\le b\le w\le1$, [Sections 8 and 9](paper/angles.pdf) give $C_\xi D^{1/2+\xi}\max(1,Dw)^C$ for any fixed $\xi>0$. Here $C$ is absolute. For $2\le k\le D$ a power of two, repeat the split to get $[C'_\xi(D/k)^{1/2+\xi}\max(1,Dw/k)^C]^{k-1}$. These are existence estimates. They give no practical value of $C_\xi$.
- **Sharp strip constants.** With at most $r$ exceptions outside $|\Re z|\le1/\sqrt2$ and fixed $r$, [Theorem 5.1](paper/packets.pdf#page=11) reduces the exact limiting coefficient of $\sqrt D$ to a weighted optimization on lists of at most $r$ points. It is $2.67997070\ldots$ for $r=1,2$ and $3.68343057\ldots$ for $r=3,4,5$. The case $r=5$ uses a computer-assisted inequality. All positions can move and the roots may all be distinct.
- **Fixed width.** The [third paper, Theorem 1.1](paper/quantitative.pdf) gives $D^{k-1}(\log(10D))^{C_k}$ for each fixed $k\ge2$. This replaces the $D^\varepsilon$ loss of the second paper. It gives a polynomial bit search on indexed Gaussian rational roots at each fixed width. The degree of this running-time bound is too large for the search to be practical.
- **Root locations.** For roots at distance at least $h\in(0,1]$ from the interval, the separate bound $C_k h^{1-k}$ is independent of degree. Mutual separation is unnecessary. For two threads this gives $O(\sqrt D)$ when $h\ge D^{-1/2}$. A dense subset on the angular interval can give a constant cost even when all other roots are unrestricted.
- **Two threads.** The sharp equivalent for at most two distinct types is $\sqrt{2D/\omega}$ where $\omega e^\omega=e^{-1}$. Four types give a strictly larger asymptotic coefficient. For any fixed limit $r\ge2$ on the number of types, the sharp order is $\Theta_r(\sqrt D)$, uniformly even as complex locations coalesce. Theorem 9.1 of the third paper bounds the cost by $\sqrt D\exp(C r^2\log(2r))$ for $r\ge2$.
- **Root heights and angular spacing.** Write $z_i=\cos(\phi_i+\mathrm i u_i)$ with $0\le\phi_i\le\pi$. There are absolute $\alpha,\kappa>0$ giving $K_2=O(D^{1-\kappa})$ if each root is real or satisfies $|u_i|\le D^{-1+\alpha}$ or $|u_i|\ge D^{-\alpha}$. If **all** heights are at most $D^{-1+\alpha}$ and the ordered angular gaps are at most $D^{-1/2+\alpha}$ then $K_2=O(D^{1/2-\kappa})$. For odd $D$ include the two endpoint gaps. For even $D$ only the gaps within successive pairs matter. The proof does not give useful numerical values of the exponents. For a subset with angular heights and consecutive gaps at most $g\ge1/D$, endpoints included, there is an $O((Dg)^2\log^2(2Dg))$ bound regardless of the other roots.
- **Angular counts.** In the [fourth paper, Theorem 1.1](paper/energy.pdf), take $g=D^{-\beta+o(1)}$ with $0<\beta<1$. If every angular interval of length $g$ contains at least $cDg$ roots of height at most $g$, then $K_2\le D^{1-\beta+o(1)}$. The other roots are unrestricted. This gives the half exponent at $\beta=1/2$ under a lower count condition, with a possible subpower loss. Theorem 5.1 gives an estimate for irregular configurations via logarithmic energy and rounding.
- **Exact filters.** Section 8 of the fourth paper solves the direct and both signed word optima at cap $m$ for every globally nonnegative even quartic in $T_m$. The [certificate reader](software/quartic_check.py) accepts a binary order without expanding the degree-$4m$ polynomial. These filters favor the signed method or tie it in the bounded-outcome amplitude.
- **Peak regions.** In the fifth paper, Theorem 7.1 gives $K_2=O(\sqrt D)$ if a bounded number of reference points near the maximum have bounded penalty $\mathcal B(C_{2,m})$. The points can move together as the degree grows. The condition measures how quickly the response becomes small away from the references. For two separated regions, Theorem 6.1 gives the sharp power $\lfloor k^2/4\rfloor/k$ at fixed $k$.
- **Precision.** Theorem 2.1 proves a sharp worst-case change of order $\min\{\log D,D\delta^{1/(2D)}\}$ in the log of the optimal two-thread cost for a uniform input error $\delta$. Controlling the optimum to a fixed factor by uniform accuracy alone takes $2D\log_2 D+O(D)$ bits in the worst case. This statement allows an adverse perturbation. In Theorems 8.1 and 9.1 the algorithm chooses the nearby polynomial.
- **Very fine meshes.** Under the lower count hypothesis above, Theorem 9.1 gives $K_2\le C_{c,\eta}(Dg)^{1+\eta}$ for every fixed $\eta>0$ uniformly over $1/D\le g\le1$. The exponent now applies even if $Dg$ grows more slowly than any power of $D$.
- **Repeated Chebyshev roots.** For even $m$ and odd $p$ the optimum for $T_m^{2p}$ is $4.789267949\ldots+\Theta(m^{-2}+p^{-1/2})$. The [proof](paper/powers.pdf) gives an exact grid optimizer once $p\ge m-1$. The same list wins on the full interval for odd $p\ge36m^4$ and loses for $m-1\le p\le c m^4$ with a small absolute $c>0$. The trial comparison has a different threshold. At every odd power from 15 onward the best signed word sum at cap $mp/2$ costs 73,781 trials under the stated rule.
- **A few roots cover the angle range.** Write the $D$ representative roots as $\cos(\phi+i b)$ with $0\le\phi\le\pi$. Look for a sublist with $|b|\le g$ and all angular gaps at most $g$, including the two end gaps. The [mesh theorem](paper/mesh.pdf) bounds $K_k$ by $C_k(Dg)^{k-1}\log^{C_k}(10Dg)$ if $1/D\le g\le1$. The other roots may be arbitrary. With two threads, $g=O(D^{-1/2})$ gives a square-root bound up to logarithms. Without a fine mesh the unrestricted question remains.
- **Direct versus biased mixtures.** For even polynomial targets, the [cosine study](paper/waves.pdf) proves a sharp order-$D$ largest advantage in the squared outcome bound and the weighted cost. The theorem fixes $k$, the limiting ratio of serial to per-thread degree in $(0,2k)$ and a bias below the corresponding threshold. It concerns these two prices, with parallel products of squared Chebyshev polynomials and real serial contractions as the competing terms.
- **Unequal degrees.** For $T_m^{2p}$, let $d$ be the difference of the two prescribed degrees. For $1\le d=o(m)$, the optimum tends to $4.789267949\ldots$ as both $m$ and $p$ grow. This includes the closest degrees at odd $mp$. At the opposite extreme, when the smaller degree $l$ is tiny compared with $m$, the [ninth paper](paper/mismatch.pdf) gives a sharp equivalent proportional to $m/l$. For any fixed number of prescribed positive degrees the order is $\max(1,m/l)$ with $l$ the smallest degree.
- **Wider range of counts.** If $r=D^{o(1)}$, the [revised bound](paper/spread.pdf#page=3) gives $K_2\le D^{5/6+o(1)}$. This includes every fixed power of $\log D$. If the roots also stay a fixed distance from both ends, the upper exponent drops to $1/2+o(1)$. Here $r$ counts points meeting the test intervals. One may instead use the number of distinct roots, with a minimum of two. The [unrestricted theorem](paper/circles.pdf) removes both restrictions.
- **What a marker count measures.** Even with the best split, the two factors can attain their largest magnitudes at different inputs. The test intervals indicate where an individual root is close enough to matter in the proof. For $T_m^2$ the smallest count is $(372/439)m+O(1)$. For $T_m^4$ it is exactly $m$, yet two identical factors give cost one. See the [proof of the fraction](orbits/) and the [34 finite examples](markers/). The local $\log\log D$ obstruction in the paper concerns a prescribed test set.
- **Optimization.** Deciding whether $K_2=1$ is NP-hard on normalized rational input. At fixed width there is a quasipolynomial approximation scheme for general inputs and a fully polynomial one for the endpoint family. With $q$ distinct types, dense rational input of bit length $b$ admits exact optimization in $2^{2^{O(q)}} b^{O(1)}$ bit operations, using the integer cone theorem cited in Section 8.4. The implementation uses an elementary dynamic program for rational quadratic types.
- **Binary multiplicities.** Given a fixed number of distinct rational quadratics and their binary multiplicities, Theorem 10.1 of the third paper proves polynomial bit time for an exact minimizer, including a binary thread count. The proof uses convex integer cone optimization and lower bounds for linear forms in logarithms. A [separate two-thread implementation](countcuts/) finds and verifies a minimizing allocation on every one of 13 tests. Its search tree can grow exponentially.
- **Basis comparison.** At fixed $k$, the largest ratio of the optimal signed Chebyshev product shot proxy to the direct shot proxy on even inputs is $\Theta_k(D)$, even allowing higher-degree cancellation. Other inputs favor the signed method by a polynomial factor. Neither bound compares all quantum algorithms.

## How a split works

One conjugate pair or one double real zero is an object. Multiplicities give repeated objects. With the upper-half-plane representatives write $P(x)=\prod_i(x-z_i)$. The complete minimization is the finite search over partitions into bins of size at most $M$, with objective

$$
\frac{\prod_{j=1}^k\left\|\prod_{i\in B_j}(x-z_i)\right\|_\infty}{\|P\|_\infty}.
$$

Conjugating individual representatives preserves all real-axis magnitudes. The leading scales have prescribed product of moduli. Every feasible factorization arises this way up to those choices. Empty bins and uneven loads can matter.

The fast construction exchanges roots to increase the product of within-bin distances. At termination a partial-fraction identity bounds the ratio at distinct peak points, and a zero count controls small distances. This guarantees a feasible split. The [exact optimizer](software/README.md) uses a separate search with independently verified lower and upper bounds. Its worst-case work can be exponential. The checker distinguishes an exact minimizing partition from a relative guarantee and from a partial search.

The [second paper](paper/endpoints.pdf) gives another way to certify optima. Split the list of indices in half and reuse each pair of test points across all assignments. On a degree-44 rational approximation to $1/(1+3x^2)$, nine such pairs certify the exact winner among 352,716 allocations. The older search used 218,103 tree nodes. These are different units of computation. Both searches can take exponential work. Of 34 inputs, 31 have a proved winner at the original tolerance. [Additional certificates](joins/refined.csv) determine minimizing assignments in the other three cases.

## Where the advantage survives

For a raw input the direct outcome scale is $A=\|R\|_\infty K_k^2$ after normalization. With statistical error 0.01 and confidence 95%, $\lceil73780 A^2\rceil$ independent trials suffice in the stated model. The weighted proxy $W$ multiplies an upper bound on the second moment by mean charge, with charge one plus peak query depth. These measures answer different questions.

| Case | Verified comparison |
| --- | --- |
| [Near-purity window](packets/window.json), $D=2^{21}$ | For the fixed polynomial the optimal assignment gives 2,596,350 sufficient trials. The separate-cycle assignment gives a prescription above $9.54\cdot10^{18}$. If the polynomial may change at trace bias $1/50\,000$, the shifted-center product gives 1,180,484 and a degree-24,003 serial approximation gives 73,780. |
| [Gaussian weight with oscillations](combs/), $m=64$, $p=256$ | 73,780 trials for an optimal product, 8,182,269 for dividing the oscillating roots equally and 295,120 for the best signed sum of squared Chebyshev products. Adding bounded odd serial polynomials cuts the optimum to 52. All estimates are unbiased for the same polynomial trace. |
| [Cosine filter](tones/), frequency 4096 | Two direct filters of degree 4300 need 73,780 trials under the rule. Even with trace bias 0.001 allowed, every mixture of squared Chebyshev products and bounded real serial polynomials through degree 4300 needs at least 28,881,610 under the rule. At twice the serial cap the lower bound is 2,972,116. The direct trace bias is below 0.000002. |
| $T_9^{202}$, two threads | Raising the larger degree from 455 to 456 reduces the [optimal direct trial bound](mismatch/) from 11,593,180 to 1,196,151. The second split requires a higher degree cap. |
| $T_9^{5970}$, two threads | The new [optimal list](checks/nine/) saves three direct trials at the switch. A signed sum at the same cap needs 73,781 trials by the same rule. For an angular Gaussian target, the bias budget instead allows two identical filters at a total of 75,670 trials. |
| $T_{2m}^2$, two threads | The split by sign can cost exponentially much. The minimum is exactly $3+2\sqrt2$. A signed expansion can be cheaper still. |
| $((3x-x^3)/2)^4$, two threads | Direct $A=1$ against optimal signed amplitude $11941/8192$ at unrestricted degree. Randomized serial Chebyshev orders beat the direct weighted cost. |
| $((9x^2-4)/5)^4$, two threads | Direct $W=3$ beats optimized signed words and separately beats every exact finite serial mixture in the relaxed model. A mixture that switches between the two classes can do better than three. |
| Same quadratic filter with depth at most two | The best finite mixture of two-bin words and serial contractions has $A=1493/1250$ and $W=4.27402114\ldots$ even when serial degree up to four is allowed. |
| Band-pass filter $[(27/4)x^2(1-x^2)^2]^{21}$ | At ideal depth 32 the direct trial prescription gives 83,775. Any signed sum of squared Chebyshev words at trace bias at most 0.001 in all dimensions needs at least 92,216 by the same prescription. Unrestricted serial contractions can give a lower amplitude. |
| Squared sine with frequency four | A degree-30 approximation uses 91,653 direct trials at depth eight. At trace bias 0.001 the same prescription requires at least 157,270 trials against arbitrary parallel words mixed with odd serial contractions of degree at most eight, with trace control in all dimensions. |
| [Four-root example](powers/) | At power 17 the preferred direct list saves 4,612,967 trials relative to balancing the copies of each root. Its query depth doubles. A signed sum at the same nominal cap wins on the trial bound. |
| [Gaussian of degree 108](reflection/) | The direct prescription gives 73,781 trials. The best signed parallel words give 289,740. Allowing an odd serial response at depth 54 reduces the count to 3,393. |
| Scaled $T_{128}$ filters | Direct $W=129$. Even allowing mixtures of serial responses with parallel signed words and trace bias 0.01 on rank-two states, $W>133$ at width 64 and $W>325$ at width 4,096. These widths require substantial copy resources. |

Theorem 9.2 of the first paper gives a growing-width separation even for a larger mixture class. It allows a free offset and any width up to $k$ in a parallel atom. Arbitrary direct filters as atoms, adaptive protocols and spectrum-dependent variance optimization fall outside this comparison.

## Reproducing the work

| Material | What to check |
| --- | --- |
| [Leading constant](limits/) · [all 30 rows](limits/limits.csv) | Two exact readers for the growing cluster, including the repeated case, plus finite arithmetic checks |

| [22 benchmark rows](results/costs.csv) · [spectra](results/states.csv) · [exchanges](exchanges/exchange.csv) | Exact direct winners, 1,024 seeded shuffles per row, the Appendix E and cap-respecting decompositions, 88 dictionary optimizations, rational gate lists and 66 ideal-state tests |
| [Approximation examples](approximations/) · [multiplicities](profiles/) | Five general sweeps, the degree-188 endpoint input and five count-based examples including a 30-thread certificate |
| [Larger entropy filters](entropy/costs.csv) | Six separately designed powers, degrees 1,152 through 5,760, with spectral promises, continuous error certificates and ideal controlled-walk implementations |
| [Search comparison](reserves/comparison.csv) · [controls](reserves/controls.csv) · [four-location examples](reserves/edges.csv) | Sixteen development cases, fourteen additional filters, continuous costs, seven exact winners on rounded lower-bound examples through degree 2,048 |
| [Half-product certificates](joins/search.csv) | Coverage and exact-winner flags for the paired evaluation algorithm, with a separately implemented checker |
| [Mixed costs](joins/coupled.csv) · [Resource comparisons](joins/resources.csv) · [Circuit checks](joins/gates.csv) | Eighteen further filters and 108 optimization certificates. Direct beats optimized words in the trial bound on 15 filters, and the mixed dictionary on three. All 18 favor the mixed dictionary for the weighted proxy. |
| [Count proofs](countcuts/proofs.csv) · [Band-pass examples](countcuts/bands.csv) | Thirteen exact minimizing allocations, six controls with the prior dynamic program and six independent checks of the closed formula. The largest degree is $6(10^{18}+1)$, encoded by three multiplicities. |
| [Response perturbations](rings/) · [60 certified rows](rings/certified.csv) | Two to eight threads. Exact minimizing splits, uniform change, trace bias, trial and query bounds, 18 expanded direct checks and 36 signed optimization certificates. |
| [Quartic filters](quartic/) · [certified comparisons](quartic/certified.csv) | Thirteen symbolic solutions with exact direct factors, continuous norms, optimal signed expansions, trial and query comparisons. Nine have additional power-basis and dictionary checks. |
| [Reflected search](reflection/certified.csv) · [Marker counts](markers/certified.csv) | Eleven Gaussian optimizers with continuous norms, approximation errors and resource prices. Matching cover and disjointness certificates on 34 inputs. |
| [Chebyshev powers](powers/README.md) · [direct](powers/certified.csv) · [signed](powers/pricing/certified.csv) | 53 continuous-norm certificates and 27 linear programs. Separate readers also check the large-power construction and the [four-root transition](checks/powers/). |
| [Endpoint groups](packets/) · [costs](packets/prices/certified.csv) · [optima](packets/lines/certified.csv) | Uniform bounds for tight growing groups, 1,226 checked boxes in the five-root proof and global four-pair checks through 2,048 distinct nonreal locations. |
| [Mesh certificates](meshes/) · [636 brackets](meshes/certified.csv) | A path and a distance bound optimize the angular spacing for every budget on 34 inputs. |
| [Gaussian weighting](combs/) · [counts](combs/certified.csv) · [resources](combs/resources.csv) | Optimal direct, signed and mixed trial prescriptions in 21 examples at two tolerances. Independent checks of the continuous maxima and exact expansions. |
| [Cosine filters](tones/) · [bounds](tones/certified.csv) | Eleven continuous error proofs and lower bounds on all mixtures at two serial caps. A separate real cosine calculation checks the largest lower certificates. |
| [Unequal degrees](mismatch/) · [direct](mismatch/direct/certified.csv) · [loads](mismatch/loads/certified.csv) · [signed](mismatch/pricing/certified.csv) | 113 optimal splits, 19 allocations and 32 rational linear programs. Two independent calculations check the change at nine roots. |
| [Chebyshev marker limits](orbits/certified.csv) · [Proofs and method](orbits/) | Eleven ranges with constant limiting fraction. The two chains at $A=e$ use 744 centers. An independent reader verifies the radius bounds and both closing steps. |
| [Software guide](software/README.md) · [audit](AUDIT.md) | Reproduction commands, resumption, assumptions, checks against altered data and limitations |
| [Formal statements](lean/README.md) | The two independent upper bounds, lower bounds, and selected ingredients of the comparisons verified by Lean |

Run the following from this directory using Python 3.12 and a TeX installation with `pdflatex`, AMS classes, Latin Modern, TikZ and microtype. The numerical checks use only the Python standard library.

~~~sh
python3 -BO paper/build.py
python3 -BO checks/cubic/replay.py
cd software
python3 -BOm unittest -v
python3 -BOu replay.py
python3 -BOu vandermonde.py ../results ../exchanges --batch
python3 -BOu approx_examples.py
python3 -BOu profile_batch.py
python3 -BOu countcuts_batch.py
python3 -BOu passband_check.py
python3 -BOu quartic_batch.py ../quartic
python3 -BOu ring_batch.py ../rings --regenerate
python3 -BO ../checks/rings/replay.py
python3 -BOu marker_batch.py ../markers
python3 -BOu cheb_power_batch.py ../powers
python3 -BOu power_words.py ../powers/pricing
python3 -BOu power_exact_check.py
python3 -BO ../checks/powers/replay.py
python3 -BO ../checks/powers/figures.py --check ../paper/powers.tex
python3 -BO ../checks/nine/replay.py
python3 -BO ../checks/nine/weights.py
python3 -BO ../checks/nine/figures.py --check ../paper/mismatch.tex
python3 -BOu odd_words.py ../mismatch/pricing
python3 -BOu degree_batch.py ../mismatch
python3 -BO packet_check.py ../packets
python3 -BO packet_window.py ../packets
python3 -BOu mesh_batch.py ../meshes
python3 -BOu comb_batch.py ../combs
python3 -BOu tone_batch.py ../tones
python3 -BO ../tones/replay.py
python3 -BO figures_mesh_wave.py mesh --check ../paper/mesh.tex
python3 -BO figures_mesh_wave.py waves --check ../paper/waves.tex
python3 -BO ../markers/figure.py --check ../paper/spread.tex
python3 -BOu marker_orbit.py ../orbits
python3 -BO marker_orbit_check.py ../orbits/chebyshev.json --e
python3 -BO ../orbits/figure.py --check ../paper/spread.tex
python3 -BOu reflection_batch.py ../reflection
python3 -BOu entropy_batch.py
python3 -BO mixed.py
python3 -BO tables.py
python3 -BOu reserve_batch.py ../results ../reserves
python3 -BOu controls.py ../results ../reserves
python3 -BO quality.py
python3 -BO lag_limit.py
python3 -BOu edge_batch.py ../reserves
python3 -BOu join_batch.py ../joins --controls
python3 -BOu extended_basis.py ../joins
python3 -BOu refine.py ../joins
python3 -BOu coupled.py ../joins
python3 -BOu gate_batch.py ../joins
python3 -BO two_mix.py
python3 -BO sine_gap.py
python3 -BO assess.py ../joins
python3 -BO ../checks/lorentz/replay.py
~~~

The paper builder extracts and compiles the bundled source. With the original TeX stack, add `--match` to require an identical PDF. See the [formal build instructions](lean/README.md) for the pinned Lean and mathlib versions.

The November 2026 [Muramatsu, Senda and Kawachi report](https://ken.ieice.org/ken/paper/20261105y2a6/eng/) motivated the entropy tests. All four fixed-input entropy rows in the first paper show a lower direct shot bound than either the original or the optimized signed expansion, yet the optimized weighted comparison reverses the ranking. These are independent inputs. The public record we found did not expose the authors' coefficients or samples.

All shot counts are sufficient theoretical bounds. Approximation and implementation errors are additional. State preparation, implementing the block encoding, native gates and noise are outside the comparison. No hardware run or device speedup is claimed.

## Contributions and status

Nazeeh Abdul-Hadi set the research objective, comparison priorities and publication requirements. OpenAI Codex developed mathematical arguments, implementations, formal proofs, experiments and manuscript drafts with fresh-context AI reviews. The repository records these as preprint results pending external review. The articles listed above have standalone TeX source packages. No arXiv submission is implied.
