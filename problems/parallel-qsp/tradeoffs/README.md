# Polynomial factorization and measurement tradeoffs in parallel quantum signal processing

[Short guide with a worked example](START.md) · [Short proof](PROOF.md) · [Preprint](paper/tradeoffs.pdf) · [LaTeX and ancillary files](paper/arxiv/tradeoffs.tar.gz) · [Factorizer](factor/README.md) · [Coefficient tools](software/README.md) · [Lean 4](lean/README.md) · [Balanced theorem in Lean](bridge/README.md) · [Prior work](PRIOR.md) · [Verification](AUDIT.md)

**The balanced cost is $(2q)^{\Theta(k)}$ with universal constants.** At fixed width the cost is polynomial in degree. Allowing a fixed small additive error removes the dependence on degree from the exponential base at saturation. Relative error retains the obstruction. Measurement overhead depends on which outcomes are recorded and on the access model.

The [companion study](../README.md) treats the direct problem, its complexity and optimization. This paper takes the exact order as a benchmark. It investigates sharp rates, arbitrary caps, two kinds of approximation, the arithmetic of exact zeros, and measurement and estimation models. The [audit of the starting note](PRIOR.md) reconstructs both proposed proofs. This is an unrefereed preprint.

For a shorter entry point, [Two quadratic amplitudes in parallel quantum signal processing](quadratic/two.pdf) determines the unrestricted maxima at degrees six and eight. In particular $W(2,2)=6.639239662064\ldots$. It also identifies the worst inputs when a small uniform change is allowed. The [worked example and checker](quadratic/README.md) and [standalone source bundle](quadratic/arxiv/two.tar.gz) are separate from the longer paper.

[Read the main results and try a split](RESULTS.md). Under a limit on the initial loss, [sharp bounds from endpoint data](alignment/alignment.pdf) determine the first interval on which a single exceptional root is extremal. At larger allowances, counting exceptions and discounting distant roots sharpen the guarantees. The [selector and verifier](alignment/algorithm/README.md) compare allocations on the whole interval.

For the unrestricted question, [finitely many root locations](finite/finite.pdf) give a strict leading improvement over $1/3$. A [separate endpoint test](terminal/terminal.pdf) gives necessary conditions for reaching that upper coefficient. The [ordered repeated-site problem](weighted/weighted.pdf) has exact solutions under its stated hypotheses. If packets can be recombined before normalization, see [optimal regrouping](orders/orders.pdf), [effective counts](reuse/reuse.pdf) and [exact regrouping certificates](regroup/README.md).

## What the best split can cost

For $k$ slots of degree $q$, put $h_k=\lfloor k^2/4\rfloor/k$. With absolute constants $a>0$ and $C$,

$$
 (2q)^{h_k}\ \le\ W(k,q)\ \le\ (Cq^{1-a})^{k-1}.
$$

The [lower example](PROOF.md) uses just two root locations. The [upper bound](saving/saving.pdf) works for every complex root list and saves a fixed power of $q$ in each of the $k-1$ splitting steps. The proof gives no useful numerical value for $a$. At $k=2$ a [subsequent proof](../paper/circles.pdf) gives $W(2,q)=q^{1/2+o(1)}$ for arbitrary complex roots. Recursing on that result gives a bound of $1/2$ for the coefficient of $k\log q$ as both $k$ and $q$ grow. Whether $W(2,q)/\sqrt q$ is bounded is open.

**When width and local degree both grow**, the [simultaneous proof for unrestricted roots](frontier/frontier.pdf) gives

$$
 \frac14-o(1)\ \le\ \frac{\log W(k,q)}{k\log q}\ \le\ \frac13+o(1).
$$

Here the limits hold at arbitrary relative rates. At fixed width the same proof gives the following powers of $q$, up to errors tending to zero in the exponent.

| Width | Known lower power | Upper power | Power in the small-loss regime |
| ---: | ---: | ---: | ---: |
| 2 | $1/2$ | $1/2$ | $1/2$ |
| 3 | $2/3$ | $5/6$ | $2/3$ |
| 4 | $1$ | $9/8$ | $1$ |

For the last column, first split the amplitude into all its linear factors. The log of the product of their norms divided by the original norm is the individual loss $\mathcal L$. If $1+\mathcal L/k=q^{o(1)}$, the lower power is sharp in the restricted class. With growing width the coefficient in this class is $1/4$. The [distance-sensitive version](frontier/frontier.pdf#page=48) also discounts distant roots. See [the guide](START.md#when-do-the-powers-agree) before using these estimates to budget a measurement.

**For real roots the two-factor exponent is sharp.** With amplitude degree $n=2q$, the worst minimum is $n^{1/2+o(1)}$. The [proof](realroots/realroots.pdf) allows arbitrary positions and multiplicities. The error in the exponent tends to zero and could still conceal a growing factor. The [leading constant](leading/leading.pdf) is known with two, three or four distinct root locations. With [nearby roots in exterior sectors](exterior/exterior.pdf), the power $h_k$ is sharp at every width. See [how to check these conditions](START.md#when-is-the-power-sharp).

[![Two allocations of the same twelve roots. At degree three the multiplier is 73.72. At degree five it falls to 4.19.](allocation.svg)](START.md#a-calculation-you-can-check-by-hand)

In this [worked example](START.md#a-calculation-you-can-check-by-hand), the four slots have the same scalar target in both rows. Raising the cap lets two slots take four extra roots without moving their peaks. The multiplier is the reciprocal of the maximum joint success probability. A measurement budget also depends on which outcomes are retained.

**For many factors with real roots**, let $W_{\mathbb R}$ denote the same worst case restricted to real amplitude roots, so all zeros of the response have to be real. The original real-root estimate as $k,q$ tend to infinity at any relative rate is

$$
 \frac14-o(1)\le \frac{\log W_{\mathbb R}(k,q)}{k\log q}\le\frac13+o(1).
$$

The [strict real-root bound](radial/README.md) replaces the upper coefficient by an absolute $\alpha<1/3$ without giving a numerical gap. It also bounds the coefficient by $1/4$ when the logarithmic counts at both ends have continuous limiting profiles starting at one. The [six-site example](radial/radial.pdf#page=36) still forces a positive coefficient in that class.

The [many-factor proof](manyreal/README.md) also covers degrees between multiples of $k$ with the two adjacent group sizes. For unrestricted $W$, the [lower construction](game/README.md) improves the factor accompanying $q^{h_k}$ to $(66.43)^{k/4}\exp(-O(1+k\log(q)/q))$ for $q\ge6$. The upper bracket of 68 in that paper concerns one family.

### Which roots matter?

At amplitude degree 64, two exchanges lower the cost of splitting the uniform midpoint quantiles from 16.737049 to 1.210205. [Try the allocation](quantiles/README.md). The same study proves when the cost per factor is bounded as degree grows. It includes an example showing why a good counting rule sometimes needs a further exchange near an endpoint.

For real roots the [effective count](effective/README.md) can replace the degree in several bounds. For general complex roots the [corresponding estimates](compression/README.md) give a power below one for two factors, and the sharp square-root order when only a fixed number of roots are nearby and the rest have modulus at least a specified radius. The [worked examples](START.md#which-roots-matter) explain the limits of using a real surrogate.

## Three ways to try it

- **Start with roots.** [Run one command](factor/README.md) on the five-location example. The certified minimum under the count restriction is about **4.31414**. A cyclic assignment at the same degree costs about **10,312.97**. [Check both values by a second calculation](factor/WINDOW.md).
- **Try 1,024 locations.** [Improve a cyclic sweep](factor/POLISH.md) and [verify the assignment](factor/polish/mixed1024.proof.json) whose cost is exactly one. The heuristic found 58 of 60 small optima. When a proposed change passes the independent check, its improvement holds over the full interval.
- **Start with a measurement.** For a different window, four slots of degree sixteen, two endpoint placements and three possible observations give very different trial counts. [Read the comparison](START.md#what-do-we-gain-by-keeping-the-sign) or [verify the bounds](readout/README.md).

## Which paper should I read?

Start with the [seven-page illustrated guide](guide/guide.pdf). It follows the same polynomial through different assignments, explains the sharp order and reads the measurement budgets from a certificate. The [guide source](guide/arxiv/guide.tar.gz) includes data for all five figures.

| Question | Result | Check it |
| --- | --- | --- |
| How much can one count inequality prove? | [The strongest lower certificate](quota/quota.pdf) can be found in polynomial time for balanced degrees. With three real sites it can still miss a factor of order $\sqrt n$. | [Continuous solvers and Lean](quota/README.md) · [Source](quota/arxiv/quota.tar.gz) |
| Can we optimize when roots are very far away? | [Small effective counts](compression/compression.pdf) give sharp asymptotics, a sorting rule and a second scale when the cap grows. | [Allocation and verification](compression/README.md) · [Source](compression/arxiv/compression.tar.gz) |
| When can each factor cost a constant? | [Quantiles and samples](quantiles/quantiles.pdf) · For quantiles the bound per factor is independent of degree. An optional search handles count error and endpoint roots. | [Two algorithms](quantiles/README.md) · [Source](quantiles/arxiv/quantiles.tar.gz) |
| Can few large peaks determine the power? | [Locations of large values](peaks/peaks.pdf) · The sharp powers follow with at most seven limiting maxima and a condition at the maximizing endpoints. | [Seven peaks](peaks/README.md) · [Source](peaks/arxiv/peaks.tar.gz) |
| What about a whole interval of maxima? | [Flat maxima](plateau/plateau.pdf) · Extra roots within the plateau help control isolated peaks under the stated rank or separation hypotheses. | [Density checks](plateau/README.md) · [Source](plateau/arxiv/plateau.tar.gz) |
| Can the degree exaggerate the cost? | [Distant real roots](effective/effective.pdf) · The sharp power for two factors is one half in a weighted count. The same count controls many factors. | [Three sites](effective/README.md) · [Source](effective/arxiv/effective.tar.gz) |
| How much do distant complex roots cost? | [Distant complex zeros](compression/compression.pdf) · One exceptional root can force the square-root order attained with a bounded number of exceptions. | [Rational brackets](compression/README.md) · [Source](compression/arxiv/compression.tar.gz) |
| Can one split work at every added height? | [Variable heights](curves/curves.pdf) · One split works for every common addition to squared distances under the pairwise condition. There are sharp rates for distance budgets. | [All lifts and Lean](curves/README.md) · [Source](curves/arxiv/curves.tar.gz) |
| Can a real root lie below a nonreal one? | [Small displaced populations](displaced/displaced.pdf) · The two-factor power is one half under local count and height conditions. | [Three lists](displaced/README.md) · [Source](displaced/arxiv/displaced.tar.gz) |
| What is lost by replacing complex zeros? | [Real replacements](transport/transport.pdf) · The sharp expected log loss approaches log two. Separate optimization can violate a probability constraint. | [Phase example](transport/README.md) · [Source](transport/arxiv/transport.tar.gz) |
| What happens for arbitrary complex roots? | The [joint upper coefficient](frontier/frontier.pdf) is $1/3$. At small individual loss the sharp coefficient is $1/4$. | [Checks](frontier/README.md) · [Lean](frontier/lean/README.md) · [Source](frontier/arxiv/frontier.tar.gz) |
| What can endpoint counts tell us? | The [real-root refinement](radial/radial.pdf) proves a strict gain below $1/3$ and gives explicit bounds from counts and residues. | [Examples and verifier](radial/README.md) · [Source](radial/arxiv/radial.tar.gz) |
| What happens to the exponent with many slots? | [Many real factors](manyreal/manyreal.pdf) give upper coefficient $1/3$ at growing width and degree. The lower coefficient is $1/4$. | [Finite assignments](manyreal/README.md) · [Source](manyreal/arxiv/manyreal.tar.gz) |
| How large can the lower bound be? | [A weighted potential game](game/game.pdf) increases the unrestricted lower base from 64 to 66.43. | [Interval checks](game/README.md) · [Source](game/arxiv/game.tar.gz) |
| How much does distance help? | [One exceptional root](distance/distance.pdf) gives two scales. A different exact sorting rule works for several roots near an endpoint. | [Sorting and Lean](distance/README.md) · [Source](distance/arxiv/distance.tar.gz) |
| How does the leading term depend on support? | [Endpoint profiles](profiles/profiles.pdf) bound the coefficient for fixed support. [Length and location cutoffs](cutoff/cutoff.pdf) bound both parameters at every positive threshold. | [Calculator](profiles/README.md) · [Checks](cutoff/README.md) · [Profiles source](profiles/arxiv/profiles.tar.gz) · [Cutoff source](cutoff/arxiv/cutoff.tar.gz) |
| How does a better split affect a real estimate? | [A Gaussian purity window](factor/purity/purity.pdf) has two extremal spectra of rank four. A fixed correction gives 12,043 sufficient ideal trials on a unit split. | [Experiment and proof](factor/purity/README.md) · [Source](factor/purity/arxiv/purity.tar.gz) |
| Which sign changes have a formal proof? | [Integer transfers](realformal/supplement.pdf) control both near ranges. A signed comparison implies a bound at separate maxima. | [Lean](realformal/README.md) · [Source](realformal/arxiv/supplement.tar.gz) |
| How hard are real roots? | [Real zeros](realroots/realroots.pdf) give sharp power $1/2$ for a balanced split into two. One split works on many compact sets at once. | [Proof guide](realroots/README.md) · [Source](realroots/arxiv/realroots.tar.gz) |
| Can we determine the leading constant? | [Four moving locations](leading/leading.pdf) increase the limiting coefficient from $2.67997$ to $3.68343$. | [Tables and exact checks](leading/README.md) · [Source](leading/arxiv/leading.tar.gz) |
| What if the roots are above the interval? | [Separated centers](cones/cones.pdf) allow arbitrary populations and multiple heights in a cluster. The two-factor power is $1/2$. | [Cluster checks](cones/README.md) · [Source](cones/arxiv/cones.tar.gz) |
| Is the lower exponent sharp at all widths? | [Exterior sectors](exterior/exterior.pdf) give the exact degree power when every root close to the interval is in one of the two sectors. | [All residues](exterior/README.md) · [Source](exterior/arxiv/exterior.tar.gz) |
| Can two ends compete? | [A joint endpoint bound](paired/paired.pdf) reduces the upper coefficient to $1/3$ per factor under a sparse occurrence condition. | [Finite examples](paired/README.md) · [Source](paired/arxiv/paired.tar.gz) |
| Where can we move root counts? | [Graded meshes](graded/graded.pdf) give a local criterion. Adding roots can change the target sharply. | [Mesh checker](graded/README.md) · [Source](graded/arxiv/graded.tar.gz) |
| Which multiplicities are hardest with two root locations? | [The worst two-site split](twosites/twosites.pdf) can be certified with at most four scalar brackets. Ten slots of degree four give a 4 to 36 split. | [Search and Lean proofs](twosites/README.md) · [Source](twosites/arxiv/twosites.tar.gz) |
| What if most roots stay away from the interval? | [Sparse nearby roots](duality/duality.pdf) give sharp powers $1/2$ or $1/4$ for two factors, depending on endpoint clearance. | [Examples and verifier](duality/README.md) · [Source](duality/arxiv/duality.tar.gz) |
| How many prescribed roots must move? | [A family of examples](moves/moves.pdf) with $M$ nearby pairs requires order $M$ moves to recover cost one. | [Move calculator](moves/README.md) · [Source](moves/arxiv/moves.tar.gz) |
| What if a trial chooses a product at random? | [Positive mixtures](positive/positive.pdf) can save an unbounded factor at fixed positive error below $1/2$ while retaining the same exponential base. | [Continuous certificates](positive/README.md) · [Source](positive/arxiv/positive.tar.gz) |
| How much can signs help? | [Signed weights](signedcost/signedcost.pdf) have an exact worst value for every number of affine slots and every tolerance. | [Restricted solver](signedcost/README.md) · [Source](signedcost/arxiv/signedcost.tar.gz) |
| What does one more slot buy? | [Spare slots](spares/spares.pdf) create a sequence of thresholds. See [one signal and four answers](comparison/README.md). | [Numerical bounds](spares/README.md) · [Source](spares/arxiv/spares.tar.gz) |
| What can be guaranteed for any roots? | [A power saving](saving/saving.pdf) gives the right logarithmic order and an upper exponent strictly below one per split. | [Proof guide and tests](saving/README.md) · [Source](saving/arxiv/saving.tar.gz) |
| What does a uniform error buy? | [The angular count bound](scales/scales.pdf) preserves degree and normalization. The base now involves the logarithm of the precision divided by the width. | [Exact mesh optimizer](scales/README.md) · [Source](scales/arxiv/scales.tar.gz) |
| Which response is hardest with linear factors? | [The square of a Chebyshev polynomial](linear/linear.pdf) is the unique worst target below error $1/2$. An affine change in its values is optimal. | [Build rounded factors](linear/README.md) · [Source](linear/arxiv/linear.tar.gz) |
| Can we safely prescribe an identical part in two slots? | [The cost of that constraint](weight/weight.pdf) can grow with the number of nearby pairs. Releasing it can bring the optimum down to one on the same input. | [Exact checks](weight/README.md) · [Source](weight/arxiv/weight.tar.gz) |
| How large should a joint measurement be? | [Block size 260](blocks/blocks.pdf) uniquely minimizes a range criterion for a degree-132 filter. A variance guarantee uses 1,200 copies per block. | [Block calculations](blocks/README.md) · [Source](blocks/arxiv/blocks.tar.gz) |
| How many copies must any joint measurement use? | At error 0.01 and 95% confidence the minimum for that filter lies in [500 consecutive integers](copies/copies.pdf). | [Estimator and checks](copies/README.md) · [Lean](copies/lean/README.md) · [Source](copies/arxiv/copies.tar.gz) |
| Can counts alone determine the best assignment? | [Two locations](near/near.pdf) admit a common optimal split at every feasible cap. Two singleton sites beside a repeated root can change the decision. | [Try 72 roots](near/README.md) · [Source](near/arxiv/near.tar.gz) |
| Is it safe to keep every count near its mean? | [Balancing repeated roots](radius/radius.pdf) can rule out every low-cost split. | [Compute a radius](radius/README.md) · [Source](radius/arxiv/radius.tar.gz) |
| How can I optimize when multiplicities are huge? | [Certified root allocation](prices/prices.pdf) uses linear programming and lattice reduction. | [Run the verifier](prices/README.md) · [Source](prices/arxiv/prices.tar.gz) |
| Which allocation minimizes variance for an unbiased payoff? | [At a spectral window](single/single.pdf), pairing endpoint roots is optimal for the specified single-trial experiment. | [Compare payoffs](single/README.md) · [Source](single/arxiv/single.tar.gz) |
| Can a failed trial still tell us something? | [Retaining the sign](readout/readout.pdf) gives a provable saving under forced separate placement. | [Run a sign count](readout/README.md) · [Source](readout/arxiv/readout.tar.gz) |
| What if we see only a success bit? | [Changing allocations](bits/bits.pdf) can reveal power sums that a single allocation hides. | [Compare ambiguities](bits/README.md) · [Source](bits/arxiv/bits.tar.gz) |
| Can I check a proposed split without repeating the search? | [At three locations and full capacity](triangles/triangles.pdf), six row norms suffice. A vacancy counts as a type. | [Run the solver](triangles/README.md) · [Source](triangles/arxiv/triangles.tar.gz) |
| What if only comparisons reveal the root locations? | [Hidden sites](hidden/hidden.pdf) shows how the number of signs depends on the allowed increase in log cost, including the cost of choosing without any signs. | [Try a tolerance](hidden/README.md) · [Source](hidden/arxiv/hidden.tar.gz) |
| How does spare capacity change the sharp exponent? | [The three- and four-site curves](caps/caps.pdf) differ precisely at $1<n/q<4/3$, where $n$ is the amplitude degree. | [Finite checks](caps/README.md) · [Source](caps/arxiv/caps.tar.gz) |
| What happens beyond four sites? | [Moving roots](sites/sites.pdf) gives leading powers for five or six sites under a reality condition, and bounds when most roots coincide. | [Exact calculations](sites/README.md) · [Source](sites/arxiv/sites.tar.gz) |
| Can two slots handle many tightly clustered real roots? | [A small interval cover](markers/markers.pdf) gives the sharp power $1/2$ for real roots under a subpower count condition. The complex upper power is $3/4$ in that regime. | [Distinct-root tests](markers/README.md) · [Source](markers/arxiv/markers.tar.gz) |
| Are three distinct root locations enough to force the known lower power? | [Yes, even two suffice](rates/rates.pdf). For up to three locations the upper bound has the same power. The paper also bounds the large-width base for quadratic slots between 3.53 and 4.40. | [Three-site solver](rates/README.md) · [Source](rates/arxiv/rates.tar.gz) |
| Does a fourth location change that power? | [The same exponent holds](clusters/clusters.pdf). Even so, splitting every count as evenly as possible can be expensive on a particular input. | [Millions of roots in four columns](clusters/README.md) · [Source](clusters/arxiv/clusters.tar.gz) |
| How much of the log modulus do we need to know? | For $s$ locations at fixed $s,k$, the first [$2s-2$ rescaled cosine coefficients](moments/moments.pdf) are enough for a polynomial bound. One fewer can be exponentially worse. | [Moving roots between factors](moments/README.md) · [Source](moments/arxiv/moments.tar.gz) |
| With four complex sites, how bad can five coefficients be? | [The log cost is bounded linearly](pressure/pressure.pdf) in their maximum absolute size plus one, per slot. The real examples give a matching order at fixed width. | [Two integer sign checks](pressure/README.md) · [Source](pressure/arxiv/pressure.tar.gz) |
| Can the maximum of every subproduct be found by checking two points? | [Yes, in a sharp vertical strip](strip/strip.pdf). There is an exact worst cost there and a sharp degree exponent when a few roots may leave. | [Endpoint solver](strip/README.md) · [Source](strip/arxiv/strip.tar.gz) |
| How expensive is a change of degree using a limited set of roots? | [Changing the degree of a divisor](shifts/shifts.pdf) gives the leading loss from this operation under a packing bound. The quantity is a variation of a quotient, separate from the cost of the full product. | [Reallocation solver](shifts/README.md) · [Source](shifts/arxiv/shifts.tar.gz) |

Each study has its own source archive. The [audit](AUDIT.md) lists which proofs are formal, which assertions use finite computation and which comparisons prove optimality.

### The main distinction

The best split can be costly even if the target never exceeds one. The four-slot example on [page 2](paper/tradeoffs.pdf#page=2) gives a multiplier of about 73.7 at degree three and 4.19 at degree five, for the same response. The [short guide](START.md) explains the arithmetic and the difference between a multiplier, a shot budget and a statistical lower bound.

A second example goes in the other direction. For one degree-240 Gaussian response, [adding three cubic slots](counts/width/study.csv) takes the multiplier from above 1.38 to below 1.001. Fewer than 43 slots cannot reach 1.01. If the response may change within a tolerance, a separate [design tool](software/flat_combine.py) returns and verifies filters whose multiplier attains the mathematical minimum.

## One product

Let $R$ be real of degree $2D$, globally nonnegative and of uniform norm one on $[-1,1]$. Choose $k\ge2$ complex polynomials of degree at most $q$ with

$$
 R(x)=\prod_{j=1}^k |F_j(x)|^2 \quad(x\in\mathbb R), \qquad
 K=\prod_{j=1}^k\|F_j\|_\infty .
$$

Minimize $K$ first, then take the worst $R$. At $D=kq$ call this $W(k,q)$. With $h_k=\lfloor k^2/4\rfloor/k$, the [two-site construction](paper/exact.tex) and the [companion exchange bound](https://github.com/nazeeh111/open-physics/blob/255b6a2be2c5270238b972653396d82a7b981eaf/problems/parallel-qsp/paper/direct.pdf) give

$$
 (2q)^{2k/9}\le (2q)^{h_k}\le W(k,q)\le(400q^2)^{k-1}.
$$

The [earlier bound using peak locations](paper/inflation.tex) improves this to

$$
 W(k,q)\le\min\left\{\left(\frac{\mathrm e kq}{k-1}\right)^{2(k-1)},\ (C\log(2q))^{k-1}q^{e_k}\right\},
$$

where $e_k=k-1+(2/k)\lfloor(k+1)^2/8\rfloor\le(5k-2+1/k)/4$. This improves the power of $q$ in the first exchange bound at every fixed $k\ge3$. For two threads it gives $4\mathrm e^2q^2$. Both powers of $q$ in the upper bound have [formal versions](bridge/README.md) with different constants.

The power $e_k$ is [sharp for cyclic coloring](paper/cyclic.tex) on real roots, and for global maximization of the product of within-bin Vandermonde moduli on distinct real roots. Angle balancing costs at most $C^k$ on the constructed examples. For two threads with arbitrary **real** roots, a [different construction](paper/gap.tex) always costs at most $Cq^{4/3}$. This also holds on a common ellipse with foci $-1,1$, and for roots with the same absolute imaginary part. Repeated halving gives $C^k q^{4(k-1)/3}$ on these classes for powers of two. The unrestricted sharp exponent remains open.

The [second companion paper](https://github.com/nazeeh111/open-physics/blob/fe2ec4e2dae8d4185a872a0c36c37fc229b54e84/problems/parallel-qsp/paper/endpoints.pdf) gives $O_{k,\epsilon}(D^{k-1+\epsilon})$ at fixed width. For two threads it gives a lower constant $3.68343057\ldots$ on the $\sqrt D$ scale and saves a fixed power below one for real roots. These estimates supersede the powers from the [nested cuts](paper/gap.tex) and the [local sampling argument](paper/thin.tex) as bounds on the real interval. Those methods also give a simultaneous estimate on other compact sets and a way to generate assignments in short intervals, respectively.

The [third companion paper](https://github.com/nazeeh111/open-physics/blob/63dd79dce1ae8645386202e8a32c1a692840fd06/problems/parallel-qsp/paper/quantitative.pdf) obtains $D^{k-1}(\log(10D))^{C_k}$ and a polynomial algorithm at fixed width. The [comparison of proofs](PRIOR.md) describes which steps are shared.

The [fourth companion paper](https://github.com/nazeeh111/open-physics/blob/f4c749eb9e2e0594d900d6fcb74c3d1b2c028f5b/problems/parallel-qsp/paper/energy.pdf) improves the two-thread bound under an angular density condition. It also solves the exact two-thread problem for even quartics in a Chebyshev polynomial.

The [fifth companion paper](https://github.com/nazeeh111/open-physics/blob/cf7e3e0b3efdd46913a59830af6fca9365db976b/problems/parallel-qsp/paper/stability.pdf) bounds the change in the two-thread cost under perturbations. Its approximation results include a two-thread upper bound of $C_\xi(1+\log(1/\delta))^{1+\xi}$ for every fixed $\xi>0$ at unchanged degree and error $\delta$. Our comparison keeps the width, degree cap and two error criteria as separate parameters.

**Earlier estimate for unrestricted roots and all widths.** A [finite version of the endpoint correction](paper/records.tex) gives

$$
 W(k,q)\le \left(q(\log(4q))^C\right)^{k-1}.
$$

The constant is absolute. The proof counts roots in distance rings around each endpoint. If several rings offer too few roots, the change required across them is bounded. The error budget for rounding grows with their distance in scale. This keeps the total loss per bin to $O(\log\log(4q))$ above the $\log q$ term. This also bounds the exponential base with $k$ growing first by $q^{1+o(1)}$ as $q$ grows. It gives a single deterministic polynomial-bit algorithm from indexed root approximations. Root finding, normalized coefficient output and comparison to an individual optimum are separate questions. The software uses smaller practical searches. The [later bound](saving/saving.pdf) uses pressure estimates over many distances to turn the logarithmic loss into a strict power saving. It gives an upper limit strictly below one for the two-slot exponent.

**Few locations.** With at most $r$ distinct complex sites, the [Hermite argument](paper/sparse.tex) gives the upper bound $D^{\gamma_k}\exp(Ckr^2\log(2kr))$, where $\gamma_k\le3k/8$. This improves the third companion's power $(k-1)/2$ when $k\ge4$. If both endpoints stay a fixed positive distance from every root, the upper power drops to $(k-1)/4$. The paper quantifies each endpoint separately. On the full unit circle, for analytic polynomial products without a pairing constraint, $(k-1)/4$ holds without endpoint conditions. For two bins the worst cost there has sharp order $D^{1/4}$ at every fixed $r\ge3$. Substitution of a cosine into the interval problem forces pairs of circular factors to stay together, so this exponent does not transfer back.

For arbitrary complex roots a separate [bound for sampled assignments](paper/ensemble.tex) depends on the distance to the nearest root along the interval. In particular if every root has distance at least $a$ from the interval, $0<a\le1$, then some partition has $K\le (C/a^2)^{k-1}$ independently of degree. The second companion gives the stronger fixed-width minimum bound $O_k(a^{1-k})$.

The paper also gives a self-contained construction using five harmonic moments. One real double zero or one conjugate pair is an object. The minimization partitions these objects among the slots. Phases and redistribution of the leading scale cannot lower the objective. The interval is continuous throughout.

- **Fixed $q$.** The [fractional allocation problem](paper/transport.tex) determines $\lim W(k,q)^{1/k}$. Quadratic factors admit exact matching. The Chebyshev input is strictly subextremal in this limit already at $q=2$. The [precision transition](paper/continuum.tex) interpolates between the Chebyshev base and the exact base.
- **Fixed $k$.** The [several-site calculation](paper/peaks.tex) determines the power of $q$ by a finite optimization for tuned repeated roots. It gives an upper exponent $h_k$ with up to four background sites, or almost every set of proportions at each fixed site count. A single background site with endpoint defects attains $h_k$. The unrestricted leading power remains open for $k>2$.
- **Any split.** A [separate construction](paper/rigid.tex) forces a loss of at least $D^c$ for every split of one degree-$D$ polynomial into two nonconstant factors. In particular a cap of $D-1$ can already be costly, however many slots are available.

With [at most four root locations](clusters/clusters.pdf) the unrestricted upper estimate can be replaced by $C^k(1+q)^{h_k}$. The locations can depend on the degree. With [at most $m$ exceptions to a strip](strip/penalty.tex) of half-width $1/\sqrt2$, put $r=\min(m,\lfloor k/2\rfloor)$. For $m\le Ak$ the restricted maximum is between $(2q)^{r(k-r)/k}$ and $C_A^k(1+q)^{r(k-r)/k}$. The strip calculation allows arbitrarily many locations. Both results include nonreal roots.

## Two solvers on the same roots

The [comparison](factor/compare/README.md) checks 34 examples using both proof formats. All 16 heat filters and four other published inputs returned the known optimal counts up to exchanging the two factors. The specialized solver was faster on these heat filters. A [criterion for one split by count](factor/compare/criterion.md) certifies six additional optima after a different first question. It also explains how a true optimum of $9/8$ can evade every proof of that form.

## Optimizing a particular input

The [factorizer](factor/README.md) accepts exact sites, repeated roots, coefficient inputs or existing study data. The reader checks the allocation and continuous norm bounds. A result may certify the best cost to within a tolerance while leaving the minimizing assignment undecided. Use the exact-choice check when that distinction matters. [Compare all 19 cases](factor/cases/comparison.csv).

With at most three distinct squared distances at full capacity, start with the [three-site solver](triangles/README.md). It takes a logarithmic number of sign tests in the degree cap in the worst case, with a constant independent of the width. A separate reader uses up to six row norms and the full norm. The same program admits spare capacity at up to two locations. Require `--exact` for proof of the chosen table. The default can certify a narrow log interval around a slightly more expensive table.

The [allocation algorithms](paper/countopt.tex) compare one partition with the best one for that same exact response. With fixed width and all but a bounded number of distinct sites a fixed positive distance from the interval, there is an efficient polynomial-time approximation scheme. A separate scheme is fully polynomial for fixed width, a bounded number of distinct interval sites and all remaining centers satisfying $|\Im z|\le\operatorname{dist}(\Re z,[-1,1])$. Each scheme controls relative error in the squared cost. The software implements selected practical searches and verifies their results separately.

For paired real exterior roots the worst cost has a closed form at all loads. At two saturated odd-degree slots, sorting is optimal when the slopes are sufficiently close. Just beyond the sorting range even the decision whether cost one is attainable is NP-complete. With variable width the unit decision is strongly NP-complete at every fixed cap $q\ge3$ on specified lists of rational exterior slopes, including paired lists for odd $q$. These are statements about classical allocation. They do not imply that estimating a trace requires exponential time.

## A Gaussian at near-best accuracy

Fix $\tau>0$. For $f(x)=\exp(-\tau x^2)$ let $E_m$ be the best uniform error through degree $2m$. Take $m=kq$ even and permit any error between $E_m$ and $E_m\exp(o(m))$. Minimize the raw squared multiplier $A$ over a single product of $k$ polynomial probabilities of degrees at most $2q$, or require global squares. Both optimizations obey the same [asymptotic law](paper/gausslaw.tex) for fixed $q$.

| Cap $q$ | $\log A$ as $m$ increases |
| --- | --- |
| 1 | $(8/\pi+o(1))\sqrt{\tau m}$ |
| 2 | $(\mathrm e/\pi-1/2)\tau+o(1)$ |
| 3 | $(2C_3+o(1))\sqrt{\tau m}$ with $0.0599<C_3<0.0601$ |
| 4 or higher | $o(1)$ |

The width changes with the cap. The lower bound allows the optimizer to redesign the polynomial. For each even cap of at least four the best polynomial itself eventually factors without increasing the multiplier above its norm. The [rational examples](counts/peak/study.csv) and [two larger ones](counts/peak/large.csv) certify optimal allocations for individual near-best polynomials at all four caps. For the degree-240 example the optimal scales are approximately 963.82727, 1.02136, 1.38070 and 1.00000.

For the **fixed best polynomial** with $6\mid m$, the [sorted cubic assignment](paper/cubic.tex) is eventually optimal for every fixed $\tau>0$. Its first interior maximum has a threshold $\tau_*\in(0.16057,0.16059)$. Below and at this threshold the two endpoints suffice for all sufficiently large $m$. Above it the endpoint lower bound is strictly smaller than the optimum, by a factor calculated to first order in $1/m$. The degree where the conclusion starts can depend on $\tau$.

For **variable approximants** with error at most $E_m\exp(L)$, $0\le L\le Bm$, the [cost formulas](paper/latitude.tex) identify different scales of improvement. At cap three an order-$\sqrt m$ increase in $L$ changes the optimal multiplier by a constant factor. At cap one the corresponding scale is $\sqrt m\log m$, and interval probabilities permit a larger gain than global squares. For odd $m$ the global square problem is feasible for large $m$ exactly at error allowances at least $E_{m-1}$. The interval problem is feasible at $E_m$.

When $\tau$ is fixed the [cubic transition law](paper/critical.tex) locates the first allowance at which a fixed multiplier bound above one can be met at $m=3k$. The log error ratio is $m(\tfrac12\log\log m+d_*+o(1))$ with $-0.402867<d_*<-0.402863$. The [rational certificate](counts/threshold.json) bounds the optimization constant. Alternatively keep the total degree and best accuracy and increase the number of cubic slots. The [width theorem](paper/width.tex) gives a sharp threshold near $1.066326\,m/3$ and a correction of order $m^{2/3}$ for each fixed multiplier bound above one. The [finite checks](counts/width/study.csv) give the least widths at a 1% multiplier margin for eight specific projections.

**How much width reaches the minimum possible multiplier?** At error $\eta$, testing zero gives $A\ge1-\eta$. Let $H\log(4H/(\mathrm e\tau))=\log(1/\eta)$, so the necessary scalar degree is asymptotic to $2H$. For global squares, [linear amplitudes](paper/free.tex) have growing cost even with no limit on the number of slots. With interval probabilities of degree two, the least width attaining $1-\eta$ is $c_\tau/\eta+O_\tau(1)$. The [higher-cap theorem](paper/floor.tex) gives these sharp orders for global squares.

| Local amplitude restriction | Least width at $A=1-\eta$ |
| --- | --- |
| Quadratic | Order $H^{3-(4/\pi)\arctan\sqrt2}$, about $H^{1.784}$ |
| Quadratic with even local probabilities | Order $H^2$ |
| Any fixed cap $q\ge3$ | Order $H$, asymptotic to $H/q$ at even $q\ge4$ |

The constructions use equal-weight quadrature. At cap two, the two roots in each amplitude can have different imaginary parts. The sharp exponent comes from the largest angle allowed by the common maximum at zero. Among global squares with free width, three is also the smallest cap attaining the leading optimum under the paper's degree times Hoeffding shot rule. The [20 cubic designs](counts/flat/study.csv) have separately verified uniform errors and exact minimum multipliers, with exclusions of lower caps in 11 cases.

The [24 fixed designs](counts/precision/study.csv) test changes to a single Chebyshev coefficient and interpolation with prescribed real roots. For an approximation to $\exp(-x^2)$ of degree 48 with uniform error at most $10^{-35}$, the optimal scale at cap one is about 8,004.44 with interval probabilities and 67,822.14 with global squares. The [strict price test](software/row_prices.py) verifies 12 unique optimal cubic partitions with an interior maximum in every bin. These are exact optimizations on given responses, before rounding any gates.

A separate [walk experiment](counts/large.csv) estimates $\operatorname{Tr}(\rho^2\exp(-\rho^2))$ with two copies per shot. At error $1/40$ and failure probability $1/20$, a [quartic probability](counts/budget.json) needs a sufficient 15,455 shots at four calls per shot. The [integer proof](software/gauss_budget.py) shows that **61,820 calls** minimizes total degree times this Hoeffding budget under a uniform scalar bias bound. It permits arbitrary local degree and uses one active slot. Tighter statistical methods, average query counts and other access models are outside this comparison.

## When local optimization stops too early

Let $1\le r<k$. Suppose every $r$ factors in an assignment share a maximum in modulus. The logarithm of its normalized cost is zero if $q<r$. For $q\ge r$ its worst possible value has [sharp order](paper/families.tex) $(kq/r^2)\log(2r)$. Even optimizing all but one bin at a time can miss an exponential improvement. For $q\ge4r^2\log(2q)$ the same order holds for the worst log ratio to the optimum among assignments admitting no improvement on any $r$ bins. This concerns a restriction on the moves in a search.

For two bins one can instead limit the number of exchanged roots. Alternating Chebyshev extrema obstruct all exchanges of size at most $m$ on examples of cost $\exp(\Omega(q/m))$ with optimum one. The [cycles study](cycles/study.csv) tests larger exchanges and gives separate continuous-domain bounds for all tested neighbors. A six-root input has a unique optimum reached by a three-way exchange even though every pairwise swap from the starting assignment raises the cost.

## Spare degree and accuracy

Replace $R$ by a single product $S$ and impose $|S-R|\le\epsilon$ or $|S-R|\le\epsilon R$ on the interval. Charge the actual $K$ of the new product, without renormalizing it. Write $\mathcal K$ for the worst infimum under the indicated rule.

For $q<D\le kq$, put $J=D/q$, $\Delta=kq-D$ and, for $0<\epsilon\le1/8$,

$$
 a=\log(1/\epsilon), \qquad B=a/k+\log(2+a/J).
$$

| Accuracy | Sharp order up to absolute factors |
| --- | --- |
| Exact | $\log \mathcal K \asymp J\log(2q)$ |
| Additive | $\log(1+\mathcal K)\asymp J\log(2+\min\{q,B\})$ |
| Relative | $\log(1+\mathcal K)\asymp J\log(2+\min\{q,B+D/\Delta\})$ |

Take $D/0=\infty$. For $D\le q$ the cost is $\sqrt{1-\epsilon}$ under either criterion, including exact equality at zero tolerance. The constants in the general laws can be large.

Relative error forces the orders of the real zeros on the interval. Spare degree can still help. The [two-site threshold](paper/threshold.tex) determines when a particular family reaches the absolute minimum, to within integer rounding. The [field-degree theorem](paper/fields.tex) quantifies the separate cost of writing exact coefficients. Implicit algebraic roots and rounded implementations carry different guarantees.

## Measuring a trace

[Martyn and coauthors](https://arxiv.org/abs/2409.19043) use a direct product to estimate $\operatorname{Tr}(\rho^k R(\rho))$. The scale for joint success is $K^2$. A bounded-shot argument gives a **sufficient** budget proportional to $K^4$ at fixed accuracy and confidence. It can be very loose.

At saturation, allowing signed sums of products of local probabilities on the interval has worst absolute weight of order $4^k$. Scoring all outcomes reduces the worst score bound to order $2^k$. These are uniform scalar requirements. The statements include small additive errors. A separate [readout analysis](paper/readout.tex) gives lower bounds when information is discarded.

For the [statistical round model](paper/rounds.tex), a round uses up to $k$ fresh copies, a local measurement with polynomial probabilities of degree at most $2q$ per slot, and a cyclic test per disjoint group. Decisions can depend on prior data. With arbitrary classical estimation, at fixed small error and fixed confidence the minimax number of rounds has order

$$
                     1+\frac{D^2}{kq^2}.
$$

At fixed $q$ the [count correction](paper/tail.tex) extends the polynomial law to very small errors. The [Taylor coefficient comparison](paper/jets.tex) determines the normalized cost to a factor $\exp(o(k))$ over all precisions. The [high precision base](paper/information.tex) can approach four. The [limiting curve](paper/barrier.tex) has a variational formula at intermediate precision. The leading constant at its [large-degree threshold](paper/slope.tex) remains open.

The bounds count ideal rounds with specified oracle access. State preparation, constructing a block encoding, general coherent protocols, device noise and the classical cost of fitting an unknown spectrum are outside that count. Changing $k$ can change the observable.

## Try a certified example

With [this input](results/edge-2-4/input.json) the polynomial is $((1+x)/2)^2((5x-1)/4)^{14}$. At $(k,q)=(2,4)$ the exact optimum is $K^2=25.62890625$. Install nothing for the following checks using CPython 3.12 from the directory of this file.

~~~sh
src=results/edge-2-4
python3 -BSO software/check.py "$src/input.json" "$src/exact.json"
python3 -BSO software/walk_check.py "$src/input.json" "$src/exact.json" "$src/exact.walk.json"
python3 -BSO software/relative_check.py relative/edge-2-5/input.json relative/edge-2-5/proof.json --dyadic
python3 -BSOu software/verify.py --quick
~~~

Under 1% **relative** error and the same input, the optimum squared cost is $5.967337889\ldots$ at cap five and $0.99$ at cap six. The [relative study](relative/costs.csv) distinguishes the norm product of the implemented filters from the external multiplier.

For an **additive** trace budget of $1/40$ and failure probability $1/20$, the [planner](planning/budgets.csv) compares three implementations at cap four. Its sufficient counts are 302,535 for the exact target with rounded gates, 35,630 for the perturbed product and 11,852 for scoring all outcomes. At spectrum $(2/3,1/3)$ the exact-target implementation has the lowest actual single-shot variance of these three. The planner ranks upper bounds.

| Evidence | Scope |
| --- | --- |
| [111 responses](results/costs.csv) and [63 ideal-state laws](results/states.csv) | Exact and perturbed partitions, two signed expansions, scored outcomes, controlled walks, entropy with a spectral promise and a weighted exponential trace |
| [Angle balancing](angular/grid.csv), [marked sites](angular/marked.csv) and [degree 64 per thread](angular/sine-64/compact.json) | 53 comparisons with 26 certified small optima, eight examples where the ordering matters and a two-thread example with [formally proved optimum](lean/Tradeoffs/SinSquare.lean) |
| [Gaussian accuracy](counts/precision/study.csv) | Two factor classes on 24 rational responses. Strict cubic prices separate every alternative row on the twelve projections and shifts. |
| [Counts](counts/trees/study.csv) and [paired exterior roots](counts/gaussian.csv) | Proofs for seven products by three search rules and five distinct-root Gaussian products. At cap 127, one split with 127 price tests covers more than $7.23\times10^{74}$ partitions. |
| [Cyclic exchanges](cycles/study.csv) | Eight examples including an exact search over all 15 pairings. Four strict improvements. Six certificates rule out improvement throughout the specified neighborhoods. |
| [Short groups](cells/study.csv) | Two-bin search by conditional averages on 16 responses. The retained choices attain all 12 optima flagged by the baseline. A thermal example reverses the grid ranking after continuous verification. The [larger test](cells/large/study.csv) uses three further responses with degree 32 per bin. |
| [Quadratic matching](matching/costs.csv) | Seven certificates, including the first strict Chebyshev improvement displayed in the paper |
| [Cubic and quartic optima](covers/costs.csv) and [counts](covers/ties.csv) | 24 certified optima, including a unique partition of 72 roots into 24 triples and a Taylor example with 568,142,920,800 tied partitions |
| [Relative error](relative/costs.csv) and [compressed example](relative/large.json) | Nine proved optima in 13 cases, plus a threshold test at multiplicity scale $6\cdot10^{11}$ |
| [Statistical trials](statistics/) | Simulated observations, deterministic arithmetic and confidence calculations under the stated ideal experiment |

The [software guide](software/README.md) explains how to run a new polynomial, resume a search, generate proofs and reject a numerical failure. For the standard suite and a fresh archive build run

~~~sh
python3 -BSOu software/verify.py --jobs 3
python3 -BSO paper/build.py
~~~

The second command needs pdfLaTeX, AMS classes, Latin Modern, TikZ and microtype. Add `--match` to require an identical PDF on the original TeX stack. The [verification record](AUDIT.md) separates arithmetic replay, formal proofs, internal proof review, and remaining work.
