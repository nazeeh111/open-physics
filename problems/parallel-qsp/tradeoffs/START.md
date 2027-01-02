# What does parallelism cost?

Imagine replacing one degree-12 amplitude by four degree-3 amplitudes. The four small circuits can run at once. The squared magnitude of each amplitude must fit between zero and one. If the four circuits peak at different inputs, they can succeed together very rarely.

Three numbers answer different questions.

* The **degree cap** $q$ limits the work on the busiest of the $k$ parallel slots.
* The **amplitude cost** $K$ is the product of the separate peak magnitudes before rescaling. For a normalized target it is at least one.
* The **multiplier** $A=K^2$ tells us how much to multiply the joint success probability by to recover the target value at the same input. For a target with maximum one, the largest joint success probability is $1/A$.

The direct product can be expensive even after the best allocation of work. A different way of using the measurement outcomes can change that conclusion.

This guide is for choosing a design and reading its certificate. The [short proof](PROOF.md) answers the order question. The [paper](paper/tradeoffs.pdf) gives the sharper bounds and their proofs. The [software guide](software/README.md) gives commands for general inputs.

For a visual reading path use [the seven-page guide](guide/guide.pdf). Page 1 shows how two different arrangements change the peaks. Page 2 gives the example below. Pages 5–7 connect filter design to a shot budget.

The [short results page](RESULTS.md) separates exact products, relaxed models and measurement bounds. For a new root list, [try the selector](alignment/algorithm/README.md). It checks whether an exact method applies before comparing continuous cost intervals.

For example, take eleven roots at $1/88$ and one at $-1$. Every division into four cubic factors has an amplitude cost of $(89/87)^9$, about 1.227. The three packets without the exceptional root peak at $-1$. The packet with the exceptional root and the full polynomial peak at $+1$. The [worked certificate](alignment/README.md) checks both the identity and the interval maxima.

## A calculation you can check by hand

Take $B=6^{1/5}$, $a=(B-1)/(B+1)$ and $P(x)=(1+x)^2(x-a)^{10}$. The response is $R(x)=P(x)^2/P(1)^2$. Its maximum on $[-1,1]$ is one. There are two copies of the root $-1$ and ten of $a$ to allocate among the amplitudes.

In a group containing only $a$, the amplitude grows by a factor $B$ per root when we move from $1$ to $-1$. At most two groups can receive a copy of $-1$. With four groups of degree three, those two groups can take at most four copies of $a$. That leaves at least six unprotected copies. Giving each special group two ordinary roots attains the bound, since $(1+x)(x-a)^2$ peaks in absolute value at $1$. The other two groups each take three copies of $a$.

![Four slots receive three roots each at cap three. Two can take five roots each at cap five.](allocation.svg)

| Available slots | Maximum amplitude degree | Degrees actually used | Minimum amplitude cost $K$ | Multiplier $A=K^2$ |
| ---: | ---: | --- | ---: | ---: |
| 2 | 6 | 6, 6 | 1 | 1 |
| 4 | 3 | 3, 3, 3, 3 | $6^{6/5}$ | $6^{12/5}\approx73.7$ |
| 4 | 5 | 5, 5, 1, 1 | $6^{2/5}$ | $6^{4/5}\approx4.19$ |
| 12 | 1 | Twelve ones | 36 | 1,296 |

You can verify the stated peaks with one derivative. Put $t=(1+x)/2$ and $z=|(1+B)t-B|$. A factor containing one copy of $-1$ and five copies of $a$ has magnitude $tz^5$ relative to its value at $x=1$. Where $(1+B)t\ge B$ it is at most one. On the other part the maximum occurs at $t=B/(6(1+B))$ and equals $B(5/6)^5/(1+B)<1$. The same peak bound holds with fewer copies of $a$, since $z^j\le\max(1,z^5)$ for $0\le j\le5$. Squaring the five-copy bound verifies the normalization of $P$.

This is [page 2 of the paper](paper/tradeoffs.pdf#page=2). The same target can be cheap, expensive, or cheap again depending on the local degree cap. The table concerns a fixed scalar response. For a quantity such as $\operatorname{Tr}(\rho^k R(\rho))$, changing $k$ can also change the question.

## Try the same measurement with a better split

Consider a density matrix with eigenvalues $\lambda_i$. A Gaussian window emphasizes eigenvalues close to $1/4$. The quantity of interest is

$$
       \sum_i \lambda_i^2 \exp\big(-8.6371(\lambda_i-1/4)^2\big).
$$

The [example](factor/POLISH.md#a-windowed-purity-measurement) uses a fixed polynomial and two simultaneous slots of degree 128. It pairs roots reflected about $1/4$. Splitting each pair across the slots makes the two factors peak at different places. Giving each pair to just one slot makes every pair peak at the center. Both slots have the same peak, so the cost is one, the smallest possible.

The table gives sufficient ideal trials at absolute error $1/40$ and failure probability $1/20$. Each trial uses two copies. Read across a row to see the effect of changing the split. Read down a column to see the effect of changing how the approximation error is bounded.

| Error allowance used in the calculation | Cyclic assignment | Keep pairs together |
|---|---:|---:|
| Elementary uniform bound | 33,586,502,000 | 17,363 |
| Sharp uniform response bound | 24,441,788,080 | 12,635 |
| Worst trace error over spectra | 23,770,005,988 | 12,288 |
| Worst trace error after a constant correction | 23,295,693,151 | 12,043 |

The [trace calculation](factor/purity/README.md) uses nonnegative eigenvalues summing to one. The largest positive error occurs with a largest eigenvalue near 0.807744 and three equal smaller ones. The most negative error occurs with two pairs of eigenvalues around $1/4$. This asymmetry makes a fixed correction useful. **Only for the last row**, add $0.00024819631672036$ to the final measurement average and use reserve $0.00024819695722520$. The allocation verifier accepts a reserve as input. The [interval proof](factor/purity/check.py) establishes it for this polynomial.

These are sufficient independent-trial counts from a range inequality. They do not assert a minimum degree, a minimum measurement count or a gate cost. A better estimator or a different polynomial may give smaller numbers.

## What is proved for all inputs?

Let $k\ge2$ and $q\ge1$ be integers. Take a polynomial $R$ of degree $2D$ that is nonnegative for every real input and has maximum one on $[-1,1]$. Choose $k$ complex polynomials $F_j$ of degree at most $q$. Their squared magnitudes must multiply to $R$ for every real input. The total number of linear factors to allocate is $D$. Each conjugate pair of nonreal zeros supplies one, and each double real zero supplies one. Count repetitions.

Why does a choice of roots suffice? A root $u+iv$ contributes $(x-u)^2+v^2$ to the squared magnitude. The same is true of $u-iv$. Matching zeros and the overall scale therefore reduces the problem to grouping the roots. For each grouping, take the largest $|F_j(x)|$ over the whole interval separately for every slot and multiply the results.

At full capacity $D=kq$, let $W(k,q)$ be the largest possible cost after choosing the best factors for each input, with “largest” interpreted as a supremum. The answer to the order question is **yes**.

$$
(2q)^{\lfloor k^2/4\rfloor/k}\le W(k,q)
\le (Cq^{1-a})^{k-1}.
$$

Here $a>0$ and $C$ are absolute constants. The notation $\lfloor t\rfloor$ means rounding $t$ down to an integer, and $\log$ is the natural logarithm. In words, the two bounds put the logarithm of $W$ between two constant multiples of $k\log(2q)$. This is the meaning of $(2q)^{\Theta(k)}$. For fixed $k$ the growth is at most polynomial in $q$. For fixed $q$ it is exponential in $k$. The starting note and the [earlier work](PRIOR.md) already contain the order result. The [power saving](saving/saving.pdf) improves an earlier $q$ times a power of its logarithm per split, even when both $k$ and $q$ grow. The [subsequent two-slot result](../paper/circles.pdf) gives $W(2,q)=q^{1/2+o(1)}$ for arbitrary complex roots. A uniform constant times $\sqrt q$ remains open. For $k>2$ the general power is unknown. Use a certificate on your input to get an actual multiplier.

| If the design allows… | What happens in the worst case |
| --- | --- |
| Enough degree for one slot to do all the work | $K=1$ for exact normalized targets. |
| Spare capacity with $q<D\le kq$ | The exact log cost has order $(D/q)\log(2q)$. |
| Fixed small uniform additive error at full capacity | The worst cost grows exponentially in $k$ with no growing base in $q$. |
| Fixed small relative error at full capacity | The original order persists. Relative accuracy at a real zero forces the same order of vanishing. |
| Mixing products of interval probabilities with signed weights | The worst total absolute weight has order $4^k$ at full capacity. |
| Scoring all observed outcomes | The worst score bound has order $2^k$ in the paper's model at full capacity. |

The [formal proof](bridge/README.md) covers the balanced order with explicit, weaker upper bounds. The [verification record](AUDIT.md) distinguishes formal proofs, paper arguments, numerical searches and exact finite certificates.

### Three ways to change the problem

1. **Keep the same degree and allow an additive error.** With error $\delta\le1/4$, one can preserve global nonnegativity, degree and norm one. The [uniform approximation bound](scales/scales.pdf) replaces $q$ in the upper estimate by $1+(1+\log(1/\delta))/k$ up to an absolute constant. This works even if the input degree is far larger than the required precision would suggest.
2. **Use only linear factors.** Allow the norm of the output to change and take $q=1$. The [exact solution](linear/linear.pdf) for the worst input $T_k^2$ raises its valleys by $\delta$ and lowers its peaks by $\delta$ for $0\le\delta<1/2$. At error $1/2$ a constant suffices.
3. **Insist on the same factor in two slots.** For almost coincident pairs off the interval, a [shared polynomial](weight/weight.pdf) can force a growing normalization loss. There are examples where freely reassigning its roots gives cost exactly one. Keeping a block intact is an additional design constraint.

## One quartic with four answers

For $(2x^2-1)^2$ the direct multiplier is $K^2$. A sum of normalized products uses total absolute weight instead. Each slot holds one squared affine polynomial. How far can we lower this weight if we tolerate the same uniform error in every comparison?

[![The four weights at error one quarter are 19.269, 16.833, 4.750 and 3.493.](comparison/quartic.svg)](comparison/README.md)

The first three rows can all return exactly the same approximating polynomial. In the fourth, admitting a term of degree six lets the response change inside the error band. The [formulas and short proof](comparison/README.md) show that each improvement is strict throughout $0<\delta<1/2$. A smaller weight can reduce a sufficient sampling budget. An extra slot may require another copy per trial.

## When is the power sharp?

Suppose two slots each receive half the roots of an amplitude of even degree $n$. Two root locations already force a cost on the scale of $\sqrt n$. Can a long list force a higher power?

**The answer is no for arbitrary complex roots.** The [winding argument](../paper/circles.pdf) proves this in full generality. The [angular theorem](../paper/angles.pdf) gives the sharp power for roots inside the interval and in a thin angular band. The [real-zero theorem](realroots/realroots.pdf) covers any number of locations, with repetitions, even outside the interval. For every $\epsilon>0$ the worst cost is at most $n^{1/2+\epsilon}$ once $n$ is sufficiently large. A multiplier $K^2$ in the direct experiment thus has upper power one. A trial prescription proportional to $K^4$ has upper power two. A different estimator can have a different cost.

A power does not determine the constant. The next three rows ask for the worst case at each limit on the number of distinct locations. They even allow complex roots.

| Distinct locations allowed | Limit of the worst $K/\sqrt n$ | An example |
|---|---:|---|
| At most two | 2.679971 | One root near an endpoint |
| At most three | 2.679971 | Three separated real locations |
| At most four | 3.683431 | Two roots near the left end, one near the right and a repeated root in the middle |

The numbers are rounded. The [four-location paper](leading/README.md) gives more than an asymptotic formula. For every sufficiently large even degree, a real cubic and a repeated linear factor attain the exact worst cost. No explicit starting degree is known. At $n=106$ a certified example exceeds $3.8727\sqrt n$, so using the leading term as a finite upper bound would fail.

**For many slots there is a different sharp case.** Fix $R\in(0,0.1]$ and $\delta\in(0,1]$. Ignore all roots at least $R$ from the interval for the purpose of this test. For every remaining root $a+ib$, check

$$
 |a|\ge1,\qquad |b|\le(1-\delta)(|a|-1).
$$

The [exterior-sector theorem](exterior/README.md) then gives the sharp worst power $h_k=\lfloor k^2/4\rfloor/k$ of $q$ at each fixed width $k$. If $k$ and $q$ grow together, the ratio of the worst log cost to $k\log q$ tends to $1/4$ at any relative rate. The theorem allows degree $kq+j$ with $0\le j<k$ and sizes $q$ and $q+1$. Requiring all those sizes is stronger than just setting a common cap when $j>0$.

### More than two real factors

The fixed-width bounds for real roots have different powers from the joint limit. For example, when the number of factors is three the current lower and upper powers of the total degree are $2/3$ and $5/6$. At four they are $1$ and $9/8$. The [proof and checker](manyreal/README.md) give the formula for every width and a five-factor example with 20,028,399 count allocations before reuse. Its optimum is about 2.132026.

### A case where sorting is enough

The [sorting theorem](distance/README.md#several-markers-near-one-endpoint) checks a precise range of positions for a few roots close to the left end and bounds on every other root. In one example, eleven ordinary roots share the same ratio $9/7$ of endpoint distances, and two roots close to the left end can suppress that larger value. Three slots of cap six force one ordinary root to remain outside those two slots. The least cost is $9/7$. Raise the cap to seven and the cost falls to one. The paper gives counterexamples outside the assumptions.

## When do the powers agree?

The [complex-root paper](frontier/frontier.pdf#page=3) starts from the cost of splitting all the way down to degree one. Divide each linear factor by its larger endpoint modulus. These normalized factors all have norm one. If their product has norm $e^{-L}$, the **individual loss** is $L$. A large value means the factors did poorly together.

In the twelve-root example above, ten copies of one root prefer the left end and two prefer the right. The individual loss is $\log 36$. With four slots the optimum is $6^{6/5}$. The loss test helps identify a family of inputs as the degree grows. It cannot replace a certificate for a particular degree.

For a sequence with $1+L/k=q^{o(1)}$, the sharp worst power at each fixed width is $\lfloor k^2/4\rfloor/k$. The condition allows, for example, a constant times $\log q$ per slot. If both width and degree grow, the sharp coefficient of $k\log q$ is $1/4$ under this restriction. For unrestricted inputs the [current interval](frontier/frontier.pdf#page=40) is $[1/4,1/3]$. [All real roots](radial/radial.pdf) allow a strict improvement over $1/3$. Its size is unknown.

In the direct trace estimator the sufficient trial formula contains the **fourth power** of the norm cost. Thus the joint upper coefficient $1/3$ becomes $4/3$ in the exponent of that prescription. The corresponding coefficient under the small-loss assumption is one. These statements track a sufficient range estimate. They do not give necessary shot counts.

## When does a lower certificate tell the whole story?

Suppose someone proposes a split into a cubic and a quartic. To check that every split costs at least that much, could we ask one yes-or-no question about the roots of the cubic? Choose a group and ask whether its count in the cubic exceeds a threshold. For each answer we are allowed to evaluate the factors at one pair of points.

The [opening example](quota/quota.pdf#page=2) uses exactly this test. One question covers all 35 labelled choices and proves the minimum $9/4$. More generally, write $\Lambda$ for the best bound of this form and $K_*$ for the actual minimum. They can differ.

| Input | Best one-question proof $\Lambda$ | Best split $K_*$ |
| --- | ---: | ---: |
| [Six roots, including both endpoints](quota/software/fast/cases/window.json) | $\sqrt{27/4}$ | $\sqrt{27/4}$ |
| [Five sites with a change of order](quota/software/algebra/README.md) | 1.057685 | 1.311813 |
| [Three sites, 96 occurrences](quota/software/fast/cases/three-site.json) | 1 | 2.690497 |

The decimals are rounded. In the last row the method cannot prove any loss. More questions fix that problem. The [decision-tree theorem](quota/treelean/README.md) gives the exact number of leaves and questions on this three-site family.

For balanced degrees the [continuous solvers](quota/README.md) cover even the points between samples. At arbitrary prescribed degrees, real roots still give a polynomial-time problem. With just two allowed imaginary parts it can be NP-complete to decide whether $\Lambda>1$. This statement is specific to one-question certificates.

## When can a very large degree be inexpensive?

Write $U=\sum_z (1+|z|)^{-2}$, one term for each amplitude root. A root at distance 999 from the origin contributes one millionth. At $D=kq$, the worst log cost with $U\le u$ has order $k\log(1+\sqrt{u/k})$ for $0<u\le D$. A [sorting algorithm](compression/README.md) attains the sharp leading constant when $u/k$ tends to zero. It can still miss the best split for a given list.

The [large example](compression/cases/large.json) has 12 trillion occurrences at two locations. The exact optimum uses twelve factors of degree one trillion. Its $K^4$ multiplier rounds to 1.0869. This is a small penalty in the sufficient trial count. It leaves the high degree, and hence the depth of the direct construction, untouched.

## Which roots matter?

**A root a thousand units away.** If $t$ is any root, count it with weight $1/(1+|t|)^2$. Add one to the sum and call it $M$. With a million roots of modulus 1,000, $M$ is still below two. For [two real-root factors](effective/README.md) the sharp worst power of $M$ is one half. The [complex-root bound](compression/README.md) gives $K_2\le C M^{1-c}$ for absolute $C,c>0$. A few exceptional roots can make the square-root scale necessary.

**Roots at regular intervals.** With $n=64$, put one real root at the middle of each of 64 equal subintervals. A [two-exchange split](quantiles/README.md) cuts the norm ratio from 16.737049 to 1.210205. More generally, if the counts in all intervals match a Jacobi-type density up to the stated multiplicative bounds and an additive error of order $k$, the cost per factor stays bounded. The optional search can use the roots alone. Its full computation can be expensive.

**Equal projections, different heights.** Put eight roots in the [band example](curves/README.md). There are 35 unordered balanced splits. The best cost is about 3.541. Now add the same nonnegative function to each squared distance. The function can vary with position. Measure the ratio again, with the new full norm in the denominator. The same split keeps the ratio below 4.029 for every bounded function, even if no ceiling is prescribed. This changes the geometry of the norm test. It need not preserve a quantum response. The [displaced-root estimate](displaced/README.md) allows further height patterns under a local count condition.

**Why independent real replacements can mislead.** In a [degree-20 example](transport/README.md) every original assignment has cost one. At one phase of a simultaneous real replacement, two labels must be separated with probability at least 26.31 percent. Each separated assignment costs more than 103. Minimizing the cost of each real instance without those probability constraints cannot justify the comparison.

## Does root geometry help?

Yes. The number and location of the roots both matter.

* **Count distinct locations.** At most [four distinct roots](clusters/clusters.pdf) of the amplitude, counted once per location, give the sharp exponent $\lfloor k^2/4\rfloor/k$ at fixed $k$. For three sites the [solver](rates/README.md) can compare two ways of assigning them. For $x^{44}(1-x^2)^2$, restarting the allocation of the exceptional roots at the first slot reduces $K^2$ from about 244 million to 19.20. On another supplied example the reverse choice wins.
* **Check horizontal position.** If every complex root has real part between $-1/\sqrt2$ and $1/\sqrt2$, every factor has a maximum at one of the two endpoints. The [strip solver](strip/README.md) then checks exact rational costs for rational root coordinates, even when every root is different. With eight slots, allowing one root outside this strip raises the sharp power of $q$ from zero to $7/8$. Four exceptions already give power two. [Figure 1](strip/strip.pdf#page=2) shows all the intermediate powers.

The same exponent can hide large differences on an individual input. In [one four-site example](clusters/README.md) a cyclic split of 300 million roots costs roughly $3.20\times10^{13}$. A different split costs about $18.02444$, and the verifier proves that no split at those degrees can improve it. The solver compares the cost of assigning one more copy of a root to each factor.

Another way to summarize the roots is to expand the logarithm of the magnitude on the interval in cosines. At four locations six suitably scaled coefficients give [a polynomial bound](moments/moments.pdf) at fixed width. With five, the cost can grow exponentially in their size. The [five-coefficient proof](pressure/pressure.pdf) shows that it grows no faster. These results use balanced degrees.

For a different question about changing a factor's degree, the [seven-root calculation](shifts/README.md) compares adding one root with removing one and adding two. It controls the variation of the ratio between old and new magnitudes. This can matter in a rounding proof even if another assignment is much cheaper.

## How can six norms decide among 149 tables?

Take eight copies each of $-1/4$ and $3/2+i/\sqrt5$, and four copies of $-3/2$. There are 149 ways to distribute these roots among five factors of degree four, ignoring factor order. An optimum uses only three different rows.

| First root | Second root | Third root | Slots using this row |
| ---: | ---: | ---: | ---: |
| 1 | 2 | 1 | 3 |
| 2 | 1 | 1 | 1 |
| 3 | 1 | 0 | 1 |

For each pair, replace one row by the third and give the other row the remaining roots. All three changes increase the log cost. The original rows make a triangle of area one half on the count grid. That fact and convexity turn the three checks into a proof against every other table. [Figure 1](triangles/triangles.pdf#page=2) shows the six points. [Reproduce it](triangles/README.md) with a second calculation that enumerates all 149 tables.

A single unused place can force four rows, even with three roots. In the worst case at a given degree cap, a fourth root location can also change the exponent. For a slot holding $14/15$ of the amplitude degree up to integer rounding, the three-location exponent is $1/15$ and the four-location exponent is $4/31$. The [two curves](caps/caps.pdf#page=2) show how the maximizing integer changes as the cap moves.

## What do we gain by keeping the sign?

Take sixty roots at zero, two at $-1$ and two at $1$. Use four slots of degree sixteen. Write $p=(15/16)^{15}/16$. The target is $\operatorname{Tr}f(\rho)$ with $f(x)=x^{124}(1-x^2)^4/p^4$. Each trial consumes four copies. The local filters, when used, assume access to the signal encoding.

A separate placement puts one endpoint in each slot. A paired placement puts opposite endpoints together. A cycle test gives a sign. The controller can keep that sign even when a local filter fails.

| What is observed | Allowed placement | Necessary in worst expected trials | Sufficient fixed trials |
|---|---|---:|---:|
| Success and sign on success | Separate | 9,147,605,078,190 | 52,383,689,825,805 |
| Success and sign on success | Any | 197,731 | 1,188,015 |
| Every sign, ignoring success | Either | 315,394 | 1,980,937 |

These are [proved bounds](readout/readout.pdf) at absolute error $0.01$ and failure probability $0.05$. Compare the first lower bound with the last upper bound. Even an adaptive stopping rule with only successful signs needs more than 4.6 million times the trials of one sign-only estimator when the endpoints must be separate. The sign-only estimator can omit the local filters. [Check a histogram](readout/README.md). Neither column predicts gate counts.

In the [success-only model](bits/bits.pdf) the sign is never observed. At width and cap two, two qubit spectra give exactly the same success probability $9/4096$ for the separate assignment. Their target values differ by more than $0.18$. Repeating this one experiment cannot resolve the ambiguity. Switching to the paired assignment distinguishes those two states.

## If only copies of the state are available

Consider the same degree-132 window from the trial comparison. Replace the signal circuit by a joint measurement on independent copies of the state. Keep the tolerance at 0.01 and the confidence at 95%. The table counts copies only.

| Measurement and score | Copies in one block | Blocks | Copies sufficient |
| --- | ---: | ---: | ---: |
| [Unbiased bounded score and averaging](blocks/README.md) | 260 | 112,098 | 29,145,480 |
| [Variance bound and nonlinear aggregation](blocks/README.md) | 1,200 | 2,829 | 3,394,800 |
| [One partition, using its longest row](copies/README.md) | 1,693,300 | 1 | 1,693,300 |

The first row optimizes a specific range bound. Allowing biased scores and changing the measurement size improves what can be guaranteed. The [lower certificate](copies/lean/README.md) applies to every joint measurement on copies. No single procedure works for all 17 diagonal qubit states in the test with 1,692,800 copies or fewer. The final row therefore leaves only 500 possible integers for the minimum. A procedure with an extra oracle for the state lies outside this model. Processing a block coherently may require considerable memory and circuit depth.

## Where does the signal go at degree eight?

With two slots of degree two, a degree-eight response has four root objects. There are only three ways to group them into pairs. Taking the cheapest grouping for each input, then the worst input, gives exactly $W(2,2)=6.639239662064\ldots$. The extremizer has three copies of one root and one of another. All three groupings cost the same. The [17-page paper](quadratic/two.pdf) shows why no real or complex list can do worse. [Figure 1](quadratic/two.pdf#page=2) shows where the signal goes.

At a maximum of that normalized response, the two scaled circuits succeed together only about **2.27%** of the time. A small uniform adjustment can help. Adding a constant works well for this exact maximizer, but can make a nearby target more expensive. The [small factorizer](quadratic/README.md) tries both directions from the proof as well as the constant lift, always keeping the exact assignment available.

## How should I read a measurement estimate?

A shot is one independent run. If each run returns a number between $-A$ and $A$ with the desired mean, a standard sufficient count for statistical error $e$ and failure probability $\delta$ is

$$
N=\left\lceil 2 A^2\log(2/\delta)/e^2 \right\rceil .
$$

This count makes the probability of missing the mean by more than $e$ at most $\delta$. At the same accuracy and confidence, the unrounded count scales as $A^2=K^4$. The degree-eight example above has $A\approx44.08$, so the sufficient count is about 1,943 times the range-one count. Add approximation and gate errors separately. At the input where $R=1$, the rescaled scalar joint-success indicator has variance $A-1$. The count above uses only the range and can be conservative. The [planner](planning/budgets.csv) illustrates this on a fixed input.

### What if the experiment records less information?

Consider estimating the trace $\operatorname{Tr}(\rho^k R(\rho))$, a weighted sum of the values of $R$ on the eigenvalues of a density matrix $\rho$. Each round of a direct experiment uses the exact factors, one slot per copy. A cyclic test also produces a sign, either $+1$ or $-1$.

Return to the **degree-24 response in the opening calculation**. It belongs to the family of normalized squares of $(1+x)^r(x-a)^{D-r}$, where $t=D/r$, $B=t^{1/(t-1)}$ and $a=(B-1)/(B+1)$. Here $k\le D\le kq$, $1\le r\le k$ and $t\ge2$. The opening case has $D=12$ and $r=2$. The separate degree-eight maximizer has both zeros strictly inside the interval and falls outside this family.

Suppose we keep only the bit telling us whether all slots succeeded, and the sign only when they did. For this family, [Theorem 22.1](paper/tradeoffs.pdf#page=129) gives matching upper and lower bounds up to universal factors. The number of rounds needed in the worst case over states has order

$$
\frac{A_*}{e^2}\log(1/\delta),
$$

where $A_*$ is the smallest possible multiplier on that input. It equals $B^{2\max(0,D-rq)}$. Here $0<e\le1/48$ and $0<\delta\le1/16$. Even changing the exact split in response to earlier data cannot beat that order with this restricted record. This example shows why squaring $A_*$ for a range guarantee can be conservative.

If we keep the sign on failures too, there is a different way to estimate the trace when $k$ is large. For $D=kq$ and $k\ge C\log(q/e)$, [Theorem 22.3](paper/tradeoffs.pdf#page=131) gives order $kq^2 e^{-2}\log(1/\delta)$ in the worst case over targets and states. The constant $C$ must be sufficiently large. This comparison holds with the same restrictions on the experiment.

[Section 23](paper/tradeoffs.pdf#page=133) allows individual local outcomes and cyclic tests on disjoint groups. Each round can use up to $k$ fresh copies and each local measurement has probabilities of degree at most $2q$. For fixed $0<e\le 1/48$ and $0<\delta\le1/16$, the optimal worst-case number of rounds in that model has order $1+(D/q)^2/k$. This statement does not bound arbitrary coherent algorithms. None of the numerical examples is a hardware measurement.

## A case where three extra slots help

For one degree-240 approximation to $\exp(-x^2/16)$, the cap is three throughout. The polynomial stays fixed. All bounds refer to the continuous interval.

| Slots | Every assignment costs at least | Verified assignment costs at most |
| ---: | ---: | ---: |
| 40 | 1.380696 | 1.380697 |
| 41 | 1.201571 | 1.201692 |
| 42 | 1.061755 | 1.063272 |
| 43 | 0.999999 | 1.000381 |

So **43 is the least width with multiplier at most 1.01**. A smaller width could always be padded with constant slots. The [data](counts/width/study.csv) contain seven more width thresholds. For the best scalar Gaussian polynomial at large even degree, the extra fraction at the transition is about 6.63%. Integer effects and finite-degree errors matter.

If the filter itself may change, the story changes too. Write $2H$ for the approximate minimum scalar degree at a given small error $\eta$. For a Gaussian the lowest possible multiplier is $1-\eta$, by testing the origin. To attain that value with squared moduli of quadratic amplitudes, the least width grows as $H^{3-(4/\pi)\arctan\sqrt2}$ up to constant factors. Requiring each local probability to be even raises the power from about 1.784 to 2. With cubic amplitudes the least width has order $H$. These are large-degree results for fixed Gaussian parameter. The existence proofs alone do not give a fast optimizer.

## Run two examples

Use Python 3.12 in this directory. The commands below require only the standard library.

~~~sh
case_dir=results/edge-2-4
python3 -BSO software/check.py "$case_dir/input.json" "$case_dir/exact.json"
out=$(mktemp -d)
python3 -BSO software/flat_combine.py solve "$out/filter.json" --slots 8 --tau 1 --error 1e-27
python3 -BSO software/flat_combine.py verify "$out/filter.json" --slots 8 --tau 1 --error 1e-27
~~~

The first command checks a degree-16 target and proves its chosen assignment optimal. The program prints a narrow interval around the multiplier. Its exact value is $A=(3/2)^8=25.62890625$. Here is a way to check that value.

The input equals the square of $(1+x)((5x-1)/4)^7/2$. To verify the identity one can evaluate the [supplied coefficients](results/edge-2-4/input.json) and this square at the 17 distinct points $j/8$ for integers $-8\le j\le8$. The unsquared polynomial has maximum magnitude one at $1$. Its only interior critical point apart from its repeated zero is $-17/20$, where its magnitude is $(3/40)(21/16)^7<1$. Every allocation to two groups of four places the root $-1$ with three copies of $1/5$. Replacing the seventh power by a third in that formula gives this group's amplitude, again of norm one. Its other interior critical point is $-7/10$, where the magnitude is $(3/20)(9/8)^3<1$. The remaining four identical factors have product norm $(3/2)^4$. Square this to obtain $A$.

The next two commands build and independently check a Gaussian filter. Eight cubic amplitudes attain $1-10^{-27}$. Eight quadratic amplitudes cannot meet that tolerance at any multiplier. The verifier checks a certificate for the requested target, so changing the input requires a fresh check.

For other inputs start with the [factorizer](software/README.md). Look for a rigorous lower bound or an exhaustive proof before calling any proposed assignment optimal. The [full replay](REPRODUCE.md) also checks negative tests and printed tables.
