# How much initial entanglement does quantum charging need?

[Five-page illustrated guide](paper/guide.pdf) · [Research manuscript](paper/initial.pdf) · [Interactive cost curve](power.html) · [Audit of the supplied note](AUDIT.md) · [LaTeX](paper/initial.tex) · [Source and certificates](paper/arxiv/initial.tar.gz) · [Lean proof](lean/README.md)

**The answer depends on the drive, the target and the time allowed.** In Mathew’s matching model, retaining a fixed share of maximum power requires an initial entanglement budget linear in the number of driven edges. Matching the commuting benchmark takes only a square-root budget. With a different static drive, even the largest possible order of power can be reached from a product start if the transfer time is included.

Only entanglement **between the battery and its auxiliary at the start** counts. Entanglement inside either side is free. The battery begins in its ground space, which can be degenerate. The charger alone generates the motion. Charging time starts when the drive turns on. The cost of preparing the battery or the auxiliary internally, useful work on discharge and how entangled individual cells become during charging are separate questions.

## Mathew’s question

**An uncorrelated start cannot recover the matching drive’s full enhancement for any $m\ge3$.** Shared classical randomness does no better. The result allows entanglement to develop during charging.

In [Mathew’s original units](https://arxiv.org/pdf/2609.06104v1#page=9), $m$ edges are driven on a graph with $2m$ vertices and $N=m(2m-1)$ battery spins. Write $w$ for the fraction of the optimal joint peak. The instantaneous power starts at zero and obeys

$$
P(t)=2\sqrt2\,m w\sin(2\sqrt m\,t).
$$

| Ground start or benchmark | Peak power | Share of the joint peak |
| --- | ---: | ---: |
| Best product or separable state | $4\sqrt2-(2\sqrt2/m)\mathbf1_{\{m\ {\rm odd}\}}$ | $(2m-\mathbf1_{\{m\ {\rm odd}\}})/m^2$ |
| Best commuting battery, same load and drive | $4\sqrt m$ | $\sqrt{2/m}$ |
| Optimal joint input | $2\sqrt2\,m$ | $1$ |

For $m=2$, all three peaks coincide. The one-edge case outside the note’s range also admits full charging by a product. Rescaling the two battery Hamiltonians separately to equal operator norm changes the ratio to the commuting battery from $\sqrt{m/2}\,w$ to $mw$. These comparisons have different site loads. Appendix A also treats coherent inputs and a specified thermal battery marginal.

The [question on page 5](https://arxiv.org/pdf/2609.06104v1#page=5) and both earlier endpoints are credited in the paper. The EDGE drafts give the [separable optimum](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/quantum-battery-separable-initialization/paper.en.md) and [perfect charging cost, near-perfect witness and intermediate bounds](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/optimal-charging-entanglement/paper.en.md). The [audit](AUDIT.md) identifies exactly what the supplied draft proves. The attainable minimum at every intermediate fraction requires more than a bound on each sign sector separately.

## An exact price for every target

Here $E_R$ is relative entropy of entanglement, the smallest relative entropy distance to a separable state. We report it in bits. It agrees with the entropy of either side for a pure state. For mixed states it can be lower than the cost of preparing the state.

Let $n=\lfloor m/2\rfloor$. Toss $n$ fair coins and let $J$ count tails. Form a number $X=(1-4J/m)^2$. Then for **both parities** the minimum $E_R$ needed to reach at least $w$ is

$$
\boxed{\displaystyle
\frac1{\ln2}\sup_{\lambda\ge0}
  \left[\lambda w-\ln\!\left(2^{-n}\sum_{j=0}^n
    \binom nj e^{\lambda(1-4j/m)^2}\right)\right].}
$$

The optimal uncorrelated input makes neighboring sign measurements agree in pairs. The fair coins give the resulting distribution of the square. To increase power, give high values of $X$ more probability, multiplying the fair probabilities by $e^{\lambda X}$ and renormalizing. The matching construction realizes that law by weighting the joint sign projections of the paired product. The converse shows that no other separable comparison improves the price. Sections 2–3 and Appendix B give the proof, including the unpaired sign at odd sizes.

For example, with $m=32$ the product threshold is $1/16$.

| Target | Fraction $w$ | Minimum $E_R$ in bits |
| --- | ---: | ---: |
| Match the commuting peak | 0.25 | 1.383169 |
| Double the commuting peak | 0.50 | 4.681061 |
| Full peak | 1 | 15 |

A budget of four bits buys a fraction about $0.453919$, or $1.81568$ times the commuting peak. The [interactive figure](power.html) runs locally with JavaScript. The dotted curve represents an explicit pure construction. The solid curve is the exact $E_R$ minimum.

### The target controls the scale

* For fixed $w>0$, the minimum $E_R$ in bits is $\frac m2[1-h_2((1+\sqrt w)/2)]+O(\log m)$, where $h_2$ is binary entropy in bits. At full power the exact value is $\lfloor(m-1)/2\rfloor$.
* If $w\to0$ and $mw\to\infty$, the minimum is asymptotic to $mw/(4\ln2)$ bits. Matching the commuting model costs $\sqrt m/(2\sqrt2\ln2)$ bits to leading order. Even a growing advantage can have a vanishing cost per edge.
* With a pure input, the minimum entropy is $mw/2+O(1)$ bits uniformly in $w$. The same bound holds for the minimum entanglement of formation and asymptotic preparation cost. Sections 4–5 and Appendices G–H distinguish these measures, including the even and odd constant corrections for the single-copy prices. At $m=6$, a mixture strictly improves on the pure minimum for $7/9<w<1$.

Thus the minimum cost is $\Omega(m)$ **if and only if** the target fraction stays bounded away from zero. Here $m$ is proportional to $\sqrt N$, so linear in $m$ is sublinear in the number of physical spins. An arbitrarily entangled unused pair of registers cannot increase power. These are lower bounds on the necessary resource and matching optimized constructions. The entropy of an arbitrary input alone cannot predict its power.

### Unequal weights

The same reasoning covers two-energy batteries and chargers whose commutator reduces to paired Clifford families. For nonnegative normalized weights, sort in decreasing order, pair neighbors and keep a singleton if necessary. The sum of squared group weights is exactly the product threshold. The paired coin price is exact for all profiles through 14 nonzero weights and for the larger classes in Theorem 3.1. For general weights it is an upper bound within one eighth of a bit of the ordinary $E_R$ minimum. Universal exactness of the paired formula is open.

Corollary 4.3 gives a criterion even when a few large weights dominate. If the first $l$ terms have mass $A_l$, the residual fraction of alignment needed is $(\sqrt w-A_l)_+/(1-A_l)$. A sublinear cost is possible exactly when this quantity tends to zero along some choice $l=o(m)$. Section 10 gives independent tests for arbitrary fixed Hamiltonian pairs.

## What changes when the drive can change?

Let $k$ be the maximum number of battery sites in any battery interaction. Let $g$ be the largest sum of interaction norms at any site. Write $c=\|C\|$ for the operator norm of the whole static charger, $u=ct$ for elapsed time, and measure power in units $gc$. The following orders optimize over allowed devices, unlike the fixed matching above.

| One battery site per charging term | Initial budget for power of order $\sqrt k$ | Time allowed |
| --- | --- | --- |
| Charger with two distinct energies | $\Theta(k)$ bits | Peak over all times |
| Arbitrary spectrum | $\Theta(\ln k)$ bits | Peak or average in any fixed positive window |
| Arbitrary spectrum, product start | Zero bits | Peak in $\Theta(\ln k)$ time, which is sharp |
| Arbitrary spectrum, product start | Zero bits | Average in $O(k)$ time, with an $\Omega(\ln k)$ lower bound on the time needed |

Here is the budget dependence, with $E$ the initial $E_R$ budget. Changing bits to nats only changes constants in these order estimates.

* Two charger energies give optimal peak $\Theta(\min\{\sqrt{k},\sqrt{1+E}\})$. One can subtract the spectral midpoint and use the result for $C^2=c^2 I$. Across all localities the separable supremum is exactly $2\sqrt2$ in these units. The commuting bound is $2$. A constant advantage is possible with zero initial entanglement.
* For arbitrary spectra, either the best peak or best average up to time $U$ is $\Theta(U\min\{\sqrt k,\,1+\sqrt k\,E/\ln k\})$ uniformly over $0<U\le U_0$ with $U_0$ fixed. The same statement holds for any fixed upper bound on battery sites per charging term, with constants depending on that bound. At fixed positive time even a budget tending to zero can yield diverging power. For example take $E=k^{-1/4}$.
* The optimal orders in this table also hold for pure initial entropy and entanglement of formation. The lower bounds on the resource are necessary conditions. The examples show sufficiency after optimization over devices.

**Why the waiting time matters.** A product can contain both halves of a highly entangled register inside the battery. A static drive can transfer one half across the cut during charging. The focused clock in Appendix K produces high instantaneous power. Appendix N gives a different device. Many rows share one register, so the transfer is performed only once. The energy gain is of order $k^{3/2}$ over order $k$ time. This proves a large average even after counting the whole wait. The optimal waiting time for that average is open between logarithmic and linear in $k$.

Appendix O gives a complementary limit. For any number of disjoint copies of the exchange battery of Appendix D, with arbitrary access by a common one-site charger, the best product-start average has order $\sqrt m/\ln m$ when the reference pairs are available. Interaction geometry matters even at equal locality order. The shared-register array uses different interactions.

The [companion locality paper](https://github.com/nazeeh111/open-physics/tree/7b1196e005ca0e0e2be8f9eecfc1a80f99d78b27/problems/battery-locality) proves the unrestricted order of the commutator ceiling used here. Section 9 also gives separate time and budget bounds for a specified cap on that ceiling. A particular drive can have a ceiling far below the maximum at its locality.

## Reproduce the result

Run from this directory. Nothing in the numerical or document checks requires network access after dependencies are installed.

**Quick calculations** need Python 3.11 or later, standard library only.

```sh
python3 -OB checks/cost.py --m 32 --benchmark
python3 -OB checks/cost.py --m 32 --bits 4
python3 -OB checks/cost.py --m 6 --fraction 7/9
python3 -OB checks/cost.py --weights 9,6,4,4,2,1 --fraction 3/4
```

The program accepts decimal or rational targets and positive integer weights. It calculates sign multiplicities as integers, then uses floating point for the exponential tilt and displays the residual mean. The weights option enumerates distinct sums, which can grow exponentially. `--examples` regenerates the [95-row table](checks/examples.csv). A pure-state number labeled explicit is an upper bound. For up to four weights and for six equal weights the forward command also gives the exact minimum pure cost.

**Certified price intervals** are available independently of the floating-point calculator. For uniform matchings with 2 to 1024 edges, [certified_cost.py](checks/certified_cost.py) uses only integer and rational operations. For example, the 32-edge commuting threshold costs between 1.383169455897677859187413 and 1.383169455897677859187414 bits.

```sh
python3 -OB checks/certified_cost.py --m 32 --target benchmark --digits 24
python3 -OB checks/certified_cost.py --check
```

**Full checks** use Python 3.11+ and NumPy 2+. Add Node.js for `--figure` and pdfLaTeX for `--paper`. The latter uses Latin Modern, geometry, AMS, booktabs, TikZ, microtype and hyperref. Start with the first line if only Python and NumPy are installed.

```sh
python3 -OB -Werror checks/verify.py
python3 -OB -Werror checks/verify.py --figure --paper
```

| Check | What it verifies |
| --- | --- |
| `physical.py`, `states.py`, `thermal.py` | The actual 6- and 15-spin matching realizations, both auxiliary choices, reduced matrices, coherent states and thermal marginals |
| `cost.py`, `spectrum.py`, `odd.py`, `scales.py` | Sign laws, tilts, pure-state optima at small sizes, parity and scaling limits |
| `certificates.py` | Exact finite parts of the one-eighth-bit error, the 14-generator matching theorem and the commuting benchmark for the Rains bound |
| `twelve.py` and `ordered.py` | A smaller independent check of the coefficient method with integer arithmetic |
| `random_pauli.py`, `exchange.py`, `pulse_profile.py`, `orbits.py` | Norm comparison, Pauli interactions, excitation and flag sectors, coherent initial states and time profiles |
| `clock.py`, `focus.py`, `array_ground.py`, `shared.py`, `banks.py` | Transfer and timing, global ground bound, ordered pulses, energy and the disjoint-cell estimates |
| `verify.py` | Runs all the mathematical modules, checks the CSV and the 80 plotted points in the manuscript, then runs the requested artifact tests |
| [Lean project](lean/README.md) | Upper bound and attainment of the exact product transfer from the operator relations. The dynamics, entropy and clock proofs are outside its scope |

The uniform $E_R$ formula is proved analytically. Exact integer certificates are part of the proofs where indicated. Matrix tests, finite examples and numerical plots catch implementation and convention errors. They do not establish infinite families.

**Source archive.** Extract [initial.tar.gz](paper/arxiv/initial.tar.gz) into an empty directory. Run `python3 -OB anc/certificates.py` there to replay the proof-critical checks. Three runs of `pdflatex -no-shell-escape -halt-on-error initial.tex` build the manuscript. The figures and bibliography are inline.

**Byte reproducibility.** In the full folder, `python3 -OB checks/paper.py --match` compares a clean build and archive to the supplied bytes. `python3 -OB checks/guide.py --match` checks the guide using ReportLab. Exact bytes depend on the toolchain. `--paper` checks source equivalence and a warning-free build across other TeX installations. Both build scripts accept `--write` to regenerate their own outputs. The [verification record](VERIFICATION.md) lists the versions and coverage.

## Status and scope

This is a research manuscript developed with OpenAI Codex and separate internal proof reviews. It has not been submitted or externally peer reviewed. The source review records known overlap without asserting priority. The unrestricted leading constant, arbitrary-size unequal-weight exactness, a closed pure-state formula for general finite matchings, and the optimal product-start delay for full average-power scaling are distinct remaining questions.
