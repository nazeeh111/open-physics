# Formal coverage

The local library uses [Lean 4.19.0](lean-toolchain) and [mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The [Lake manifest](lake-manifest.json) pins the remaining dependencies. From this directory, with Lean and Lake available, run

~~~sh
lake exe cache get
python3 -BSO audit.py
~~~

The first command obtains the optional mathlib build cache. The second builds `Tradeoffs`, runs [Acceptance.lean](Acceptance.lean), and generates a second axiom query from the named public lemmas and theorems in the modules. The audit rejects warnings, missing reports and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also checks source text for proof admissions, new axiom declarations and native decision shortcuts. There are 55 selected declarations and 78 public reports, with overlap. To check modules already rebuilt from these sources with a matching `LEAN_PATH`, run `python3 -BSO audit.py --prebuilt`. This mode assumes the supplied object files are current.

The separate [bridge](../bridge/README.md) verifies the real supremum and explicit balanced bounds against a pinned companion development, including $(12288q^2)^{k-1}$ and the sharper power from the peak locations with explicit constants and logarithmic loss. The local library builds independently.

| File | Scope of statements |
| --- | --- |
| [Strict](Tradeoffs/Strict.lean) | The strict comparison of arbitrary covers on identical labels. Common rows are cancelled through ratios. The hypotheses assert positivity and the local price inequalities. The numerical checks of those inequalities remain separate. |
| [Caps](Tradeoffs/Caps.lean) | The two arithmetic bounds on the discrete rates for few locations, by a telescoping potential. With bin index starting at zero, the sum has been multiplied by $k$. The bounds $k^2/3$ and $3k^2/8$ give $k/3$ and $3k/8$ after division. The analytic interpolation, tree and reductions are separate. |
| [Triples](Tradeoffs/Triples.lean) | The three-knot inequality for any singled-out coordinate, equality on the two ranges of the cosine triples, and the weighted lower bound for a finite matrix of test values. The active-test characterization, the harmonic kernel and numerical enclosures remain separate. |
| [Probes](Tradeoffs/Probes.lean) | A threshold lower bound for totals at two probes, valid under arbitrary partitions. The sorted form discounts the objects with largest absolute log differences first. A second inequality proves the two-object price comparison for opposite orientations. The hypotheses are real inequalities. Root isolation, the curve estimates, verification of actual peak locations and circuit claims lie outside this proof. |
| [Profiles](Tradeoffs/Profiles.lean) | From the pair inequalities at finitely many probes, the common-depth gain and the slope bound on the antisymmetric envelope. Constant terms on the opposite side cancel across the full path. The file proves existence of exact active slopes, their interpolation and jump margins, and geometric growth at skipped depths. The analytic probe estimates, the supply of correction lists and the full algorithm remain outside Lean. |
| [Transfers](Tradeoffs/Transfers.lean) | Sum-preserving rounding, decomposition into simultaneous transfers and the width-independent error bound for a feedback step. The second part excludes a strict improvement by a degree-limited ratio at alternating extremal values. The choice of annuli, analytic selection and passage to a padded input are separate. |
| [Extremal](Tradeoffs/Extremal.lean) | Chebyshev degree and coefficient, nodes, alternation and the sharp leading coefficient bound for a real polynomial bounded at the Chebyshev extrema or on the full interval |
| [SinSquare](Tradeoffs/SinSquare.lean) | Exact degree, nonnegativity, normalization, least product of positive upper bounds for two complex factors of $(1-T_q^2)^2$, and the explicit split with norm product $4q^2$. Identification with a particular ordering of the roots is separate. |
| [Outcomes](Tradeoffs/Outcomes.lean) | Probability lists, finite randomized and outcome-dependent experiment trees, and the range lower bound $(1/2-\epsilon)2^{k-1}$ for approximating $(1+T_{kd})/2$ |
| [Products](Tradeoffs/Products.lean) and [Complex](Tradeoffs/Complex.lean) | At full degree the wave $T_{kq}^2$ forces signed weight or squared amplitude scale at least $(1-2\epsilon)4^{k-1}$. Complex amplitudes are converted to sums of two real squares on the real line. |
| [Relative](Tradeoffs/Relative.lean) | For a constant times real linear factors with all roots in the closed interval, the relative response is an exact multiple with bounded multiplier error and degree at most the unused degree. Includes transfer to arbitrary complex products under saturation and proportionality of positive summands under individual degree caps. |
| [Counts](Tradeoffs/Counts.lean) | Polynomial identity and a second-moment lower bound for a fixed binomial measurement and its count scores |
| [Charging](Tradeoffs/Charging.lean) | Multiplication of local singleton and pair price inequalities for an arbitrary assignment with at most two objects per factor |
| [Cover](Tradeoffs/Cover.lean) | A branching proof with common reference families, the cover price bound and the subset inequalities for disjoint rows |
| [Robust](Tradeoffs/Robust.lean) | The rational map $6x/(6+x^2)$, an exponential moment bound and a two-sided deviation estimate for finite independent samples |

Read the quantifiers in the declarations. For example, `relative_transfer` requires a specific exact endpoint lower bound, and `cover_prices` requires a valid family of rows and local inequalities. The code generating and checking a concrete certificate is not extracted from Lean. The field-degree theorem, fixed-degree rate calculations, multiple-scale constructions, general approximation laws, statistical minimax bounds, hardware assumptions and program execution are outside these formal statements.
