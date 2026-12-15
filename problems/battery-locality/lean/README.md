# Battery locality in Lean 4

[The asymptotic theorem](Battery/Result.lean) and [the finite comparison](Battery/Comparison.lean) prove, for every integer $k\ge 1$,

$$
\max\{2,\sqrt{k}\}\le F(k)\le\min\{2k,30720\sqrt{k}\},\qquad F(k)=\Theta(\sqrt{k}).
$$

In particular, `Battery.Qubit.one` proves $F(1)=2$. The theorem `Battery.Qubit.order` uses mathlib's `Asymptotics.IsTheta` at infinity. [The definition of $F$](Battery/Problem.lean) takes a real supremum over actual finite systems, with the positive denominator required in `Attains.instance_of`. The two terms in the maximum come from realizable systems.

## What is quantified

- The battery basis consists of bit strings on an arbitrary finite set of sites. The auxiliary basis can be any nonempty finite type.
- Both Hermitian decompositions are supplied. The load uses the declared battery supports and the native operator norms before [extension by the auxiliary identity](Battery/Native.lean).
- The effective charging locality is the largest [minimal battery support](Battery/Support.lean) among the supplied terms. The denominator uses the norm of their sum. The scoped instance `Matrix.L2OpNorm` takes the operator norm for the complex Euclidean inner product.

## Proof guide

| Result | Main files | What Lean proves |
|---|---|---|
| Realizable lower bound | [Witness](Battery/Witness.lean), [Problem](Battery/Problem.lean) | A qubit for each vertex and each pair gives ratio $\sqrt k$ for $k\ge2$. One qubit gives $2$. Each belongs to the class defining the supremum. |
| Locality and cancellation | [Qubit](Battery/Qubit.lean), [Twirls](Battery/Twirls.lean), [Restriction](Battery/Restriction.lean) | Disjoint commutation in matrix entries, contractive Pauli averages and exact support components by subset inversion. |
| Positive expansion | [PositiveSeries](Battery/PositiveSeries.lean), [PositiveConnected](Battery/PositiveConnected.lean) | Taylor words, connected supports, the site estimate, spectral projectors, positive coefficients and decreasing interval lengths. |
| Compression | [Flags](Battery/Flags.lean), [Degree](Battery/Degree.lean), [Disk](Battery/Disk.lean) | Exact imaginary endpoint, contraction on the diameter, numerator degree and a holomorphic disk bound. |
| Multipliers | [Moment](Battery/Moment.lean), [MomentCover](Battery/MomentCover.lean), [MomentComposition](Battery/MomentComposition.lean) | Repeated hits of one label incur one multiplier. The growth estimate is independent of the number of labels. |
| Derivative | [Analytic](Battery/Analytic.lean), [AnalyticStrip](Battery/AnalyticStrip.lean) | Both ranges of the charging locality, using reflection and strip estimates. |
| Reference constants | [SignAverage](Battery/SignAverage.lean), [BandCutoff](Battery/BandCutoff.lean), [Greedy](Battery/Greedy.lean), [Linear](Battery/Linear.lean) | A finite sign average proves the commuting coefficient $2$. A weighted disjoint-family decomposition gives $2k$ in general. |
| Assembly | [Application](Battery/Application.lean), [FromCuts](Battery/FromCuts.lean), [Upper](Battery/Upper.lean), [Result](Battery/Result.lean) | The universal estimate on qubit matrices, the supremum inequalities and the asymptotic theorem. |

The [paper](../paper/locality.pdf) uses a cycle for the slightly larger lower bound $\sqrt{k+1}$ and a logarithm integral in the small-parameter case. The formal proof takes the alternative routes above. The comparison with earlier work, including Wang's fractional matching bound, is in the paper. No theorem about an imposed initial state is asserted.

## Reproduction

The toolchain file pins Lean 4.19.0. The Lake manifest pins mathlib and its dependencies. Starting in this directory with Lean installed through elan, run the following commands in a shell with pipe failure propagation.

```sh
set -eo pipefail
lake exe cache get
lake build Battery
lake env lean -DwarningAsError=true Acceptance.lean | tee .lake/build/axioms.txt
python3 report.py --audit .lake/build/axioms.txt
```

[Acceptance.lean](Acceptance.lean) restates the main conclusions downstream, checks degenerate charging terms and asks the kernel for the dependencies of each selected theorem. The audit rejects absent reports and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The [clean verification of this proof](https://github.com/nazeeh111/open-physics/actions/runs/49475998005) checked the [same code and dependencies](https://github.com/nazeeh111/open-physics/tree/07e76612c145c0f64f424c1016a38ab9a6329328/problems/battery-locality/lean) and reported only those three dependencies for all 32 selected theorems. The [manual Linux workflow](https://github.com/nazeeh111/open-physics/actions/workflows/battery-lean.yml) performs a clean build on the selected revision. It fetches only the required mathlib imports.
