# Battery locality in Lean 4

[**`Battery.Qubit.theorem_1_1`**](Battery/CycleResult.lean) proves the full statement of [Theorem 1.1](../paper/locality.pdf#page=2). It gives $F(1)=2$, and for each integer $k\ge 2$,

$$
\max\{2,\sqrt{k+1}\}\le F(k)\le
\min\{2(k-1+1/k),30720\sqrt{k}\}.
$$

The same declaration proves $F(k)=\Theta(\sqrt k)$ using mathlib's `Asymptotics.IsTheta` at infinity. [Acceptance.lean](Acceptance.lean) checks the statement again as a downstream consumer. The proof has no admissions or additional axioms.

## What is quantified

[Problem.lean](Battery/Problem.lean) defines `F` as a real supremum over `Attains`. The admissibility constructor includes positivity of the denominator.

- A battery basis consists of bit strings on any finite set of sites. The auxiliary basis can be any nonempty finite type.
- Both Hermitian decompositions are supplied. The load uses the declared battery supports and native operator norms before [extension by the auxiliary identity](Battery/Native.lean). Repeated support labels are allowed.
- The effective charging locality is the maximum of the [minimal battery supports](Battery/Support.lean) of the individual charging terms. The denominator takes the norm after summing the charger. The scoped instance `Matrix.L2OpNorm` uses the complex Euclidean operator norm.

## Proof guide

| Step | Lean sources | What is checked |
|---|---|---|
| Lower examples | [Witness](Battery/Witness.lean), [CycleChoice](Battery/CycleChoice.lean), [CycleSupport](Battery/CycleSupport.lean), [CycleResult](Battery/CycleResult.lean) | A singleton attains 2. A family with a private qubit per vertex attains $\sqrt{k}$ for $k\ge2$. A cycle of $k+1$ vertices attains $\sqrt{k+1}$ for both parities. |
| Exact norm | [CyclePauli](Battery/CyclePauli.lean), [CycleTensor](Battery/CycleTensor.lean) | The charge has norm $\sqrt{k+1}$. Matched products have a common eigenvector, the vectorized identity. The commutator has norm $2(k+1)$. |
| Commuting and linear estimates | [SignAverage](Battery/SignAverage.lean), [BandCutoff](Battery/BandCutoff.lean), [Greedy](Battery/Greedy.lean), [Linear](Battery/Linear.lean) | The finite sign average gives coefficient 2 for commuting batteries. A weighted decomposition into disjoint families gives $2k$ in general. |
| Sharper linear estimate | [Fractional](Battery/Fractional.lean), [Rounding](Battery/Rounding.lean), [Weighted](Battery/Weighted.lean), [Comparison](Battery/Comparison.lean) | A large coordinate in a fractional matching, the weighted rounding argument and its application to the commutator give $2(k-1+1/k)$. |
| Locality and cancellation | [Qubit](Battery/Qubit.lean), [Twirls](Battery/Twirls.lean), [Restriction](Battery/Restriction.lean) | Disjoint commutation in matrix entries, contractive Pauli averages and exact support components by subset inversion. |
| Positive expansion | [PositiveSeries](Battery/PositiveSeries.lean), [PositiveConnected](Battery/PositiveConnected.lean) | Taylor words, connected supports, the site estimate, spectral projectors, positive coefficients and decreasing interval lengths. |
| Compression | [Flags](Battery/Flags.lean), [Degree](Battery/Degree.lean), [Disk](Battery/Disk.lean) | Exact imaginary endpoint, contraction on the diameter, numerator degree and a holomorphic disk bound. |
| Multipliers | [Moment](Battery/Moment.lean), [MomentCover](Battery/MomentCover.lean), [MomentComposition](Battery/MomentComposition.lean) | Repeated hits of one label incur one multiplier. The growth estimate is independent of the number of labels. |
| Derivative | [Analytic](Battery/Analytic.lean), [AnalyticStrip](Battery/AnalyticStrip.lean) | Both ranges of the charging locality, using reflection and strip estimates. |
| Assembly | [Application](Battery/Application.lean), [FromCuts](Battery/FromCuts.lean), [Upper](Battery/Upper.lean), [Result](Battery/Result.lean) | The uniform estimate on qubit matrices, the supremum inequalities and asymptotic growth. |

The proof follows the [paper](../paper/locality.pdf) with some independent choices. The cycle charger differs by an overall sign, which preserves the ratio. The analytic proof uses reflection and a strip estimate where the paper uses a logarithm integral. The weighted matching step proves the required inequality directly for supports of size at most $k$, using the method of [Chan and Lau](https://doi.org/10.1007/s10107-011-0451-5).

The Lean theorem covers the stated finite qubit model. The [source review](../PRIOR.md) and [finite tests](../checks) separately check the literature and Mathew's original perfect matching. Prescribed initial states and the optimal leading constant are outside the theorem.

## Reproduction

The toolchain file pins Lean 4.19.0. The Lake manifest pins mathlib and its dependencies. With elan installed, run the following commands from this directory in Bash or Zsh.

```sh
set -eo pipefail
lake exe cache get
lake build Battery
lake env lean -DwarningAsError=true Acceptance.lean | tee .lake/build/axioms.txt
python3 report.py --audit .lake/build/axioms.txt
```

The [clean Linux check](https://github.com/nazeeh111/open-physics/actions/runs/49482740037) at [the verified source revision](https://github.com/nazeeh111/open-physics/tree/44fed662d91dc9d171db9272cf6b5a77542ecdf2/problems/battery-locality/lean) built the Lean sources and checked all 44 axiom reports. Each lists only `propext`, `Classical.choice` and `Quot.sound`. The audit rejects missing reports and any dependencies outside that set. [The workflow](https://github.com/nazeeh111/open-physics/actions/workflows/battery-lean.yml) runs on request and fetches the required mathlib imports.
