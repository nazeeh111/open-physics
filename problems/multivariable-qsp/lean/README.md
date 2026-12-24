# Lean 4 proofs of single-entry synthesis

The input is an exact length $n$ and one Laurent polynomial $P$. [Acceptance.lean](Acceptance.lean) checks the results at the types below. Both constructions return a finite set of circuits and have **no hypothesis supplying a pair decision procedure**.

## Theorems

The greedy construction uses only the visible degree vector $d_j=\max_{k\in\mathrm{supp}(P)}|k_j|$, taking the maximum of the empty support to be zero. Write $D=\sum_j d_j$. Signal indices in Lean use `Fin m` and start at zero. The coordinate argument of `synthesize` is used for identity padding.

```lean
open MQSP
open scoped Classical

example {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (P : AddMonoidAlgebra ℂ (Fin m → ℤ)) :
    (synthesize (⟨0, by omega⟩ : Fin m) n P).Nonempty ↔
    ∃ a : Angles m, a.word.steps = n ∧ a.word.matrix 0 0 = P :=
  greedy_synthesis hm n P

example {m : ℕ} (j : Fin m) (n : ℕ) (P Q : Laurent m) :
    Word n P Q ↔ ∃ c ∈ synthesize j n P, ∃ z : ℂ, unitPhase z ∧ Q = scalar z * c.row.2 :=
  synthesize_classes j n P Q
```

[Greedy.lean](MQSP/Greedy.lean) gives the following steps.

1. `exposed.degree` proves additivity of the coordinate degrees for a reduced signed block. `Grouped.minimum` constructs a length-$D$ word. `exact_lengths` and `spectrum` prove that all admissible lengths are exactly $D+2k$ if synthesis succeeds. The proof includes cancellations, unused coordinates, zero steps, the zero target and constant phases.
2. `Word.symmetries` gives inversion, parity and the centered exponent box. `Built.minimal_counts` forces the signal counts of any minimal realization. `residual_identity` identifies the ordinary polynomial to be factored with the shifted negative of $1-PP^\star$. Here the star conjugates coefficients and reverses exponents.
3. `Word.compressed_cover` reduces all lengths to one factorization. The list `compressed P` examines submultisets of prime occurrences with multiplicity. It tests the scalar, norm, inversion and exponent conditions. [Finite.lean](MQSP/Finite.lean) proves that the lattice checks reduce to the union of the two supports. `rejection_iff` proves that rejection means a short length, a parity mismatch or failure of every representative. `compressed_zero` forces the sole possible partner of a vanishing residual to be zero.
4. `Grouped.face_exists` proves that a positive-degree realizable row has a passing signal. `greedy_step` and `prefix_length` allow **every** passing signal and either square root. `pick` takes the least usable index. `greedy` makes a single recursive call with one fewer step, and `greedy_pair` proves exactness.
5. `synthesize_matrix` proves the full matrix identity for each output. `synthesize_classes` covers every realizable complement modulo a unit complex scalar. `greedy_synthesis` converts between complex phase factors and real angles at the requested length.

[Corners.lean](MQSP/Corners.lean) proves the coefficient obstruction at corners of the symmetric exponent box. It defines the nine coefficients of equation (11) of [Németh et al.](https://arxiv.org/abs/2312.09072v1) and excludes this target at every length. [NormExample.lean](MQSP/NormExample.lean) uses the corresponding partner in equation (12). It proves that its integer list arithmetic agrees with Laurent convolution and the involution. The kernel checks the finite integer identity with `decide +kernel`. The combined theorem `nemeth_obstruction` concerns this one fixed pair, and `norm_without_synthesis` gives the resulting existential counterexample with the length quantifier inside.

## Replay

Use elan with the [pinned Lean 4.19.0 toolchain](lean-toolchain). The [Lake manifest](lake-manifest.json) pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records the transitive dependencies. Run from this directory.

```sh
lake exe cache get
python3 -B audit.py
```

The first command is an optional dependency cache download. A smaller cache can be requested with `awk '/^import Mathlib\./ {print $2}' MQSP/*.lean | sort -u | xargs lake exe cache get`. The standard-library [audit](audit.py) builds `MQSP` with Lake, checks [Acceptance.lean](Acceptance.lean), then runs `#print axioms` on each named theorem and lemma in the modules. It rejects missing reports, warnings and any dependency outside `propext`, `Classical.choice` and `Quot.sound`. A standalone check after the build is `lake env lean -DwarningAsError=true Acceptance.lean`.

## Shared foundations and independent construction

| Source | Role |
| --- | --- |
| [Word](MQSP/Word.lean) and [Laurent](MQSP/Laurent.lean) | Prove the ordinary polynomial determinant identity, lifting by signal counts, phase rotation and Laurent recurrence. |
| [Divisors](MQSP/Divisors.lean) | Enumerate submultisets of the normalized prime factors. Recover the absolute scalar from a nonzero coefficient and cover every norm factor up to phase, including the zero case. |
| [Projection](MQSP/Projection.lean) | Enumerate count vectors and prove `all_partners`, `projection` and the separate conditional interface `projectTest_spec`. |
| [Blocks](MQSP/Blocks.lean), [Peak](MQSP/Peak.lean) and [Normal](MQSP/Normal.lean) | Merge adjacent signed blocks. Either two steps may be discarded or an exposed coefficient detects a last phase, giving `legal.reduction`. |
| [Search](MQSP/Search.lean) | Try both square roots of signed coefficient ratios and every signal, plus the shorter branch. Prove `search_sound`, `search_complete`, `recover_iff` and `recover_sound`. |
| [Matrix](MQSP/Matrix.lean) | Prove the conjugation and exponent reversal rule on monomials. Identify the full matrix of every returned circuit in `recovered_matrix`. |
| [Angles](MQSP/Angles.lean) | Prove the branching search with real angles in `real_synthesis`, coverage in `recover_all_classes` and the zero obstruction in `zero_impossible`. |

Both formal algorithms use noncomputable operations on $\mathbb C$, including exact equality and unique factorization. The special orbit enumeration and its sharp cardinality bound, bit complexity, the implementation of algebraic arithmetic, the Python solver and the count of norm-completing classes of the example are outside these proofs. The formal negative example excludes all circuits without requiring a factorization of its residual.
