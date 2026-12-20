# Lean 4 proof of single-entry synthesis

[Acceptance.lean](Acceptance.lean) states the public results and checks their axiom dependencies. The inputs to `MQSP.recover` are a coordinate for identity padding, an exact length and the target Laurent polynomial. The output is a finite set of circuits. **There is no hypothesis supplying a pair decision procedure** in the main synthesis theorem.

```lean
example {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (P : AddMonoidAlgebra ℂ (Fin m → ℤ)) :
    (MQSP.recover (⟨0, by omega⟩ : Fin m) n P).Nonempty ↔
    ∃ a : MQSP.Angles m, a.word.steps = n ∧ a.word.matrix 0 0 = P :=
  MQSP.real_synthesis hm n P
```

An exponent is a vector of integers. The variables commute. Angles are real, and the matrix product uses $D(u)=\mathrm{diag}(u,\bar u)$ with $u=\exp(i\phi)$. Signal positions use `Fin m`, indexed from zero. The axiom reports use only Lean's standard `propext`, `Classical.choice` and `Quot.sound`.

## Replay

Use elan with the [pinned Lean 4.19.0 toolchain](lean-toolchain). The [Lake manifest](lake-manifest.json) pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records the transitive dependencies. Run from this directory.

```sh
lake exe cache get
python3 -B audit.py
```

The first command is an optional dependency cache download. A smaller cache can be requested with `awk '/^import Mathlib\./ {print $2}' MQSP/*.lean | sort -u | xargs lake exe cache get`. The standard-library [audit](audit.py) builds `MQSP` with Lake, checks [Acceptance.lean](Acceptance.lean), then runs `#print axioms` on each named theorem and lemma in the modules. It rejects missing reports, warnings and any dependency outside the three standard axioms. A standalone check after the build is `lake env lean -DwarningAsError=true Acceptance.lean`.

## Proof map

| Source | Role |
| --- | --- |
| [Word](MQSP/Word.lean) and [Laurent](MQSP/Laurent.lean) | Prove the ordinary polynomial determinant identity, lifting by signal counts, phase rotation and Laurent recurrence. |
| [Divisors](MQSP/Divisors.lean) | Enumerate submultisets of the normalized prime factors. Recover the absolute scalar from a nonzero coefficient and cover every norm factor up to phase, including the zero case. |
| [Projection](MQSP/Projection.lean) | Enumerate count vectors and prove `all_partners`, `projection` and the separate conditional interface `projectTest_spec`. |
| [Blocks](MQSP/Blocks.lean), [Peak](MQSP/Peak.lean) and [Normal](MQSP/Normal.lean) | Merge adjacent signed blocks. Either two steps may be discarded or an exposed coefficient detects a last phase, giving `legal.reduction`. |
| [Search](MQSP/Search.lean) | Try both square roots of signed coefficient ratios and every signal, plus the shorter branch. Prove `search_sound`, `search_complete`, `recover_iff` and `recover_sound`. |
| [Matrix](MQSP/Matrix.lean) | Prove the conjugation and exponent reversal rule on monomials. Identify the full matrix of every returned circuit in `recovered_matrix`. |
| [Angles](MQSP/Angles.lean) | Pass to real angles in `real_synthesis`, cover all complements modulo a constant phase in `recover_all_classes` and exclude zero in `zero_impossible`. |

This is the independent finite search of Appendix B. It uses noncomputable mathematical operations over $\mathbb C$, including unique factorization and exact equality. It proves a finite characterization and recovery theorem for arbitrary complex coefficients. The smaller candidate count, greedy specified-pair algorithm, effective algebraic arithmetic, cost estimates, concrete examples and Python code are outside this formalization.
