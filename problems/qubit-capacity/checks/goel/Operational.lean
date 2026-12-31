import DepolarizingCriterion.Capacity.Examples

/-!
This file consumes Dave Goel's operational capacity development at the
revision identified in README.md. It is a separate acceptance test.
-/

open DepolarizingCriterion
open scoped Matrix ComplexOrder ENNReal
open Filter

namespace QubitCapacity

/-- Positive rate in terms of encoders, decoders and worst-case pure-state fidelity. -/
def Codes {a b : ℕ} (T : QuantumChannel a b) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ K : ℕ, (2 : ℝ) ^ ((n : ℝ) * R) ≤ K ∧
      ∃ (E : QuantumChannel K (a ^ n)) (D : QuantumChannel (b ^ n) K),
        ∀ x : Fin K → ℂ, IsUnitVec x →
          1 - ε ≤ (innerC x ((D.comp ((T.tensorPow n).comp E)).apply (ketBra x x) *ᵥ x)).re

/-- The operational quantifiers match the positive part of the upstream supremum. -/
theorem codes_iff_positive {a b : ℕ} (T : QuantumChannel a b) :
    Codes T ↔ 0 < quantumCapacity T := by
  constructor
  · rintro ⟨R, hr, hc⟩
    exact lt_iSup_iff.mpr ⟨R, lt_iSup_iff.mpr ⟨hc, ENNReal.ofReal_pos.mpr hr⟩⟩
  · intro hp
    obtain ⟨R, hR⟩ := lt_iSup_iff.mp hp
    obtain ⟨hc, hr⟩ := lt_iSup_iff.mp hR
    exact ⟨R, ENNReal.ofReal_pos.mp hr, hc⟩

/-- The symmetrized Schwarz inequality tested at every positive block length. -/
def AllPowers {a b : ℕ} (T : QuantumChannel a b) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ Z : Mat (b ^ n),
    let Φ := (T.tensorPow n).adjoint
    (((1 / 2 : ℝ) : ℂ) • Φ (Z * Zᴴ + Zᴴ * Z) - Φ Z * (Φ Z)ᴴ).PosSemidef

theorem zero_iff_allPowers {a b : ℕ} (T : QuantumChannel a b) :
    quantumCapacity T = 0 ↔ AllPowers T :=
  (quadratic_criterion T).1

/-- A finite strict transition witness is equivalent to asymptotically reliable codes. -/
theorem codes_iff_ratio {a b : ℕ} (T : QuantumChannel a b) :
    Codes T ↔ ∃ n : ℕ, 0 < n ∧ ∃ u v : Fin (a ^ n) → ℂ,
      IsOrthonormalPair u v ∧ 1 / 2 < sldRatio (T.tensorPow n) u v :=
  (codes_iff_positive T).trans (quadratic_criterion T).2

/-- An arbitrary encoder and decoder can be used to expose a strict block violation. -/
theorem positive_of_encoded_violation {a b d e n : ℕ} (T : QuantumChannel a b)
    (hn : 0 < n) (E : QuantumChannel d (a ^ n)) (D : QuantumChannel (b ^ n) e)
    (bad : ¬ SatisfiesQuadCriterion (D.comp ((T.tensorPow n).comp E))) :
    0 < quantumCapacity T := by
  apply quantumCapacity_pos_of_violation T hn
  intro good
  exact bad (quadBound_encode_decode (by norm_num : (0 : ℝ) ≤ 1 / 2) (T.tensorPow n) E D good)

/-- Only the ratio of the effective channel has to be evaluated. -/
theorem positive_of_encoded_ratio {a b d e n : ℕ} (T : QuantumChannel a b)
    (hn : 0 < n) (E : QuantumChannel d (a ^ n)) (D : QuantumChannel (b ^ n) e)
    {u v : Fin d → ℂ} (huv : IsOrthonormalPair u v)
    (gap : 1 / 2 < sldRatio (D.comp ((T.tensorPow n).comp E)) u v) :
    0 < quantumCapacity T := by
  apply positive_of_encoded_violation T hn E D
  intro good
  exact (not_le.mpr gap) ((fixed_block_criterion _).mp good u v huv)

/-- A solution of the Sylvester equation determines the ratio even if the
output is singular. The doubly null sector contributes zero to the trace. -/
theorem ratio_of_sylvester {a b : ℕ} (T : QuantumChannel a b)
    (u v : Fin a → ℂ) (X : Mat b)
    (eqn : T.apply (ketBra u u) * X + X * T.apply (ketBra u u) = T.apply (ketBra v u)) :
    sldRatio T u v = (Xᴴ * T.apply (ketBra v u)).trace.re := by
  let ρ := T.apply (ketBra u u)
  let C := T.apply (ketBra v u)
  let ev := apply_ketBra_self_isHermitian T u
  let U : Mat b := ev.eigenvectorUnitary
  let p := ev.eigenvalues
  have left : Uᴴ * U = 1 := eigenvectorUnitary_unitary ev
  have right : U * Uᴴ = 1 := unitary_mul_conjTranspose left
  have spec : Uᴴ * ρ * U = Matrix.diagonal (fun i => (p i : ℂ)) := eigenvectorUnitary_diag ev
  have nonneg := diag_eigenvalues_nonneg T u U p spec
  have conj (A B : Mat b) :
      Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, right, Matrix.one_mul]
  have entries (i j : Fin b) :
      (Uᴴ * C * U) i j = ((p i + p j : ℝ) : ℂ) * (Uᴴ * X * U) i j := by
    change ρ * X + X * ρ = C at eqn
    rw [← eqn, Matrix.mul_add, Matrix.add_mul, conj, conj, spec, Matrix.add_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_add]
    ring
  have trace : (Xᴴ * C).trace = (ρ * (X * Xᴴ + Xᴴ * X)).trace := by
    change ρ * X + X * ρ = C at eqn
    rw [← eqn, Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add,
      Matrix.trace_mul_comm Xᴴ (ρ * X), ← Matrix.mul_assoc Xᴴ X ρ,
      Matrix.trace_mul_comm (Xᴴ * X) ρ, Matrix.mul_assoc]
  change sldRatioAtBasis U p C = (Xᴴ * C).trace.re
  rw [trace, trace_rho_ZZ_diag ρ X U p left spec, Finset.sum_comm]
  unfold sldRatioAtBasis
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm (p j) (p i)]
  by_cases pos : 0 < p i + p j
  · rw [ite_eq_left pos, entries, map_mul, Complex.normSq_ofReal]
    field_simp
  · have zero := le_antisymm (le_of_not_gt pos) (add_nonneg (nonneg i) (nonneg j))
    rw [ite_eq_right pos, zero, zero_mul]

/-- Exact quantifiers in the two-qubit question. No all-length predicate is discharged here. -/
theorem pair_iff {a b c d : ℕ} (S : QuantumChannel a b) (T : QuantumChannel c d) :
    (quantumCapacity S = 0 ∧ quantumCapacity T = 0 ∧ 0 < quantumCapacity (S.tensor T)) ↔
    (AllPowers S ∧ AllPowers T ∧ ¬ AllPowers (S.tensor T)) := by
  rw [zero_iff_allPowers S, zero_iff_allPowers T, pos_iff_ne_zero, ne_eq,
    zero_iff_allPowers (S.tensor T)]

/-- The rational lower endpoint in total Pauli error units, including equality. -/
theorem lower_endpoint :
    Codes (depolChannel (1 - 4 * (11069611 / 50000000) / 3) (by norm_num) (by norm_num)) := by
  apply (codes_iff_positive _).mpr
  exact depolarizing_capacity_pos (p := 11069611 / 50000000) le_rfl (by norm_num) (by norm_num)

/-- The target sits strictly inside the residual interval. -/
theorem residual :
    (11069611 / 50000000 : ℝ) < 4873 / 20000 ∧ (4873 / 20000 : ℝ) < 1 / 4 := by
  norm_num

end QubitCapacity

#print axioms QubitCapacity.codes_iff_positive
#print axioms QubitCapacity.zero_iff_allPowers
#print axioms QubitCapacity.codes_iff_ratio
#print axioms QubitCapacity.positive_of_encoded_violation
#print axioms QubitCapacity.positive_of_encoded_ratio
#print axioms QubitCapacity.pair_iff
#print axioms QubitCapacity.lower_endpoint
#print axioms QubitCapacity.residual
#print axioms QubitCapacity.ratio_of_sylvester
