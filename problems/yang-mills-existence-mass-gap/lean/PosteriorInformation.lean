import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite entropy algebra in "Conditional information across a gauge blocking
step and the Wilson thermal trace". Submodularity of the entropy table
and all analytic estimates enter as hypotheses. The table can be the
joint entropy of every subset of five disjoint coordinate sets, including
the empty set. These lemmas do not construct a Wilson trajectory.
-/

namespace PosteriorInformation

variable {α : Type*} [SemilatticeSup α] [OrderBot α]

/-- Conditional mutual information of groups of coordinates. -/
def info (h : α → ℝ) (x y z : α) :=
  h (x ⊔ z) + h (y ⊔ z) - h z - h (x ⊔ y ⊔ z)

/-- The scale comparison, with the two enlarged coarse slabs e and f
and the remaining coarse coordinates r. -/
theorem reveal (h : α → ℝ) (a c e f r : α)
    (h₁ : 0 ≤ info h e c a) (h₂ : 0 ≤ info h (a ⊔ e) f c)
    (h₃ : 0 ≤ info h c r (e ⊔ f)) (h₄ : 0 ≤ info h a r (c ⊔ e ⊔ f)) :
    info h a c ⊥ ≤ info h e f ⊥ + info h a (f ⊔ r) e +
      info h c (e ⊔ r) f + info h a c (e ⊔ f ⊔ r) := by
  simp [info, sup_assoc, sup_comm, sup_left_comm] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁, h₂, h₃, h₄]

/-- A single coarse information bound plus summable errors. -/
theorem telescope (I E : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, I (i + 1) ≤ I i + E i) :
    I n ≤ I 0 + ∑ i ∈ Finset.range n, E i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    rw [Finset.sum_range_succ]
    linarith only [hp, step n (Nat.lt_succ_self n)]

/-- Pressure contrast when the time is doubled. -/
theorem time_pressure {z₁ z₂ lam : ℝ}
    (hz : 0 < z₁) (hl : 0 < lam) (hlo : lam ^ 2 ≤ z₂) (hhi : z₂ ≤ z₁ ^ 2) :
    0 ≤ Real.log z₁ - Real.log z₂ / 2 ∧
    Real.log z₁ - Real.log z₂ / 2 ≤ Real.log (z₁ / lam) := by
  have hp := pow_pos hl 2
  have h₁ := Real.log_le_log hp hlo
  have h₂ := Real.log_le_log (hp.trans_le hlo) hhi
  rw [Real.log_pow] at h₁ h₂
  norm_num at h₁ h₂
  rw [Real.log_div hz.ne' hl.ne']
  constructor <;> linarith only [h₁, h₂]

/-- Jensen's affinity lower bound on mutual information in log variables. -/
theorem trace_from_affinity {aff z lam I : ℝ}
    (ha : 0 < aff) (hz : 0 < z) (hl : 0 < lam)
    (hj : -2 * Real.log aff ≤ I) (hker : aff ^ 2 * z ≤ lam) :
    Real.log (z / lam) ≤ I := by
  have h := Real.log_le_log (mul_pos (pow_pos ha 2) hz) hker
  rw [Real.log_mul (pow_pos ha 2).ne' hz.ne', Real.log_pow] at h
  norm_num at h
  rw [Real.log_div hz.ne' hl.ne']
  linarith only [hj, h]

end PosteriorInformation

#print axioms PosteriorInformation.reveal
#print axioms PosteriorInformation.telescope
#print axioms PosteriorInformation.time_pressure
#print axioms PosteriorInformation.trace_from_affinity
