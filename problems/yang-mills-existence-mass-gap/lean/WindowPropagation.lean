import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite relative-error propagation step in the argument for Gaussian
windows. The polynomial approximation and the scale bounds are hypotheses.
The proof does not assert them for any gauge dynamics.
-/

namespace WindowPropagation

variable {ι : Type*}

def Stable (x : ι → ℝ) (i : ι) (η : ℝ) : Prop :=
  0 < x i ∧ ∀ u, |x u - x i| ≤ η * x i

/-- All nodes at the new scale are near a *common* value. The new
relative error is paid against the new first node. -/
theorem pass (x y : ι → ℝ) (i : ι) (a c η : ℝ)
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hs : Stable x i η) (ha : a ≤ x i)
    (hc : |c - x i| ≤ x i / 4)
    (hy : ∀ u, |y u - c| ≤ η * x i / 4) :
    Stable y i η ∧ a ≤ 2 * y i := by
  have hx : 0 < x i := hs.1
  have hbound := mul_le_mul_of_nonneg_right hη' hx.le
  have hhalf : x i ≤ 2 * y i := by
    linarith only [(abs_le.mp hc).1, (abs_le.mp (hy i)).1, hbound]
  refine ⟨⟨by linarith only [hx, hhalf], ?_⟩, ha.trans hhalf⟩
  intro u
  have h := mul_le_mul_of_nonneg_left hhalf hη
  have hs₁ := abs_le.mp (hy u)
  have hs₂ := abs_le.mp (hy i)
  rw [abs_le]
  constructor
  · linarith only [h, hs₁.1, hs₂.2]
  · linarith only [h, hs₁.2, hs₂.1]

/-- Conditional on the relative estimates at a node satisfying the
inductive lower bound, the first-node loss is at most a factor of two
per transition. No error accumulates as the number of nodes increases. -/
theorem iterate (x : ℕ → ι → ℝ) (t : ℕ → ℝ) (i : ι) (η : ℝ)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (n : ℕ)
    (h₀ : Stable (x 0) i η) (ht₀ : t 0 = 1)
    (ht : ∀ j, j < n → 2 * t j ≤ t (j + 1))
    (hm : ∀ j, j < n → Stable (x j) i η → x 0 i ≤ t j * x j i →
      ∃ c, |c - x j i| ≤ x j i / 4 ∧
        ∀ u, |x (j + 1) u - c| ≤ η * x j i / 4) :
    Stable (x n) i η ∧ x 0 i ≤ t n * x n i ∧
    x 0 i ≤ 2^n * x n i := by
  have hmain : ∀ m, m ≤ n →
      Stable (x m) i η ∧ x 0 i ≤ t m * x m i ∧
      x 0 i ≤ 2^m * x m i ∧ 0 ≤ t m := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa [ht₀] using h₀
    | succ j ih =>
      intro hj
      have hj' : j < n := hj
      obtain ⟨hs, hlow, hdec, htj⟩ := ih hj'.le
      obtain ⟨c, hc, hy⟩ := hm j hj' hs hlow
      obtain ⟨hs', hh⟩ := pass (x j) (x (j+1)) i (x j i) c η
        hη hη' hs le_rfl hc hy
      have hg := ht j hj'
      refine ⟨hs', ?_, ?_, by linarith only [htj, hg]⟩
      · calc
          x 0 i ≤ t j * x j i := hlow
          _ ≤ t j * (2 * x (j+1) i) := mul_le_mul_of_nonneg_left hh htj
          _ = 2 * t j * x (j+1) i := by ring
          _ ≤ t (j+1) * x (j+1) i := mul_le_mul_of_nonneg_right hg hs'.1.le
      · calc
          x 0 i ≤ 2^j * x j i := hdec
          _ ≤ 2^j * (2 * x (j+1) i) :=
            mul_le_mul_of_nonneg_left hh (pow_nonneg zero_le_two j)
          _ = 2^(j+1) * x (j+1) i := by rw [pow_succ, mul_assoc]
  obtain ⟨hs, h1, h2, _⟩ := hmain n le_rfl
  exact ⟨hs, h1, h2⟩

#print axioms pass
#print axioms iterate

end WindowPropagation

