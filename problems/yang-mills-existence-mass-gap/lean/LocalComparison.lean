import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite arithmetic of the torus comparison and the conditional independence
estimate. The analytic assumptions are not postulated as Lean axioms.
-/

namespace LocalComparison

/-- Positive consecutive row moments grow at least at the initial factor. -/
theorem consecutive (a : ℕ → ℝ) (b : ℝ) (hb : 0 < b) (N : ℕ)
    (hzero : a 0 = 1) (hone : b ≤ a 1)
    (hconv : ∀ j : ℕ, j+2 ≤ N → a (j+1)^2 ≤ a j * a (j+2))
    (j : ℕ) (hj : j+1 ≤ N) :
    0 < a j ∧ b*a j ≤ a (j+1) := by
  induction j with
  | zero =>
    rw [hzero, mul_one]
    exact ⟨zero_lt_one,hone⟩
  | succ j ih =>
    have hle : j+1 ≤ N := le_trans (Nat.le_succ _) hj
    obtain ⟨hpos,hrat⟩ := ih hle
    have hpos' : 0 < a (j+1) := lt_of_lt_of_le (mul_pos hb hpos) hrat
    have hmul := mul_le_mul_of_nonneg_right hrat hpos'.le
    have hnext : a j * (b*a (j+1)) ≤ a j * a (j+2) := by
      nlinarith [hconv j hj]
    exact ⟨hpos', le_of_mul_le_mul_left hnext hpos⟩

/-- Alternating rows fill an original period, including an unused remainder
encoded in the log convexity assumptions. -/
theorem alternating_row (a : ℕ → ℝ) (N : ℕ) (x : ℝ)
    (hnn : ∀ j, 0 ≤ a j) (hzero : a 0 = 1) (hone : x^2 ≤ a 1)
    (hconv : ∀ j : ℕ, j+2 ≤ N → a (j+1)^2 ≤ a j * a (j+2)) :
    x^(2*N) ≤ a N := by
  rw [pow_mul]
  have all : ∀ j : ℕ, j ≤ N → (x^2)^j ≤ a j := by
    intro j hj
    induction j with
    | zero => rw [pow_zero, hzero]
    | succ j ih =>
      rw [pow_succ']
      rcases (sq_nonneg x).eq_or_lt with h|hp
      · rw [← h, zero_mul]
        exact hnn _
      obtain ⟨_,hg⟩ := consecutive a (x^2) hp N hzero hone hconv j hj
      exact le_trans (mul_le_mul_of_nonneg_left
        (ih (le_trans (Nat.le_succ _) hj)) hp.le) hg
  exact all N le_rfl

/-- Paying the residual by the top eigenvalue cancels the unmarked pressure. -/
theorem residual (B R n s a b : ℝ) :
    (R-n*s)*B*a + n*s*B*b - R*B*a = n*s*B*(b-a) := by ring

/-- The four coefficient budget summed over successive period changes. -/
theorem telescope (a b c d e k₁ k₂ k₃ k₄ K : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hk₁ : k₁ ≤ K) (hk₂ : k₂ ≤ K) (hk₃ : k₃ ≤ K) (hk₄ : k₄ ≤ K) :
    k₁*(b-a)+k₂*(c-b)+k₃*(d-c)+k₄*(e-d) ≤ K*(e-a) := by
  nlinarith [mul_le_mul_of_nonneg_right hk₁ (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_right hk₂ (sub_nonneg.mpr hbc),
    mul_le_mul_of_nonneg_right hk₃ (sub_nonneg.mpr hcd),
    mul_le_mul_of_nonneg_right hk₄ (sub_nonneg.mpr hde)]

/-- Logarithmic variational comparison for a finite cell array. -/
theorem entropy_array (M V Λ Δ Q g logZ moment : ℝ) (hm : 0 < M)
    (hvar : M*g/16 ≤ Q + moment)
    (hb : moment ≤ M*V*Λ*Δ + M*logZ/16) :
    g-logZ ≤ 16*V*Λ*Δ + 16*Q/M := by
  apply sub_le_iff_le_add.mp
  have h1 : (g-logZ - 16*V*Λ*Δ) * M ≤ 16*Q := by nlinarith
  have h2 := (le_div_iff₀ hm).mpr h1
  linarith

/-- The heat comparison after sending the time length to infinity. -/
theorem short_heat (p0 p1 p2 p3 loss : ℝ)
    (h0 : p0 ≤ p1) (h1 : p2 - loss ≤ p3) :
    p0 - p3 ≤ p1 - p2 + loss := by linarith

/-- A uniformly bounded total information budget forces zero information
per repeated, conditionally independent copy. -/
theorem many_copies (I C : ℝ) (hi : 0 ≤ I)
    (h : ∀ n : ℕ, n*I ≤ C) : I = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne hi (Ne.symm hn)
  obtain ⟨n,hn'⟩ := exists_nat_gt (C/I)
  rw [div_lt_iff₀ hp] at hn'
  exact (not_lt_of_ge (h n)) hn'

/-- The conditional second moment of the difference of two copies. -/
theorem translated_distance (a b c d : ℝ)
    (ha : a = b) (hd : d = a+b-2*c) : d = 2*(a-c) := by linarith

/-- A bounded entropy budget on decreasing weights controls mass in the tail.
The input is the scalar lower bound on that tail's entropy contribution. -/
theorem label_tight (r H L : ℝ) (hl : 0 < L) (h : r*L ≤ H) :
    r ≤ H/L := (le_div_iff₀ hl).mpr h

end LocalComparison

#print axioms LocalComparison.consecutive
#print axioms LocalComparison.alternating_row
#print axioms LocalComparison.residual
#print axioms LocalComparison.telescope
#print axioms LocalComparison.entropy_array
#print axioms LocalComparison.short_heat
#print axioms LocalComparison.many_copies
#print axioms LocalComparison.translated_distance
#print axioms LocalComparison.label_tight
