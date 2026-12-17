import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite estimates for Fourier fluctuations and periodic comparisons.
The bounds on Wilson correlations and passage to the limit are analytic inputs. -/

namespace CenterFluctuation

/-- Splitting at opposite cuts preserves the exact period of each reflected
trace under a transfer of powers from one gap to the other. -/
theorem opposite_cuts (N u v r₁ r₂ a₁ a₂ b₁ b₂ t : ℝ)
    (ha : a₁ + a₂ = u) (hb : b₁ + b₂ = v)
    (h₁ : r₁ + a₁ + b₁ = N/2) (h₂ : r₂ + a₂ + b₂ = N/2) :
    a₁+t+a₂ = u+t ∧ b₁-t+b₂ = v-t ∧
    2*r₁ + 2*(a₁+t) + 2*(b₁-t) = N ∧
    2*r₂ + 2*a₂ + 2*b₂ = N := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The two phase products differ by the isolated factor. A triangle
inequality on their three distances gives the required multiplier. -/
theorem phase_choice (D x y : ℝ) (h : D ≤ x+y) :
    D/2 ≤ x ∨ D/2 ≤ y := by
  by_cases hm : D/2 ≤ x
  · exact Or.inl hm
  · right
    linarith

/-- At most k components when each contains at least two of the 2k labels. -/
theorem components {I : Type*} (s : Finset I) (n : I → ℕ) (k : ℕ)
    (h : ∀ i ∈ s, 2 ≤ n i) (he : (∑ i ∈ s, n i) = 2*k) :
    s.card ≤ k := by
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_const, smul_eq_mul, he] at hh
  nlinarith

/-- A finite sign choice detects the absolute sum of real coefficients. -/
theorem signed_sum {I : Type*} (s : Finset I) (f : I → ℝ) (M : ℝ)
    (h : ∀ u : I → ℝ, (∀ i, |u i| ≤ 1) → (∑ i ∈ s, u i*f i) ≤ M) :
    (∑ i ∈ s, |f i|) ≤ M := by
  let u : I → ℝ := fun i => if 0 ≤ f i then 1 else -1
  have hu : ∀ i, |u i| ≤ 1 := by
    intro i
    dsimp [u]
    split <;> simp
  have he : (∑ i ∈ s, |f i|) = ∑ i ∈ s, u i*f i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ f i
    · simp [u, hi, abs_of_nonneg hi]
    · simp [u, hi, abs_of_neg (lt_of_not_ge hi)]
  rw [he]
  exact h u hu

/-- Bernoulli upper bound on the time-clipping factor. -/
theorem clip_first (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (l : ℕ) :
    1-z^l ≤ (l:ℝ)*(1-z) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hs := mul_le_mul_of_nonneg_right (show z^l ≤ 1 from pow_le_one₀ hz hu) (sub_nonneg.mpr hu)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

theorem geometric (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (n : ℕ) :
    ((n:ℝ)+1)*(1-z)*z^n ≤ 1-z^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : z^(n+1) ≤ z^n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hz n) hu
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hnn := mul_nonneg (show (0:ℝ) ≤ n+1 by linarith) (sub_nonneg.mpr hu)
    have hstep := mul_le_mul_of_nonneg_left hpow hnn
    rw [Nat.cast_succ, pow_succ z (n+1)]
    nlinarith

/-- A sharp-enough clipping estimate, including a zero time gap. -/
theorem clipping (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (n l : ℕ) :
    z^n*(1-z^l) ≤ (l:ℝ)/((n:ℝ)+1) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
  have hp : (0:ℝ) < n+1 := by linarith
  rw [le_div_iff₀ hp]
  have h₁ := mul_le_mul_of_nonneg_left (clip_first z hz hu l)
                (mul_nonneg (pow_nonneg hz n) hp.le)
  have h₂ := mul_le_mul_of_nonneg_left (geometric z hz hu n) hl
  nlinarith [mul_nonneg hl (pow_nonneg hz (n+1))]

/-- Signed restriction via Hilbert--Schmidt Cauchy and a reflected moment. -/
theorem signed_restriction (v q Z t M : ℝ) (hq : 0 < q) (hz : 0 < Z)
    (hc : v^2 ≤ (q*Z)*t) (ht : t ≤ Z*M) :
    (v/(q*Z))^2 ≤ M/q := by
  rw [div_pow, div_le_div_iff₀ (pow_pos (mul_pos hq hz) 2) hq]
  have h1 := mul_le_mul_of_nonneg_right hc hq.le
  have h2 := mul_le_mul_of_nonneg_left ht (mul_pos (mul_pos hq hz) hq).le
  nlinarith

/-- Two changes of the interval endpoint measure. -/
theorem endpoint_variation (large small c : ℝ) (hu : large ≤ c)
    (ha : large ≤ c*small) (hs : small ≤ 1) (hc : 1 ≤ c) :
    (large-1)+(large-small) ≤ 2*(c-1) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hs)]

/-- Returning from a deep truncation to a fixed one costs no inverse
probability in the tail bound. -/
theorem deep_truncation (target fixed deep folded err aliasErr tail : ℝ)
    (h1 : |fixed-deep| ≤ tail) (h2 : |deep-folded| ≤ aliasErr)
    (h3 : |folded-target| ≤ err) :
    |fixed-target| ≤ tail+aliasErr+err := by
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

/-- The sum of all bad-cell costs leaves a simultaneous good cell. -/
theorem common_cell {I J : Type*} (s : Finset I) (u : Finset J)
    (cost : I → J → ℝ) (m : ℝ)
    (hp : ∀ i ∈ s, ∀ j ∈ u, 0 ≤ cost i j)
    (h : (∑ i ∈ s, ∑ j ∈ u, cost i j) < s.card*m) :
    ∃ i ∈ s, ∀ j ∈ u, cost i j < m := by
  classical
  by_contra bad
  have hh : ∀ i ∈ s, m ≤ ∑ j ∈ u, cost i j := by
    intro i hi
    apply le_of_not_gt
    intro hlt
    apply bad
    refine ⟨i, hi, ?_⟩
    intro j hj
    exact lt_of_le_of_lt (Finset.single_le_sum (hp i hi) hj) hlt
  have hsum := Finset.sum_le_sum hh
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact (not_lt_of_ge hsum) h

end CenterFluctuation

#print axioms CenterFluctuation.opposite_cuts
#print axioms CenterFluctuation.phase_choice
#print axioms CenterFluctuation.components
#print axioms CenterFluctuation.signed_sum
#print axioms CenterFluctuation.clip_first
#print axioms CenterFluctuation.geometric
#print axioms CenterFluctuation.clipping
#print axioms CenterFluctuation.signed_restriction
#print axioms CenterFluctuation.endpoint_variation
#print axioms CenterFluctuation.deep_truncation
#print axioms CenterFluctuation.common_cell
