import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pressure interpolation and scheduling in "A sixteen-insertion criterion
for Wilson scaling limits". The inputs to the pressure result are the
one-coordinate secant inequalities and monotonicity from even traces.
-/
noncomputable section
namespace WilsonCell

theorem secant {s t L p q u : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ L)
    (h : (L-s)*(t*q) ≤ (L-t)*(s*p)+(t-s)*(L*u)) :
    (t*(L-s)/(L*(t-s)))*q - (t*(L-s)/(L*(t-s))-1)*p ≤ u := by
  have hp : 0 < L := by linarith
  have hd : 0 < t-s := by linarith
  rw [div_mul_eq_mul_div, div_sub_one (by positivity : L*(t-s) ≠ 0), div_mul_eq_mul_div, ← sub_div, div_le_iff₀ (by positivity)]
  linarith only [h]

/-- Retain the common bound for all four subtracted rectangles. -/
theorem iterate (a v : ℝ) (p b : ℕ → ℝ) (ha : 1 ≤ a)
    (hv : ∀ j : ℕ, j < 4 → b j ≤ v)
    (step : ∀ j : ℕ, j < 4 → a*p (j+1) - (a-1)*b j ≤ p j) :
    a^4*p 4 - (a^4-1)*v ≤ p 0 := by
  have ha' : 0 ≤ a := by linarith
  have one (j : ℕ) (hj : j < 4) : a*(p (j+1)-v) ≤ p j - v := by
    linarith only [step j hj,mul_le_mul_of_nonneg_left (hv j hj) (sub_nonneg.mpr ha)]
  have h0 := one 0 (by decide)
  have h1 := mul_le_mul_of_nonneg_left (one 1 (by decide)) ha'
  have h2 := mul_le_mul_of_nonneg_left (one 2 (by decide)) (pow_nonneg ha' 2)
  have h3 := mul_le_mul_of_nonneg_left (one 3 (by decide)) (pow_nonneg ha' 3)
  norm_num at h0 h1 h2 h3
  linarith only [h0,h1,h2,h3]

theorem pressure_bound {a p q u : ℝ} (ha : 1 ≤ a) (h : a ≤ 2)
    (hq : q ≤ p) (hi : a^4*q-(a^4-1)*p ≤ u) :
    16*q - 15*p ≤ u := by
  have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ a) h 4
  linarith only [hi,mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr hq)]

/-- Width m in this lemma is the large torus in units of the small torus. -/
theorem two_shapes (m : ℝ) (hm : 2 ≤ m) :
    1 ≤ 2*(1-1/m) ∧ 2*(1-1/m) ≤ 2 := by
  have hp : 0 < m := by linarith
  constructor
  · rw [one_sub_div hp.ne', ← mul_div_assoc, le_div_iff₀ hp]
    linarith
  · have h1 : 0 < 1/m := by positivity
    linarith only [h1]

theorem normalized_factors (v z rect cube u : ℝ)
    (hv : 0 < v) (hp : 16*(cube/(16*v))-15*(rect/(8*v)) ≤ u) :
    z-v*u ≤ z+(15/8)*rect-cube := by
  have step : 16*(cube/(16*v))-15*(rect/(8*v)) = (cube-15/8*rect)/v := by
    field_simp
    ring
  rw [step,div_le_iff₀ hv] at hp
  linarith only [hp]

def Covered (d : ℕ) (c : ℝ) :=
  ∀ x : ℝ, 1 ≤ x → x ≤ d → ∃ n : ℕ, n ∣ d ∧ x ≤ c*n ∧ (n:ℝ) ≤ x

theorem start {c : ℝ} (hc : 1 ≤ c) : Covered 1 c := by
  intro x hx h
  refine ⟨1, dvd_refl _,?_,?_⟩
  · norm_num at h ⊢
    exact h.trans hc
  · simpa using hx

/-- When appending a block factor the mesh denominator need not be coprime
    to it. At each step the factor divided by the old denominator is bounded. -/
theorem append {d l : ℕ} {c : ℝ} (hl : 0 < l) (hold : Covered d c)
    (hc : (l:ℝ) ≤ c*d) : Covered (d*l) c := by
  intro x hx h
  by_cases low : x ≤ (d:ℝ)
  · obtain ⟨n, hn, hm, hg⟩ := hold x hx low
    exact ⟨n, dvd_mul_of_dvd_left hn _,hm,hg⟩
  by_cases gap : x < (l:ℝ)
  · exact ⟨d, dvd_mul_right _ _,gap.le.trans hc, (not_le.mp low).le⟩
  have hr : 0 < (l:ℝ) := by exact_mod_cast hl
  have h1 : 1 ≤ x/l := by
    rw [le_div_iff₀ hr, one_mul]
    exact le_of_not_gt gap
  have h2 : x / l ≤ (d:ℝ) := by
    rw [div_le_iff₀ hr]
    simpa using h
  obtain ⟨n, hn, h3, h4⟩ := hold (x/l) h1 h2
  refine ⟨n*l, mul_dvd_mul_right hn l,?_,?_⟩
  · rw [Nat.cast_mul, ←mul_assoc]
    exact (div_le_iff₀ hr).mp h3
  · rw [Nat.cast_mul]
    exact (le_div_iff₀ hr).mp h4

#print axioms secant
#print axioms iterate
#print axioms pressure_bound
#print axioms two_shapes
#print axioms normalized_factors
#print axioms start
#print axioms append
end WilsonCell
