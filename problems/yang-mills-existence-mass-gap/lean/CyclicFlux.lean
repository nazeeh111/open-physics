import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite arithmetic in "Integral Fourier transforms of fluxes and low Wilson
levels for cyclic covers". No Wilson-measure or continuum assumptions
are added to the logic.
-/

namespace CyclicFlux

variable {ι : Type*}

/-- The sign test on Walsh characters. All signs have already been oriented
by the Fourier coefficients. -/
theorem walsh_point (s a b : ℝ)
    (hs : s = 1 ∨ s = -1) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    s + s*a + s*b - 2 ≤ s*a*b := by
  rcases hs with rfl|rfl <;> rcases ha with rfl|rfl <;>
    rcases hb with rfl|rfl <;> norm_num

theorem walsh_product (t : Finset ι) (w s a b : ι → ℝ) (D : ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i)
    (hs : ∀ i ∈ t, s i = 1 ∨ s i = -1)
    (ha : ∀ i ∈ t, a i = 1 ∨ a i = -1)
    (hb : ∀ i ∈ t, b i = 1 ∨ b i = -1)
    (hm : (∑ i ∈ t, w i) < 3/2*D)
    (h₀ : ∑ i ∈ t, w i*s i = D)
    (h₁ : ∑ i ∈ t, w i*s i*a i = D)
    (h₂ : ∑ i ∈ t, w i*s i*b i = D) :
    0 < ∑ i ∈ t, w i*s i*a i*b i := by
  have hr : ∑ i ∈ t, (w i*s i + w i*s i*a i + w i*s i*b i - 2*w i)
      ≤ ∑ i ∈ t, w i*s i*a i*b i := by
    apply Finset.sum_le_sum
    intro i hi
    have hl := mul_le_mul_of_nonneg_left
      (walsh_point (s i) (a i) (b i) (hs i hi) (ha i hi) (hb i hi)) (hw i hi)
    linarith only [hl]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₀, h₁, h₂] at hr
  linarith

/-- Mass of the two repeated slices controls the only exceptional odd prime. -/
theorem three_slices {D a b : ℝ} (hD : 0 ≤ D)
    (h : a + 2*b < 3/2 * D) (hb : D/3 ≤ b) :
    a+b < 4/3*D ∧ (a = b → b < D/2) ∧ a-b < D := by
  refine ⟨?_,?_,?_⟩ <;> intros <;> linarith

/-- Simultaneously reversing the two tested arguments gives the companion
bound on the product. -/
theorem corner {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a+b| ≤ 1+a*b := by
  rw [abs_le] at ha hb ⊢
  constructor
  · linarith [mul_nonneg (show 0 ≤ 1+a by linarith) (show 0 ≤ 1+b by linarith)]
  · linarith [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 1-b by linarith)]

/-- Averaging at an odd prime yields real factors in [-1/2,1]. -/
theorem rotation {x y : ℝ}
    (hl : -(1/2) ≤ x) (hu : x ≤ 1) (gl : -(1/2) ≤ y) (gu : y ≤ 1) :
    |x| *(1-y/2) + |y| *(1-x/2) ≤ 3/2 := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr gu)]
  · rw [abs_of_nonneg hx, abs_of_neg (lt_of_not_ge hy)]
    linarith
  · rw [abs_of_neg (lt_of_not_ge hx), abs_of_nonneg hy]
    linarith
  · rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy)]
    have ht := mul_le_mul (show -x ≤ 1/2 by linarith) (show -y ≤ 1/2 by linarith)
      (by linarith) (by norm_num)
    linarith

theorem affine_majorant {p x : ℝ} (hp : 3 ≤ p)
    (hx : (p-1)*x = -1 ∨ x = 0 ∨ x = 1) :
    |x| *p ≤ 2+(p-2)*x ∧ 2+(p-2)*x ≤ p := by
  rcases hx with hx | rfl | rfl
  · have h : x ≤ 0 := by
      by_contra! hn
      have hh := mul_pos (show 0 < p-1 by linarith) hn
      linarith
    rw [abs_of_nonpos h]
    have hc := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p-2 by linarith) h
    constructor <;> linarith
  · rw [abs_zero]
    constructor <;> linarith
  · rw [abs_one]
    constructor <;> linarith

/-- A bounded majorant with known expectation against the old character. -/
theorem gain (t : Finset ι) (w a s : ι → ℝ) (c : ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hn : ∑ i ∈ t, w i = 1)
    (ha : ∀ i ∈ t, a i ≤ 1) (hs : ∀ i ∈ t, s i ≤ 1)
    (hc : c ≤ 1) (hr : 3/4 ≤ ∑ i ∈ t, w i*a i)
    (hprod : ∑ i ∈ t, w i*a i*s i = c*(∑ i ∈ t, w i*a i)) :
    ∑ i ∈ t, w i*s i ≤ 1-(1-c)*(3/4) := by
  have h : ∑ i ∈ t, w i*s i ≤
      ∑ i ∈ t, (w i*a i*s i + (w i - w i*a i)) := by
    apply Finset.sum_le_sum
    intro i hi
    linarith only [mul_nonneg (hw i hi)
      (mul_nonneg (sub_nonneg.mpr (ha i hi)) (sub_nonneg.mpr (hs i hi)))]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hn, hprod] at h
  linarith only [h, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hc)]

theorem ramanujan_point {B A Y Z : ℝ} (hb : -(1/4) ≤ B) (hb' : B ≤ 1)
    (ha : |A| ≤ 1) (hy : |Y| ≤ 1) (hz : |Z| ≤ 1) :
    B*A*Y+B*A*Z-B*Y*Z ≤ 1 := by
  have hu : |A*(Y+Z)| ≤ 1+Y*Z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (corner hy hz)
  have hp : Y*Z ≤ 1 := by
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans hz)
  have hc := abs_le.mp hu
  by_cases h : 0 ≤ B
  · linarith only [hb', mul_le_mul_of_nonneg_left hc.2 h]
  · have hh : -3 ≤ A*(Y+Z)-Y*Z := by linarith
    linarith only [hb, mul_le_mul_of_nonpos_left hh (le_of_not_ge h)]

theorem ramanujan_odd {B Y Z : ℝ} (hb : |B| ≤ 1)
    (hy : -(1/4) ≤ Y) (hy' : Y ≤ 1)
    (hz : -(1/4) ≤ Z) (hz' : Z ≤ 1) :
    B*Y+B*Z-B*Y*Z ≤ 1 := by
  have hu : Y+Z-Y*Z ≤ 1 := by
    linarith [mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hz')]
  have hl : -1 ≤ Y+Z-Y*Z := by
    have hh := mul_le_mul (show 1-Y ≤ 5/4 by linarith)
      (show 1-Z ≤ 5/4 by linarith) (sub_nonneg.mpr hz') (by norm_num)
    linarith
  rw [show B*Y+B*Z-B*Y*Z = B*(Y+Z-Y*Z) by ring]
  have h := abs_le.mpr (And.intro hl hu)
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans h)

/-- The two integral divisors left when the binary exponents differ
and the ternary exponents agree, assuming all larger values excluded. -/
theorem exceptional_divisors (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (h₁ : a < 2*b) (h₂ : b < 2*a)
    (h₃ : a % 3 ≠ 0) (h₄ : b % 3 ≠ 0)
    (h₅ : a ≤ 5) (h₆ : b ≤ 5) (hp : a % 2 = 0 ∨ b % 2 = 0) :
    (a = 5 ∧ b = 4) ∨ (a = 4 ∧ b = 5) := by omega

theorem odd_divisors (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (h₁ : a < 2*b) (h₂ : b < 2*a)
    (h₃ : a % 2 = 1) (h₄ : b % 2 = 1) :
    5 ≤ a ∨ 5 ≤ b := by omega

theorem lift_count (r s : ℝ) (hs : 0 < s) (h : r^2 ≤ 2*s^2)
    (hpow : r = s ∨ 2*s ≤ r) : r = s := by
  rcases hpow with h'|h'
  · exact h'
  · have hl := pow_le_pow_left₀ (show 0 ≤ 2*s by positivity) h' 2
    nlinarith

#print axioms walsh_point
#print axioms walsh_product
#print axioms three_slices
#print axioms corner
#print axioms rotation
#print axioms affine_majorant
#print axioms gain
#print axioms ramanujan_point
#print axioms ramanujan_odd
#print axioms exceptional_divisors
#print axioms odd_divisors
#print axioms lift_count
end CyclicFlux
