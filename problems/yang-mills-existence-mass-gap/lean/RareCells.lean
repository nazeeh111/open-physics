import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite inequalities in "Rare local transitions and low-energy counts
on Wilson tori". The relative analytic estimates, local matching and
thermodynamic limits are not formalized here.
-/

open Finset
namespace RareCells
variable {ι : Type*}

/-- Sign in the reflection test for two conditional means. -/
theorem reflected_difference (a b : ℝ) :
    (a-b)*(b-a) = -(a-b)^2 := by ring

theorem reflected_center (a b c : ℝ) :
    c - b*a - a*b + a^2 = (c-b^2)+(a-b)^2 := by ring

/-- A nonnegative reflected form with full finite support forces the
two conditional means to agree on each point. -/
theorem equal_means (s : Finset ι) (p a b : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i)
    (hr : 0 ≤ ∑ i ∈ s, p i * ((a i-b i)*(b i-a i))) :
    ∀ i ∈ s, a i=b i := by
  have hn : ∀ i ∈ s, 0 ≤ p i * (a i-b i)^2 := by
    intro i hi
    exact mul_nonneg (hp i hi).le (sq_nonneg _)
  have hz : ∑ i ∈ s, p i * (a i-b i)^2 = 0 := by
    apply le_antisymm _ (sum_nonneg hn)
    simpa only [reflected_difference, mul_neg, sum_neg_distrib,
      neg_nonneg] using hr
  intro i hi
  have ht := (sum_eq_zero_iff_of_nonneg hn).mp hz i hi
  by_contra h
  exact (mul_pos (hp i hi) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))).ne' ht

/-- The ratio of consecutive moment ratios equals the relative
second moment under the tilted law. -/
theorem moment_ratio (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (c/b)/(b/a) = (c/a)/(b/a)^2 := by field_simp; ring

theorem moment_comparison (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (h : c/b ≤ 2*(b/a)) :
    c/a ≤ 2*(b/a)^2 := by
  have h' : (c/b)/(b/a) ≤ 2 := (div_le_iff₀ (by positivity)).mpr h
  rw [moment_ratio a b c ha hb] at h'
  exact (div_le_iff₀ (by positivity)).mp h'

/-- The adjacent increments used for good powers occupy disjoint
subintervals of the increasing sequence. -/
theorem alternate_increments (f : ℕ → ℝ) (hf : Monotone f) (k n : ℕ) :
    ∑ i ∈ range n, (f (2*(k+i)+1) - f (2*(k+i))) ≤
      f (2*(k+n))-f (2*k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ]
      have h : f (2*(k+n)+1) ≤ f (2*(k+Nat.succ n)) := by
        apply hf
        rw [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.mul_add 2 (k+n) 1, Nat.mul_one]
        exact Nat.add_le_add_left (by decide : 1 ≤ 2) _
      linarith

theorem lower_tail_count (n bad K B z : ℝ)
    (hK : 0 < K) (hB : 0 < B)
    (lo : -(8*K*B*n) ≤ z)
    (penalty : z ≤ -(2*K*64*B*bad)) :
    16*bad ≤ n := by
  apply le_of_mul_le_mul_left _ (mul_pos hK hB)
  linarith only [lo,penalty]

theorem simultaneous_supply (n bad spread g : ℝ)
    (hn : 0 ≤ n) (h1 : 16*bad ≤ n) (h2 : 8*spread ≤ n)
    (cover : n ≤ g+bad+spread) :
    n/2 ≤ g := by linarith

/-- Relative cost of dividing out the other sites. -/
theorem power_budget (k d B N : ℝ)
    (h : 32*d*k ≤ N) (hd : 256*B = d)
    (hB : 0 ≤ B) (hk : 1 ≤ k) :
    2*d*k + 32*B ≤ N/8 := by
  linarith only [h, hB, hd, mul_le_mul_of_nonneg_left hk
    (show 0 ≤ d by linarith)]

theorem clip_scalar (z : ℝ) (hz : 0 ≤ z) :
    z*(z/(1+z))^2 ≤ z^2 := by
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h : 0 ≤ z^2*(1+z+z^2) := by positivity
  linarith only [h]

theorem clip_norm (z : ℝ) :
    z/(1+z^2) ≤ 1/2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq_nonneg (z-1)]

theorem clip_average (s : Finset ι) (p z : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hz : ∀ i ∈ s, 0 ≤ z i) (B : ℝ)
    (h : ∑ i ∈ s, p i*(z i)^2 ≤ B) :
    ∑ i ∈ s, p i*(z i*(z i/(1+z i))^2) ≤ B := by
  refine le_trans (sum_le_sum ?_) h
  intro i hi
  exact mul_le_mul_of_nonneg_left (clip_scalar _ (hz i hi)) (hp i hi)

theorem reverse_occupation (n g v x y : ℝ)
    (hg : n ≤ 2*g) (hn : 0 ≤ n)
    (hv : 0 < v) (hx : g*v/4 ≤ x) (hy : y/8 ≤ 4*n*v/2048) :
    g*v/8 ≤ x-y := by
  linarith only [hx,hy,mul_le_mul_of_nonneg_right hg hv.le,mul_nonneg hn hv.le]

theorem binary_margin (a t b score : ℝ)
    (ha : 0 < a) (ht : t = a/2) (hb : b = a^2/8)
    (hs : 1/2+a*t-t^2 ≤ score) :
    1/2+2*b ≤ score ∧ 0 < b := by
  rw [ht] at hs
  constructor
  · linarith
  · rw [hb]; positivity

theorem probability_of_success (score b p : ℝ)
    (hb : 0 < b) (hp : 0 ≤ p)
    (hscore : 1/2+2*b ≤ score)
    (hbad : score ≤ p+(1-p)*(1/2+b)) :
    b ≤ p := by
  linarith only [hscore, hbad, hp, mul_nonneg hp hb.le]

theorem projection_retains (x y lost : ℝ)
    (hx : 0 ≤ x) (h : x ≤ y+lost) (hh : 2*lost ≤ x) :
    x^2/4 ≤ y^2 := by
  have hl : x/2 ≤ y := by linarith
  linarith only [mul_self_le_mul_self (by linarith : 0 ≤ x/2) hl]

theorem hamming_rank (a b D p : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : p ≤ a*D/b) :
    p*b/a ≤ D := by
  rw [div_le_iff₀ ha, mul_comm D]
  exact (le_div_iff₀ hb).mp h

theorem sector_transfer (k f t L : ℝ)
    (h : k*f ≤ L+k*t) (ht : 2*t ≤ f) (hk : 0 ≤ k) :
    k*f/2 ≤ L := by
  linarith only [h, mul_le_mul_of_nonneg_left ht hk]

theorem pressure_test (s C c t D phi : ℝ)
    (hs : 0 < s) (hD : 0 < D)
    (ht : 2*t*C*s ≤ c)
    (h : c*s^3/D^3-t*(C*s^4/D^3) ≤ phi) :
    c*s^3/(2*D^3) ≤ phi := by
  apply le_trans _ h
  rw [← mul_div_assoc, ← sub_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg (pow_nonneg hs.le 3) (pow_nonneg hD.le 3))]

theorem stress_signal (r w q C : ℝ) (hC : 0 < C) (hr : 0 < r)
    (hw : r ≤ w) (hq : w - C^2/(2*C^2/r) ≤ q) :
    r^2/(4*C^2) ≤ q/(2*C^2/r) := by
  have hh : C^2/(2*C^2/r) = r/2 := by field_simp; ring
  rw [hh] at hq
  rw [le_div_iff₀ (by positivity)]
  have he : r^2/(4*C^2)*(2*C^2/r) = r/2 := by field_simp; ring
  rw [he]
  linarith

theorem entry_bound (E F p B : ℝ) (h1 : E ≤ B) (h2 : F ≤ B)
    (hcone : |p| ≤ E+F) : -2*B ≤ p ∧ p ≤ 2*B := by
  have h := abs_le.mp hcone
  constructor <;> linarith

theorem diluted_rate (w x s c : ℝ) (hw : 0 < w) (hx : 0 < x) :
    ((w/x)^3)*(c*s^3/w^3) = c*s^3/x^3 := by
  field_simp
  ring

#print axioms reflected_difference
#print axioms reflected_center
#print axioms equal_means
#print axioms moment_ratio
#print axioms moment_comparison
#print axioms alternate_increments
#print axioms lower_tail_count
#print axioms simultaneous_supply
#print axioms power_budget
#print axioms clip_scalar
#print axioms clip_norm
#print axioms clip_average
#print axioms reverse_occupation
#print axioms binary_margin
#print axioms probability_of_success
#print axioms projection_retains
#print axioms hamming_rank
#print axioms sector_transfer
#print axioms pressure_test
#print axioms stress_signal
#print axioms entry_bound
#print axioms diluted_rate

end RareCells
