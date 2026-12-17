import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite identities and inequalities used in the fixed energy window
estimate. Integration, reflection positivity, the operator bounds and
the extraction assumptions are analytic inputs, not axioms here.
-/

namespace SectorEntropy
open Finset

variable {ι : Type*}

/-- The off-diagonal factors of the commutator after weighting
both sides by the resolvent. The identity also holds at x = y. -/
theorem divided (x y t : ℂ) :
    let z := t*x+(1-t)*y
    (x+Complex.I)*(y-Complex.I) =
      (1+z^2) + (x-y)*((1-2*t)*z-Complex.I) - (x-y)^2*t*(1-t) := by
  dsimp only
  rw [show (x+Complex.I)*(y-Complex.I) =
      x*y-(x-y)*Complex.I-Complex.I^2 by ring, Complex.I_sq]
  ring

theorem penalty (x t weight : ℝ) (h : 0 < weight) :
    t*x ≤ weight*x^2+t^2/(4*weight) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*weight*x-t)]

theorem velocity_lower (x lost v K y : ℝ)
    (h : v*(x-lost)-K*lost ≤ y)
    (hl : lost ≤ v*x/(2*(v+K))) (hp : 0 < v+K) :
    v*x/2 ≤ y := by
  rw [le_div_iff₀ (by positivity)] at hl
  linarith only [hl,h]

/-- Upper or lower derivative bounds can be integrated with
nonnegative weights. -/
theorem averaged_lower (s : Finset ι) (p m d : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (A b : ℝ) (ha : 0 < A)
    (h : ∀ i ∈ s, d i ≤ A*m i)
    (hb : b ≤ ∑ i ∈ s, p i*d i) :
    b/A ≤ ∑ i ∈ s, p i*m i := by
  rw [div_le_iff₀ ha, mul_comm, mul_sum]
  refine hb.trans (sum_le_sum ?_)
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i hi) (hp i hi)

theorem averaged_upper (s : Finset ι) (p m d : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (A b r : ℝ) (ha : 0 < A)
    (h : ∀ i ∈ s, A*m i ≤ d i+r)
    (hb : ∑ i ∈ s, p i*d i ≤ b) :
    ∑ i ∈ s, p i*m i ≤ (b + (∑ i ∈ s, p i)*r)/A := by
  rw [le_div_iff₀ ha, mul_comm, mul_sum, sum_mul]
  refine le_trans (b := ∑ i ∈ s, (p i*d i+p i*r)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h i hi) (hp i hi)
  · rw [sum_add_distrib]
    exact add_le_add hb le_rfl

theorem resolvent_interval (x : ℝ) (hx : x^2 ≤ 1/4) :
    4/5 ≤ 1/(1+x^2) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [hx]

theorem square_tail (x : ℝ) (hx : 1 < x) :
    1/(1+x^2) ≤ 1/(x-1) - 1/x := by
  have h : 0 < x-1 := by linarith
  have g : 0 < x := by linarith
  rw [show 1/(x-1)-1/x = 1/((x-1)*x) by
        field_simp]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem binary_variance (a : ℝ) : a-a^2 ≤ 1/4 := by
  linarith only [sq_nonneg (a-1/2)]

theorem empirical_variance (s : Finset ι) (a : ι → ℝ) :
    ∑ i ∈ s, (a i-(a i)^2) ≤ (s.card:ℝ)/4 := by
  have h := sum_le_sum (s := s) (fun i _ => binary_variance (a i))
  simpa [div_eq_mul_inv] using h

theorem projected_mass (x y d : ℝ) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (h : x ≤ y+d) (ht : 2*d ≤ x) :
    x^2/4 ≤ y^2 := by
  have h1 : 0 ≤ y-x/2 := by linarith
  have h2 : 0 ≤ y+x/2 := by linarith
  linarith only [mul_nonneg h1 h2]

/-- Summing over all strings of records consistent with a
measured string, then over the effects of the measurement. -/
theorem rank_bound (s : Finset ι) (prob tr : ι → ℝ)
    (M w b D : ℝ) (hm : 0 < M) (hw : 0 < w)
    (hi : ∀ i ∈ s, prob i ≤ M*w*tr i)
    (ht : ∑ i ∈ s, tr i = D)
    (hb : b ≤ ∑ i ∈ s, prob i) :
    b/(M*w) ≤ D := by
  have h := sum_le_sum hi
  rw [← mul_sum, ht] at h
  rw [div_le_iff₀ (by positivity), mul_comm D]
  exact hb.trans h

theorem paired_projection (s : Finset ι) (e : ι) (hs : e ∈ s)
    (t : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ t i)
    (k D q : ℝ) (he : t e = k^2)
    (hd : 0 < D) (hq : (∑ i ∈ s, t i) / D ≤ q) :
    k^2 / D ≤ q := by
  rw [← he]
  exact le_trans (div_le_div_of_nonneg_right (single_le_sum h hs) hd.le) hq

theorem invariant_count (k b d low : ℝ)
    (h : k*b ≤ low + k*d) (hk : 0 ≤ k)
    (ht : 2*d ≤ b) :
    k*b/2 ≤ low := by
  linarith only [h,mul_le_mul_of_nonneg_left ht hk]

theorem miss_probability (x τ : ℝ) (hx : 0 ≤ x) (ht : 0 < τ) :
    x*(1-x/(x+τ)) ≤ τ := by
  have h : 0 < x+τ := by positivity
  rw [show 1-x/(x+τ) = τ/(x+τ) by field_simp,
      ← mul_div_assoc, div_le_iff₀ h]
  linarith only [sq_nonneg τ]

theorem binary_information (x y m a : ℝ)
    (hm : 2*m = x+y) (ha : a ≤ x-y) (hp : 0 ≤ a) :
    a^2/2 ≤ (x-m)^2+(y-m)^2 := by
  rw [show m=(x+y)/2 by linarith]
  linarith only [mul_self_le_mul_self hp ha]

theorem density_loss (U j r C : ℝ) (hj : 3 < j)
    (h : -6*U-C ≤ -3*(U-r)-j*r) :
    r ≤ (3*U+C)/(j-3) := by
  rw [le_div_iff₀ (by linarith)]
  linarith

#print axioms divided
#print axioms penalty
#print axioms velocity_lower
#print axioms averaged_lower
#print axioms averaged_upper
#print axioms resolvent_interval
#print axioms square_tail
#print axioms binary_variance
#print axioms empirical_variance
#print axioms projected_mass
#print axioms rank_bound
#print axioms paired_projection
#print axioms invariant_count
#print axioms miss_probability
#print axioms binary_information
#print axioms density_loss

end SectorEntropy
