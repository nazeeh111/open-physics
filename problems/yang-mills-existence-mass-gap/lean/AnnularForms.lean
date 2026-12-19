import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Exact finite algebra for one- and two-link changes on a Wilson annulus.
No physical threshold or gauge law is postulated.
-/
namespace AnnularForms
open Finset

theorem product_mixed {ι κ : Type*} (a : Finset ι) (b : Finset κ)
    (p : ι → ℝ) (q : κ → ℝ) (f g : ι → κ → ℝ)
    (hp : ∀ i ∈ a, 0 < p i) (hq : ∀ j ∈ b, 0 < q j) :
    (∑ i ∈ a, ∑ j ∈ b, p i*q j*(f i j / p i)*(g i j / q j))
    = ∑ i ∈ a, ∑ j ∈ b, f i j*g i j := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hp' := (hp i hi).ne'
  have hq' := (hq j hj).ne'
  field_simp
  ring

theorem mixed_center {ι : Type*} (a : Finset ι) (x y : ι → ℝ) (m : ℝ)
    (hx : ∑ i ∈ a, x i = 0) :
    (∑ i ∈ a, x i*y i) = ∑ i ∈ a, x i*(y i-m) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hx, zero_mul, sub_zero]

theorem pair_identity (u v w : ℝ)
    (hu : 0 < u) :
    1/u - (1/(u/v))*(1/(u/w)) = (u-v*w)/u^2 := by
  rw [one_div_div, one_div_div, div_mul_div_comm, ← pow_two]
  have h : 1/u = u/u^2 := by
    rw [pow_two, ← div_div, div_self hu.ne']
  rw [h, ← sub_div]

theorem diagonal_bound (m p x : ℝ) (hm : 0 < m) (hp : m ≤ p) :
    p * (x/p)^2 ≤ x^2/m := by
  have hp' : 0 < p := hm.trans_le hp
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hp' 2) hm]
  linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hp'.le (sq_nonneg x))]

theorem independent_error (p q r s : ℝ) (hs : q^2 ≤ s) :
    r-p^2 ≤ r+s-2*p*q := by
  linarith only [sq_nonneg (p-q),hs]

theorem martingale_sum (n : ℕ) (t d : ℕ → ℝ)
    (h : ∀ i < n, d i = t i - t (i+1)) :
    ∑ i ∈ range n, d i = t 0 - t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]
    ring

theorem average_lower (n : ℕ) (a : ℕ → ℕ → ℝ) (c : ℝ)
    (h : ∀ i < n, ∀ j < n, c ≤ a i j) :
    (n:ℝ)^2*c ≤ ∑ i ∈ range n, ∑ j ∈ range n, a i j := by
  have g : (∑ _i ∈ range n, ∑ _j ∈ range n, c)
      ≤ ∑ i ∈ range n, ∑ j ∈ range n, a i j := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    exact h i (mem_range.mp hi) j (mem_range.mp hj)
  simp only [sum_const, card_range, nsmul_eq_mul] at g
  linarith only [g]

theorem averaged_variance (n : ℕ) (s d v : ℕ → ℝ)
    (h : ∀ i < n, d i = s i - s (i+1))
    (hg : ∀ i < n, v i ≤ 2*d i + 1/(n:ℝ)) (hn : 0 < n)
    (hs : s 0 ≤ 1) (ht : 0 ≤ s n) :
    (∑ i ∈ range n, v i)/(n:ℝ)^2 ≤ 3/(n:ℝ)^2 := by
  have g := sum_le_sum (s := range n)
    (fun i hi => hg i (mem_range.mp hi))
  have hp : 0 < (n:ℝ) := by positivity
  rw [sum_add_distrib, ← mul_sum, martingale_sum n s d h,
      sum_const, card_range,nsmul_eq_mul] at g
  have he : (n:ℝ) * (1/n) = 1 := by field_simp
  rw [he] at g
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [g,hs,ht]

theorem nearby_pairs {ι : Type*} (a : Finset ι) (p : ι → ι → ℝ)
    (v : ι → ℝ) (N : ℝ) (hs : ∀ i j, p i j = p j i)
    (hp : ∀ i j, 0 ≤ p i j) (hn : ∀ i ∈ a, ∑ j ∈ a, p i j ≤ N) :
    (∑ i ∈ a, ∑ j ∈ a, p i j*v i*v j) ≤ N * ∑ i ∈ a, (v i)^2 := by
  have h1 : (∑ i ∈ a, ∑ j ∈ a, p i j*(v i)^2) ≤ N*∑ i ∈ a, (v i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hn i hi) (sq_nonneg _)
  have h2 : (∑ i ∈ a, ∑ j ∈ a, p i j*(v j)^2) ≤ N*∑ i ∈ a, (v i)^2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i]
  have h3 : (∑ i ∈ a, ∑ j ∈ a, p i j*v i*v j)
      ≤ ∑ i ∈ a, ∑ j ∈ a, (p i j*(v i)^2 + p i j*(v j)^2)/2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (hp i j) (sq_nonneg (v i-v j))]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib] at h3
  simp only [← sum_mul] at h1
  linarith only [h1,h2,h3]

theorem quadratic_bound (x b e : ℝ) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : x^2 ≤ b*x+e^2) : x ≤ b+e := by
  by_contra! g
  have hp : e < x := by linarith
  have h1 := mul_lt_mul_of_pos_left g (he.trans_lt hp)
  linarith only [h,h1,mul_le_mul_of_nonneg_right hp.le he]

theorem resolvent_control (x y d w v t e : ℝ)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hy : y ≤ x) (hd : d ≤ t*x) (h : x^2 ≤ v*(y+w*d)+e^2) :
    x ≤ v*(1+w*t)+e := by
  apply quadratic_bound _ _ _ (by positivity) he
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hy
       (mul_le_mul_of_nonneg_left hd hw)) hv
  linarith only [h,h1]

theorem spectral_cut (a x : ℝ) (ha : 0 < a) (hx : a ≤ x) :
    1 ≤ 2*x/(a+x) := by
  rw [le_div_iff₀ (by linarith : 0 < a+x)]
  linarith

/-- Symmetric mixed matrix identity. The actual spatial weight
at i is the square of the number u i. -/
theorem weighted_identity {ι : Type*} (s : Finset ι)
    (u : ι → ℝ) (a : ι → ι → ℝ) (ha : ∀ i j, a i j = a j i) :
    2*(∑ i ∈ s, ∑ j ∈ s, (u i)^2*a i j) =
    2*(∑ i ∈ s, ∑ j ∈ s, u i*u j*a i j)
        + (∑ i ∈ s, ∑ j ∈ s, (u i-u j)^2*a i j) := by
  have ht : (∑ i ∈ s, ∑ j ∈ s, (u j)^2*a i j)
      = ∑ i ∈ s, ∑ j ∈ s, (u i)^2*a i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [ha j i]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((u i)^2*a i j + (u j)^2*a i j) := by
      simp only [sum_add_distrib, ht, two_mul]
    _ = ∑ i ∈ s, ∑ j ∈ s,
         (u i*u j*a i j + u i*u j*a i j + (u i-u j)^2*a i j) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by simp only [sum_add_distrib, two_mul]

theorem flat_edge (x y z : ℝ) (h : x = y) : (x-y)^2*z = 0 := by
  simp [h]

theorem resolvent_confinement (x t a y e z : ℝ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hs : a*t ≤ 1/4)
    (h : -a*x-e ≤ y) (he : x+t*y ≤ x/2+t^2*z/2) :
    x/4 ≤ t^2*z/2+t*e := by
  linarith only [he,mul_le_mul_of_nonneg_right h ht,mul_le_mul_of_nonneg_right hs hx]

theorem positive_cut (l h eta : ℝ) (hs : l+h = 1)
    (hh : h ≤ eta) (hsmall : eta < 1) : 0 < l := by
  linarith

#print axioms product_mixed
#print axioms mixed_center
#print axioms pair_identity
#print axioms diagonal_bound
#print axioms independent_error
#print axioms martingale_sum
#print axioms average_lower
#print axioms averaged_variance
#print axioms nearby_pairs
#print axioms quadratic_bound
#print axioms resolvent_control
#print axioms spectral_cut
#print axioms weighted_identity
#print axioms flat_edge
#print axioms resolvent_confinement
#print axioms positive_cut

end AnnularForms
