import CQC.EdgeSupport

/-! A signed supporting quadratic for the corrected entropy, including points on the circle. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

def diskCost (u v : ℝ) :=
  energy (u^2+v^2) - energy (u^2) - energy (v^2) - c*u^2*(f (v^2)-1)

def price (x z : ℝ) := x*z*coef (x^2) (z^2)

def priceU (x z : ℝ) :=
  2*price x z*z + 2*(price x z)^2*x*leftSlope (x^2) (z^2)

def priceV (x z : ℝ) :=
  2*price x z*x + 2*(price x z)^2*z*rightSlope (x^2) (z^2)

variable {x z u v : ℝ}

theorem inverse_coef {s t : ℝ} :
    reciprocal s t = 1/coef s t := by
  rw [reciprocal,coef,one_div,inv_div]

theorem disk_factor (hd : u^2+v^2 < 1) : diskCost u v = u^2*v^2*coef (u^2) (v^2) := by
  rcases (sq_nonneg u).eq_or_lt with e|e
  · rw [diskCost,← e]
    simp [energy,g]
  exact (factor e (sq_nonneg _) hd).symm

theorem disk_minor (hd : u^2+v^2 < 1) (p : ℝ) :
    2*p*u*v-p^2*reciprocal (u^2) (v^2) ≤ diskCost u v := by
  rw [disk_factor hd]
  by_cases h : u = 0
  · simp [h,reciprocal]
  have hs := sq_pos_of_ne_zero h
  have g := lt_of_lt_of_le (by norm_num : (0:ℝ)<7/100) (full_pos hs (sq_nonneg _) hd)
  rw [inverse_coef,← mul_div_assoc,mul_one,sub_le_iff_le_add']
  rw [← sub_le_iff_le_add,le_div_iff₀ g]
  linarith only [sq_nonneg (u*v*coef (u^2) (v^2)-p)]

theorem disk_contact (hx : 1999/2000 ≤ |x|) (hz : x^2+z^2 < 1) :
    diskCost x z = 2*price x z*x*z - (price x z)^2*reciprocal (x^2) (z^2) := by
  have hs : 0 < x^2 := sq_pos_of_ne_zero (abs_pos.mp (lt_of_lt_of_le (by norm_num) hx))
  have g := lt_of_lt_of_le (by norm_num : (0:ℝ)<7/100) (full_pos hs (sq_nonneg _) hz)
  rw [disk_factor hz,inverse_coef,price]
  field_simp
  ring

theorem minorant (hx : 1999/2000 ≤ |x|) (hz : x^2+z^2 < 1) (hd : u^2+v^2 < 1) :
    diskCost x z + priceU x z*(u-x) + priceV x z*(v-z) +
      2*price x z*(u-x)*(v-z) + 38*(price x z)^2*(u-x)^2 ≤ diskCost u v := by
  have h := signed_support hx hz hd
  have b := mul_le_mul_of_nonneg_left h (sq_nonneg (price x z))
  unfold allowance at b
  rw [disk_contact hx hz,priceU,priceV]
  linarith only [b,disk_minor hd (price x z)]

/-- For a boundary column fix its second coordinate and approach through
the interior. On the vertical axis the expression is identically zero. -/
theorem closed_minorant (hx : 1999/2000 ≤ |x|) (hz : x^2+z^2 < 1) (hd : u^2+v^2 ≤ 1) :
    diskCost x z + priceU x z*(u-x) + priceV x z*(v-z) +
      2*price x z*(u-x)*(v-z) + 38*(price x z)^2*(u-x)^2 ≤ diskCost u v := by
  let lhs (a b : ℝ) := diskCost x z + priceU x z*(a-x) + priceV x z*(b-z) +
      2*price x z*(a-x)*(b-z) + 38*(price x z)^2*(a-x)^2
  have inside {a b : ℝ} (h : a^2+b^2 ≤ 1) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (ha : a ≠ 0) :
      (r*a)^2+b^2 < 1 := by
    rw [mul_pow]
    linarith only [h,mul_lt_mul_of_pos_right
      (show r^2 < 1 by nlinarith only [hr.1,hr.2]) (sq_pos_of_ne_zero ha)]
  have hE := energy_cont
  by_cases h : u = 0
  · subst u
    by_cases e : v = 0
    · exact minorant hx hz (by simp [e])
    have zero (a : ℝ) : diskCost 0 a = 0 := by simp [diskCost,energy,g]
    rw [zero]
    have hv : ContinuousAt (fun r => lhs 0 (r*v)) (1:ℝ) := by unfold lhs;fun_prop
    have ht : lhs 0 (1*v) ≤ 0 := by
      apply le_of_tendsto (hv.continuousWithinAt (s := Iio 1)).tendsto
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine le_trans ?_ (zero (r*v)).le
      exact minorant hx hz (by
        have d := inside (a := v) (b := 0) (by rwa [add_comm]) hr e
        rwa [add_comm])
    simpa only [one_mul,lhs] using ht
  have h1 : ContinuousAt (fun r => lhs (r*u) v) (1:ℝ) := by unfold lhs;fun_prop
  have h2 : ContinuousAt (fun r => diskCost (r*u) v) (1:ℝ) := by
    unfold diskCost
    fun_prop
  have ht : lhs (1*u) v ≤ diskCost (1*u) v := by
    apply le_of_tendsto_of_tendsto (h1.continuousWithinAt (s := Iio 1)).tendsto
      (h2.continuousWithinAt (s := Iio 1)).tendsto
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact minorant hx hz (inside hd hr h)
  simpa only [one_mul,lhs] using ht

end CQC.Cover.Edge
