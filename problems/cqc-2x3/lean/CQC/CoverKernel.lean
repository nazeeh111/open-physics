import CQC.CoverMargin
import CQC.Curvature
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Radial slope comparisons on the open disk. The squared radius parameter
avoids differentiating inverse trigonometric angles. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology Finset MeasureTheory

/-- The slope of the binary information function, divided by its argument.
Only positive squared radii enter the slope comparisons. -/
def H (s : ℝ) : ℝ := A (Real.sqrt s) / Real.sqrt s
def rate (s : ℝ) := (1/(1-s) - H s) / (2*s)
def depth (s : ℝ) := (1-1/H s)/s
def axisCost (x : ℝ) := 1/(1-x^2)
def slope (s x : ℝ) := x*H s - A x

theorem root_range {s : ℝ} (hs : 0 < s) (h1 : s < 1) :
    0 < Real.sqrt s ∧ Real.sqrt s < 1 :=
  ⟨Real.sqrt_pos.2 hs,by nlinarith [Real.sq_sqrt hs.le]⟩

theorem H_sq {r : ℝ} (hr : 0 ≤ r) : H (r^2) = A r/r := by
  rw [H,Real.sqrt_sq hr]

theorem H_pos {s : ℝ} (hs : 0 < s) (h1 : s < 1) : 0 < H s := by
  obtain ⟨h,g⟩ := root_range hs h1
  exact div_pos (h.trans (A_gt h g)) h

theorem H_gt_one {s : ℝ} (hs : 0 < s) (h1 : s < 1) : 1 < H s := by
  obtain ⟨h,g⟩ := root_range hs h1
  exact (one_lt_div h).mpr (A_gt h g)

theorem depth_id {s : ℝ} (hs : 0 < s) (h1 : s < 1) :
    (1-s*depth s)*H s = 1 := by
  have h := H_pos hs h1
  unfold depth
  field_simp
  ring

theorem depth_sq {r : ℝ} (hr : 0 ≤ r) : depth (r^2) = k r / r^2 := by
  rw [depth,H_sq hr,k, one_div,inv_div]

theorem depth_range {s : ℝ} (hs : 0 < s) (h1 : s < 1) :
    0 < depth s ∧ depth s < 1 := by
  obtain ⟨h,g⟩ := root_range hs h1
  rw [← Real.sq_sqrt hs.le,depth_sq h.le]
  exact ⟨div_pos (k_pos h g) (by positivity),(div_lt_one (sq_pos_of_pos h)).mpr (k_lt_sq h g)⟩

theorem rate_pos {s : ℝ} (hs : 0 < s) (h1 : s < 1) : 0 < rate s := by
  refine div_pos (sub_pos.mpr ((lt_div_iff₀ (sub_pos.mpr h1)).mpr ?_)) (by positivity)
  have e := depth_id hs h1
  have m := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right hs (depth_range hs h1).2)
    (H_pos hs h1)
  linarith only [e,m]

theorem deriv_H {s : ℝ} (hs : 0 < s) (h1 : s < 1) : HasDerivAt H (rate s) s := by
  obtain ⟨h,g⟩ := root_range hs h1
  have hd := Real.hasDerivAt_sqrt hs.ne'
  have ha := (hasDeriv_A h.le g).comp s hd
  convert ha.div hd h.ne' using 1
  dsimp [rate,H,Function.comp]
  have hp : 0 < 1-s := by linarith
  rw [Real.sq_sqrt hs.le]
  field_simp
  nlinarith [Real.sq_sqrt hs.le]

theorem H_lt {s t : ℝ} (hs : 0 < s) (ht : s < t) (h1 : t < 1) : H s < H t := by
  have h := strictMonoOn_of_deriv_pos (convex_Ioo (0:ℝ) 1)
    (f := H) (fun x hx => (deriv_H hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx => by
      have a : x ∈ Ioo (0:ℝ) 1 := interior_subset hx
      rw [(deriv_H a.1 a.2).deriv]
      exact rate_pos a.1 a.2)
  exact h ⟨hs,ht.trans h1⟩ ⟨hs.trans ht,h1⟩ ht

theorem slope_pos {s x : ℝ} (hx : 0 < x) (ha : x^2 < s) (h1 : s < 1) :
    0 < slope s x := by
  have h := H_lt (sq_pos_of_pos hx) ha h1
  rw [H_sq hx.le,div_lt_iff₀ hx] at h
  rw [slope, mul_comm]
  exact sub_pos.mpr h

end CQC.Cover.Support
