import CQC.PlaneRegion
import CQC.PlaneCost
import Mathlib.Analysis.Convex.Deriv

/-! Two one-dimensional convexity arguments. The second derivative
of an entropy increment is a difference of increasing slopes. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.Hidden Set
set_option maxHeartbeats 3200000

theorem energy_convex : ConvexOn ℝ (Icc (0:ℝ) 1) energy := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := f) (f'' := fp)
    (convex_Icc _ _) energy_all.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (deriv_energy hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (deriv_f hx.1 hx.2).hasDerivWithinAt
  intro x hx
  rw [interior_Icc] at hx
  exact (fp_pos hx.1 hx.2).le

theorem jump_convex {l r u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (hr : r+u ≤ 1) :
    ConvexOn ℝ (Icc l r) (fun x => energy (x+u)-energy x) := by
  have h : Continuous (fun x => energy (x+u)-energy x) :=
    (energy_all.comp (continuous_id'.add continuous_const)).sub energy_all
  have bounds {x : ℝ} (hx : x ∈ interior (Icc l r)) :
      0 < x ∧ x < 1 ∧ 0 < x+u ∧ x+u < 1 := by
    rw [interior_Icc] at hx
    exact ⟨hl.trans_lt hx.1,by linarith only [hr,hu,hx.2],
      add_pos_of_pos_of_nonneg (hl.trans_lt hx.1) hu,by linarith only [hx.2,hr]⟩
  apply convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x => f (x+u)-f x) (f'' := fun x => fp (x+u)-fp x)
    (convex_Icc _ _) h.continuousOn
  · intro x hx
    obtain ⟨a,b,c,d⟩ := bounds hx
    have k := (deriv_energy c d).comp x ((hasDerivAt_id' x).add_const u)
    rw [mul_one] at k
    exact (k.sub (deriv_energy a b)).hasDerivWithinAt
  · intro x hx
    obtain ⟨a,b,c,d⟩ := bounds hx
    have k := (deriv_f c d).comp x ((hasDerivAt_id' x).add_const u)
    rw [mul_one] at k
    exact (k.sub (deriv_f a b)).hasDerivWithinAt
  intro x hx
  have ht := bounds hx
  exact sub_nonneg.mpr (fp_le ht.1 (le_add_of_nonneg_right hu) ht.2.2.2)

theorem below_line {g : ℝ → ℝ} {S : Set ℝ} {l x r a b : ℝ}
    (h : ConvexOn ℝ S g) (hl : l ∈ S) (hr : r ∈ S)
    (pl : g l ≤ a*l+b) (pr : g r ≤ a*r+b)
    (hx : l ≤ x) (hy : x ≤ r) : g x ≤ a*x+b := by
  rcases (hx.trans hy).eq_or_lt with he|he
  · rw [← le_antisymm hx (hy.trans_eq he.symm)]
    exact pl
  let t := (x-l)/(r-l)
  have hp : 0 < r-l := sub_pos.mpr he
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hp.le
  have h₁ : t ≤ 1 := (div_le_one hp).mpr (sub_le_sub_right hy l)
  have heq : (1-t)*l+t*r = x := by
    unfold t
    field_simp
    ring
  have k := h.2 hl hr (sub_nonneg.mpr h₁) ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul,heq] at k
  refine k.trans ((add_le_add (mul_le_mul_of_nonneg_left pl (sub_nonneg.mpr h₁))
    (mul_le_mul_of_nonneg_left pr ht)).trans_eq ?_)
  linear_combination a * heq

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.energy_convex
#print axioms CQC.Cover.Readout.jump_convex
#print axioms CQC.Cover.Readout.below_line
