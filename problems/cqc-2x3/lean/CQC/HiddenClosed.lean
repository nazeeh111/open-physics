import CQC.HiddenUpper
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Both comparisons extend to pure members and arbitrary singular
mixtures. We contract every vector by the same real factor, including
zero-weight atoms. The entropy is continuous at squared radius one.
The weighted quadratic term is identically zero on the ray when
the second coordinate has absolute value one. -/

open Filter Topology Finset CQC.MomentLift
noncomputable section
namespace CQC.Hidden

structure ClosedLaw (ι : Type*) [Fintype ι] (x z y : ℝ) where
  p : ι → ℝ
  u : ι → ℝ
  v : ι → ℝ
  w : ι → ℝ
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  first : ∑ i, p i*u i = x
  second : ∑ i, p i*v i = z
  third : ∑ i, p i*w i = y
  ball : ∀ i, (u i)^2+(v i)^2+(w i)^2 ≤ 1

variable {ι : Type*} [Fintype ι] {x z y c : ℝ}

theorem mean_closed (Q : ClosedLaw ι x z y) : x^2+z^2+y^2 ≤ 1 := by
  have hm : ∑ i, Q.p i*(Q.u i^2+Q.v i^2+Q.w i^2) ≤ ∑ i, Q.p i :=
    sum_le_sum fun i _ => mul_le_of_le_one_right (Q.pos i) (Q.ball i)
  simp only [mul_add,sum_add_distrib,Q.mass] at hm
  exact le_trans (add_le_add (add_le_add (mean_sq Q.pos Q.mass Q.first)
    (mean_sq Q.pos Q.mass Q.second)) (mean_sq Q.pos Q.mass Q.third)) hm

def shrink (Q : ClosedLaw ι x z y) {t : ℝ} (h : t ∈ Set.Ioo (0:ℝ) 1) :
    Ensemble ι (t*x) (t*z) (t*y) where
  p := Q.p
  u i := t*Q.u i
  v i := t*Q.v i
  w i := t*Q.w i
  pos := Q.pos
  mass := Q.mass
  first := by simp only [mul_left_comm (Q.p _) t,← mul_sum,Q.first]
  second := by simp only [mul_left_comm (Q.p _) t,← mul_sum,Q.second]
  third := by simp only [mul_left_comm (Q.p _) t,← mul_sum,Q.third]
  ball := by
    intro i
    rw [mul_pow,mul_pow,mul_pow,← mul_add,← mul_add]
    exact (mul_le_of_le_one_right (sq_nonneg t) (Q.ball i)).trans_lt
      (by nlinarith [h.1,h.2])

theorem energy_all : Continuous energy := by
  have hp : Continuous (fun t : ℝ => (1+t)*Real.log (1+t)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id')
  have hm : Continuous (fun t : ℝ => (1-t)*Real.log (1-t)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
  exact continuous_const.mul (((hp.add hm).div_const 2).comp Real.continuous_sqrt)

theorem diff_all (c u v w : ℝ) :
    ContinuousAt (fun t : ℝ => diff c (t*u) (t*v) (t*w)) 1 := by
  unfold diff increment
  have he := energy_all
  fun_prop

theorem fourth_all {u v w : ℝ} (h : u^2+v^2+w^2 ≤ 1) :
    ContinuousAt (fun t : ℝ => excess4 (t*v) (t*w)) 1 := by
  unfold excess4 increment
  have he := energy_all
  by_cases hw : w = 0
  · simp [hw]
    exact continuousAt_const
  have hv : v^2 < 1 := by linarith only [h,sq_nonneg u,sq_pos_of_ne_zero hw]
  have hc : ContinuousAt (fun t : ℝ => f ((t*v)^2)) 1 := by
    have hh : ContinuousAt f ((1*v)^2) := by simpa using cont_f (sq_nonneg v) hv
    exact hh.comp (f := fun t : ℝ => (t*v)^2) (by fun_prop)
  fun_prop

theorem radial_limit (Q : ClosedLaw ι x z y) (F : ℝ → ℝ → ℝ → ℝ)
    (hc : ∀ u v w : ℝ, u^2+v^2+w^2 ≤ 1 →
      ContinuousAt (fun t : ℝ => F (t*u) (t*v) (t*w)) 1)
    (hf : ∀ t ∈ Set.Ioo (0:ℝ) 1,
       F (t*x) (t*z) (t*y) ≤ ∑ i, Q.p i*F (t*Q.u i) (t*Q.v i) (t*Q.w i)) :
    F x z y ≤ ∑ i, Q.p i*F (Q.u i) (Q.v i) (Q.w i) := by
  let V := fun t : ℝ => (∑ i, Q.p i*F (t*Q.u i) (t*Q.v i) (t*Q.w i))-F (t*x) (t*z) (t*y)
  have hv : ContinuousAt V 1 := by
    refine ContinuousAt.sub ?_ (hc _ _ _ (mean_closed Q))
    classical
    have hs (s : Finset ι) : ContinuousAt
        (fun t : ℝ => ∑ i ∈ s, Q.p i*F (t*Q.u i) (t*Q.v i) (t*Q.w i)) 1 := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [sum_empty]
        exact continuousAt_const
      | @insert i s hi ih =>
        simp only [sum_insert hi]
        exact (continuousAt_const.mul (hc _ _ _ (Q.ball i))).add ih
    exact hs univ
  have hl : 0 ≤ V 1 := by
    refine ge_of_tendsto (hv.continuousWithinAt : ContinuousWithinAt V (Set.Iio 1) 1) ?_
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht hu
    exact sub_nonneg.mpr (hf t ⟨hu,ht⟩)
  simpa only [V,one_mul,sub_nonneg] using hl

theorem closed_gain (Q : ClosedLaw ι x z y) (h : Upper c) :
    c * (holevo Q.p (fun i => Q.v i^2+Q.w i^2) (z^2+y^2) -
         holevo Q.p (fun i => Q.v i^2) (z^2)) ≤
    holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+z^2+y^2) -
    holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2) := by
  have ho := radial_limit Q (diff c) (fun u v w _ => diff_all c u v w)
    (fun _ ht => diff_average (shrink Q ht) h)
  unfold diff increment at ho
  simp only [mul_sub,mul_left_comm (Q.p _) c,sum_sub_distrib,← mul_sum] at ho
  unfold holevo
  linarith only [ho]

theorem closed_quadratic (Q : ClosedLaw ι x z y) (hc : 0 ≤ c) (h : Upper c) :
    c*((∑ i, Q.p i*(Q.w i^2*f (Q.v i^2))) - y^2*f (z^2)) ≤
      2*(holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+z^2+y^2) -
        holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2)) := by
  have hs := radial_limit Q (fun _ => excess4) (fun _ _ _ ha => fourth_all ha)
    (fun _ ht => excess4_mean (shrink Q ht))
  have ho := closed_gain Q h
  dsimp only [excess4,increment] at hs
  simp only [mul_sub,sum_sub_distrib] at hs
  unfold holevo at *
  linarith only [ho,mul_le_mul_of_nonneg_left hs hc]

end CQC.Hidden
