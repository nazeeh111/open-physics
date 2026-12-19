import CQC.HiddenFourth

/-! Each difference of entropy layers is an integral of a quartic
perspective. We only take iterated one-dimensional integrals. -/

open MeasureTheory Finset CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def fourth (v w : ℝ) (t r : UnitParam) :=
  w^2*(1/denom v w r.val t.val - 1/denom v w r.val 0)

theorem fourth_eq {v w : ℝ} (h : v^2+w^2 < 1) (t r : UnitParam) :
    fourth v w t r = (r.val^2*t.val) *
      (w^4/(denom v w r.val t.val * denom v w r.val 0)) := by
  have ha := denom4_pos h r.property t.property
  have hb := denom4_pos h r.property (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  unfold fourth
  field_simp
  unfold denom
  ring

theorem fourth_int {v w : ℝ} (h : v^2+w^2 < 1) (t : UnitParam) :
    Integrable (fun r : UnitParam => 1/denom v w r.val t.val) law := by
  have hc : Continuous (fun r : UnitParam => 1/denom v w r.val t.val) :=
    continuous_const.div (by unfold denom; fun_prop)
      (fun r => (denom4_pos h r.property t.property).ne')
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def init : UnitParam := ⟨0,le_rfl,zero_le_one⟩

theorem fourth_integrable {v w : ℝ} (h : v^2+w^2 < 1) (t : UnitParam) :
    Integrable (fourth v w t) law :=
  ((fourth_int h t).sub (fourth_int h init)).const_mul _

theorem f_integral {v w : ℝ} (h : v^2+w^2 < 1) (t : UnitParam) :
    (∫ r : UnitParam, 1/denom v w r.val t.val ∂law) = f (v^2+t.val*w^2) := by
  have hj := segment (sq_nonneg v) (sq_nonneg w) h t.property
  rw [unit_integral (fun a => 1/denom v w a t.val)]
  have ht := integral_H (by rw [Real.sq_sqrt hj.1]; exact hj.2 : (Real.sqrt (v^2+t.val*w^2))^2 < 1)
  rw [Real.sq_sqrt hj.1] at ht
  exact ht

def step4 (v w : ℝ) (t : UnitParam) := Hidden.layer (v^2) (w^2) t - w^2*f (v^2)

theorem integral_fourth {v w : ℝ} (h : v^2+w^2 < 1) (t : UnitParam) :
    (∫ r, fourth v w t r ∂law) = step4 v w t := by
  unfold fourth
  have h0 : Integrable (fun r : UnitParam => 1/denom v w r.val 0) law := fourth_int h init
  rw [integral_const_mul,integral_sub (fourth_int h t) h0,f_integral h t]
  have hi := f_integral h init
  simp only [init,zero_mul,add_zero] at hi
  rw [hi,mul_sub]
  rfl

variable {ι : Type*} [Fintype ι] {x z y c : ℝ}

theorem pairwise_ball {u v w : ℝ} (h : u^2+v^2+w^2 < 1) :
    v^2+w^2 < 1 := by linarith only [h,sq_nonneg u]

theorem fourth_point (Q : Ensemble ι x z y) (t r : UnitParam) :
    fourth z y t r ≤ ∑ i, Q.p i*fourth (Q.v i) (Q.w i) t r := by
  have h := pairwise_ball (mean_ball Q)
  have hi := fun i => pairwise_ball (Q.ball i)
  have a := quartic_average Q (denom4_pos h r.property t.property)
    (denom4_pos h r.property init.property)
    (fun i => denom4_pos (hi i) r.property t.property)
    (fun i => denom4_pos (hi i) r.property init.property)
    (denom_mean Q r.val t.property.1) (denom_mean Q r.val init.property.1)
  simp only [fourth_eq h,fourth_eq (hi _),mul_left_comm (Q.p _) (r.val^2*t.val),← mul_sum]
  exact mul_le_mul_of_nonneg_left a (mul_nonneg (sq_nonneg _) t.property.1)

theorem step4_mean (Q : Ensemble ι x z y) (t : UnitParam) :
    step4 z y t ≤ ∑ i, Q.p i*step4 (Q.v i) (Q.w i) t := by
  have hi := fun i => pairwise_ball (Q.ball i)
  have hm := pairwise_ball (mean_ball Q)
  have h₁ : ∀ i ∈ univ, Integrable (fun r => Q.p i*fourth (Q.v i) (Q.w i) t r) law :=
    fun i _ => (fourth_integrable (hi i) t).const_mul _
  have hh := integral_mono (fourth_integrable hm t) (integrable_finset_sum univ h₁)
    (fourth_point Q t)
  rw [integral_fourth hm,integral_finset_sum univ h₁] at hh
  refine le_trans hh (le_of_eq (sum_congr rfl ?_))
  intro i _
  rw [integral_const_mul,integral_fourth (hi i)]

theorem integrable_step4 {v w : ℝ} (h : v^2+w^2 < 1) :
    Integrable (step4 v w) law :=
  (integrable_layer (sq_nonneg v) h).sub (integrable_const _)

def excess4 (v w : ℝ) := increment (v^2) w-w^2*f (v^2)

theorem integral_step4 {v w : ℝ} (h : v^2+w^2 < 1) :
    (∫ t, step4 v w t ∂law) = excess4 v w := by
  unfold step4
  rw [integral_sub (integrable_layer (sq_nonneg v) h) (integrable_const _),
    integral_layer (sq_nonneg v) (sq_nonneg w) h]
  simp [excess4,increment]

theorem excess4_mean (Q : Ensemble ι x z y) :
    excess4 z y ≤ ∑ i, Q.p i*excess4 (Q.v i) (Q.w i) := by
  have hi := fun i => pairwise_ball (Q.ball i)
  have hm := pairwise_ball (mean_ball Q)
  have h₁ : ∀ i ∈ univ, Integrable (fun t => Q.p i*step4 (Q.v i) (Q.w i) t) law :=
    fun i _ => (integrable_step4 (hi i)).const_mul _
  have hh := integral_mono (integrable_step4 hm) (integrable_finset_sum univ h₁)
    (step4_mean Q)
  rw [integral_step4 hm,integral_finset_sum univ h₁] at hh
  refine le_trans hh (le_of_eq (sum_congr rfl ?_))
  intro i _
  rw [integral_const_mul,integral_step4 (hi i)]

theorem quadratic_gain (Q : Ensemble ι x z y) (hc : 0 ≤ c) (h : Upper c) :
    c*((∑ i, Q.p i*(Q.w i^2*f (Q.v i^2))) - y^2*f (z^2)) ≤
      2*(holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+z^2+y^2) -
        holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2)) := by
  have hs := excess4_mean Q
  have ho := holevo_gain Q h
  unfold excess4 increment at hs
  simp only [mul_sub,sum_sub_distrib] at hs
  unfold holevo at *
  linarith only [ho,mul_le_mul_of_nonneg_left hs hc]

end CQC.Hidden
