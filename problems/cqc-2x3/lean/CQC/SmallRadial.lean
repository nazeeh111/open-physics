import CQC.HiddenQuadratic

/-! The fourth-order entropy excess in the two retained coordinates.
The quartic perspective estimate only uses the two denominator means,
so both squared coordinates can enter those means simultaneously. -/
noncomputable section
namespace CQC.Small
open MeasureTheory Finset CQC.MomentLift CQC.Hidden

def radius (x z : ℝ) := Real.sqrt (x^2+z^2)

theorem radius_sq (x z : ℝ) : radius x z ^ 2 = x^2+z^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg z))

theorem radius_ball {u v w : ℝ} (h : u^2+v^2+w^2 < 1) :
    radius u v ^ 2 + w^2 < 1 := by rwa [radius_sq]

variable {ι : Type*} [Fintype ι] {x z y : ℝ}

theorem radius_denom (Q : Ensemble ι x z y) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, Q.p i*denom (radius (Q.u i) (Q.v i)) (Q.w i) r t ≤ denom (radius x z) y r t := by
  have hu := mean_sq Q.pos Q.mass Q.first
  have hv := mean_sq Q.pos Q.mass Q.second
  have hw := mean_sq Q.pos Q.mass Q.third
  simp only [denom,radius_sq,mul_sub,mul_one,mul_left_comm (Q.p _) (r^2),mul_add,
    mul_left_comm (Q.p _) t,sum_sub_distrib,sum_add_distrib,← mul_sum,Q.mass]
  simp only [← mul_add]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hu hv) (mul_le_mul_of_nonneg_left hw ht)) (sq_nonneg r)) _

theorem radius_point (Q : Ensemble ι x z y) (t r : UnitParam) :
    fourth (radius x z) y t r ≤
      ∑ i, Q.p i*fourth (radius (Q.u i) (Q.v i)) (Q.w i) t r := by
  have h := radius_ball (mean_ball Q)
  have hi := fun i => radius_ball (Q.ball i)
  have a := quartic_average Q (denom4_pos h r.property t.property)
    (denom4_pos h r.property init.property)
    (fun i => denom4_pos (hi i) r.property t.property)
    (fun i => denom4_pos (hi i) r.property init.property)
    (radius_denom Q r.val t.property.1) (radius_denom Q r.val init.property.1)
  simp only [fourth_eq h,fourth_eq (hi _),mul_left_comm (Q.p _) (r.val^2*t.val),← mul_sum]
  exact mul_le_mul_of_nonneg_left a (mul_nonneg (sq_nonneg _) t.property.1)

theorem radius_layer (Q : Ensemble ι x z y) (t : UnitParam) :
    step4 (radius x z) y t ≤
      ∑ i, Q.p i*step4 (radius (Q.u i) (Q.v i)) (Q.w i) t := by
  have hi := fun i => radius_ball (Q.ball i)
  have hm := radius_ball (mean_ball Q)
  have h₁ : ∀ i ∈ univ, Integrable
      (fun r => Q.p i*fourth (radius (Q.u i) (Q.v i)) (Q.w i) t r) law :=
    fun i _ => (fourth_integrable (hi i) t).const_mul _
  have hh := integral_mono (fourth_integrable hm t) (integrable_finset_sum univ h₁)
    (radius_point Q t)
  rw [integral_fourth hm,integral_finset_sum univ h₁] at hh
  refine le_trans hh (le_of_eq (sum_congr rfl ?_))
  intro i _
  rw [integral_const_mul,integral_fourth (hi i)]

theorem radius_excess (Q : Ensemble ι x z y) :
    excess4 (radius x z) y ≤ ∑ i, Q.p i*excess4 (radius (Q.u i) (Q.v i)) (Q.w i) := by
  have hi := fun i => radius_ball (Q.ball i)
  have hm := radius_ball (mean_ball Q)
  have h₁ : ∀ i ∈ univ,
      Integrable (fun t => Q.p i*step4 (radius (Q.u i) (Q.v i)) (Q.w i) t) law :=
    fun i _ => (integrable_step4 (hi i)).const_mul _
  have hh := integral_mono (integrable_step4 hm) (integrable_finset_sum univ h₁)
    (radius_layer Q)
  rw [integral_step4 hm,integral_finset_sum univ h₁] at hh
  refine le_trans hh (le_of_eq (sum_congr rfl ?_))
  intro i _
  rw [integral_const_mul,integral_step4 (hi i)]

end CQC.Small
