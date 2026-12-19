import CQC.HiddenSupport

/-! First and second variations of a radial entropy on a straight
line, including a line through the origin. -/

open CQC.MomentLift
noncomputable section
namespace CQC.Hidden.Weights

def line (x u t : ℝ) := x + t*u
def r2 (x y z u v w t : ℝ) :=
  line x u t^2+line y v t^2+line z w t^2
def dot (x y z u v w t : ℝ) :=
  line x u t*u+line y v t*v+line z w t*w

def slopeE (x y z u v w t : ℝ) :=
  dot x y z u v w t * f (r2 x y z u v w t)

def curveE (x y z u v w t : ℝ) :=
  (u^2+v^2+w^2)*f (r2 x y z u v w t) + 2*fp (r2 x y z u v w t)*dot x y z u v w t^2

theorem g_abs (x : ℝ) : MomentLift.g |x| = MomentLift.g x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  unfold MomentLift.g
  rw [sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem line_deriv (x u t : ℝ) : HasDerivAt (line x u) u t := by
  apply (((hasDerivAt_id' t).mul_const u).const_add x).congr_deriv
  ring

theorem r2_pos (x y z u v w t : ℝ) : 0 ≤ r2 x y z u v w t := by
  unfold r2
  positivity

theorem r2_deriv (x y z u v w t : ℝ) :
    HasDerivAt (r2 x y z u v w) (2*dot x y z u v w t) t := by
  apply (((line_deriv x u t).pow 2 |>.add ((line_deriv y v t).pow 2)).add
    ((line_deriv z w t).pow 2)).congr_deriv
  unfold dot
  ring

theorem dot_deriv (x y z u v w t : ℝ) :
    HasDerivAt (dot x y z u v w) (u^2+v^2+w^2) t := by
  apply ((((line_deriv x u t).mul_const u).add ((line_deriv y v t).mul_const v)).add
    ((line_deriv z w t).mul_const w)).congr_deriv
  ring

theorem g_signed (t : ℝ) : A t = t*f (t^2) := by
  rw [f,Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy t 0 with h|h|h
  · rw [abs_of_neg h,H,if_neg (neg_ne_zero.mpr h.ne)]
    have he : A (-t) = -A t := by
      unfold A
      rw [sub_neg_eq_add,← sub_eq_add_neg]
      ring
    rw [he]
    field_simp [h.ne]
  · simp [h]
  · rw [abs_of_pos h,H,if_neg h.ne']
    field_simp

theorem radial_derivs {x y z u v w t : ℝ} (ht : r2 x y z u v w t < 1) :
    HasDerivAt (fun r => MomentLift.g (Real.sqrt (r2 x y z u v w r))) (slopeE x y z u v w t) t ∧
    HasDerivAt (slopeE x y z u v w) (curveE x y z u v w t) t := by
  rcases (r2_pos x y z u v w t).eq_or_lt with he|hp
  · let h := Real.sqrt (u^2+v^2+w^2)
    have h₂ : h^2 = u^2+v^2+w^2 := Real.sq_sqrt (by positivity)
    have he' := he
    unfold r2 at he'
    have hx : line x u t = 0 := by nlinarith only [he',sq_nonneg (line y v t),sq_nonneg (line z w t)]
    have hy : line y v t = 0 := by nlinarith only [he',sq_nonneg (line x u t),sq_nonneg (line z w t)]
    have hz : line z w t = 0 := by nlinarith only [he',sq_nonneg (line x u t),sq_nonneg (line y v t)]
    have ha (r : ℝ) : line x u r = (r-t)*u := by unfold line at hx ⊢; linarith only [hx]
    have hb (r : ℝ) : line y v r = (r-t)*v := by unfold line at hy ⊢; linarith only [hy]
    have hc (r : ℝ) : line z w r = (r-t)*w := by unfold line at hz ⊢; linarith only [hz]
    have hr (r : ℝ) : r2 x y z u v w r = ((r-t)*h)^2 := by
      rw [r2,ha,hb,hc,mul_pow (r-t) h,h₂]
      ring
    have hm (r : ℝ) : dot x y z u v w r = (r-t)*h^2 := by
      rw [dot,ha,hb,hc,h₂]
      ring
    have hf : slopeE x y z u v w = (fun r => h*A ((r-t)*h)) := by
      funext r
      rw [slopeE,hr,hm,g_signed]
      ring
    have hd := ((hasDerivAt_id' t).sub_const t).mul_const h
    have he₀ : ((t-t)*h)^2 < 1 := by simp
    constructor
    · simp only [hr,Real.sqrt_sq_eq_abs,g_abs,hf]
      apply ((deriv_g he₀).comp t hd).congr_deriv
      ring
    · rw [hf]
      apply (((signed_deriv he₀).comp t hd).const_mul h).congr_deriv
      rw [curveE,hm,← he]
      simp [f,H]
      nlinarith only [h₂]
  · have hd := r2_deriv x y z u v w t
    have hs := (deriv_energy hp ht).comp t hd
    constructor
    · have hdiv := hs.div_const 2
      have hh : (fun a => (energy ∘ r2 x y z u v w) a / 2) =
          (fun a => MomentLift.g (Real.sqrt (r2 x y z u v w a))) := by
        funext r
        simp only [Function.comp_apply,energy]
        ring
      rw [hh] at hdiv
      apply hdiv.congr_deriv
      unfold slopeE
      ring
    · apply ((dot_deriv x y z u v w t).mul ((deriv_f hp ht).comp t hd)).congr_deriv
      simp only [Function.comp_apply,curveE,fp]
      ring

end CQC.Hidden.Weights
