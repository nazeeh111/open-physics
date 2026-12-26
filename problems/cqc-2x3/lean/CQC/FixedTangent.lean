import CQC.FixedHessian
import CQC.WeightDeriv
import CQC.PlaneCost
import CQC.PlaneWindow

/-! Support and averaging of the fixed-coordinate cost. In the
mean-value argument the base point is interior. The end point can
be on the circle, and a segment may pass through the origin. -/
noncomputable section
namespace CQC.Cover.Plane.Fixed
open CQC.Hidden CQC.MomentLift Set

def potential (x z : ℝ) := g x + g z - kappa/2*x^2 - g (Real.sqrt (x^2+z^2))

def slope (x z a b t : ℝ) :=
  A (Weights.line x a t)*a + A (Weights.line z b t)*b -
    kappa*a*Weights.line x a t - Weights.slopeE x z 0 a b 0 t

def second (x z a b t : ℝ) :=
  1/(1-Weights.line x a t ^ 2)*a^2 + 1/(1-Weights.line z b t ^ 2)*b^2 -
    kappa*a^2 - Weights.curveE x z 0 a b 0 t

theorem second_nonpos {x z a b t : ℝ}
    (h : Weights.line x a t ^ 2 + Weights.line z b t ^ 2 < 1) :
    second x z a b t ≤ 0 := by
  have e : second x z a b t =
      -(curvature (Weights.line x a t) (Weights.line z b t) a b + kappa*a^2) := by
    simp only [second,Weights.curveE,Weights.r2,Weights.dot,Weights.line,curvature,variation,
      mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),add_comm ((z+t*b)^2) ((x+t*a)^2)]
    ring
  rw [e,neg_nonpos]
  rcases (add_nonneg (sq_nonneg (Weights.line x a t)) (sq_nonneg (Weights.line z b t))).eq_or_lt
    with he|he
  · have e1 : Weights.line x a t = 0 := by nlinarith only [he,sq_nonneg (Weights.line z b t)]
    have e2 : Weights.line z b t = 0 := by nlinarith only [he,sq_nonneg (Weights.line x a t)]
    simp [e1,e2,curvature,variation,f,H]
    exact mul_nonneg k_pos.le (sq_nonneg a)
  exact fixed_curvature he h a b

theorem line_derivatives {x z a b t : ℝ}
    (h : Weights.line x a t ^ 2 + Weights.line z b t ^ 2 < 1) :
    HasDerivAt (fun r => potential (Weights.line x a r) (Weights.line z b r)) (slope x z a b t) t ∧
    HasDerivAt (slope x z a b) (second x z a b t) t := by
  have he (r : ℝ) : Weights.r2 x z 0 a b 0 r =
      Weights.line x a r ^ 2 + Weights.line z b r ^ 2 := by simp [Weights.r2,Weights.line]
  have ht : Weights.r2 x z 0 a b 0 t < 1 := by rwa [he]
  have hx : Weights.line x a t ^ 2 < 1 := by linarith only [h,sq_nonneg (Weights.line z b t)]
  have hz : Weights.line z b t ^ 2 < 1 := by linarith only [h,sq_nonneg (Weights.line x a t)]
  have dx := Weights.line_deriv x a t
  have dz := Weights.line_deriv z b t
  obtain ⟨hr,hs⟩ := Weights.radial_derivs ht
  simp_rw [he] at hr
  constructor
  · apply (((((deriv_g hx).comp t dx).add ((deriv_g hz).comp t dz)).sub
      ((dx.pow 2).const_mul (kappa/2))).sub hr).congr_deriv
    simp only [Function.comp_apply,slope,Nat.cast_ofNat]
    ring
  apply ((((((signed_deriv hx).comp t dx).mul_const a).add
    (((signed_deriv hz).comp t dz).mul_const b)).sub
    (dx.const_mul (kappa*a))).sub hs).congr_deriv
  unfold second
  ring

theorem fixed_support {x z u v : ℝ} (hd : x^2+z^2 < 1) (hu : u^2+v^2 ≤ 1) :
    phi x z + (grad x z + kappa*x)*(u-x) + grad z x*(v-z) ≤
      phi u v + kappa/2*(u^2-x^2) := by
  let a := u-x
  let b := v-z
  let F := fun t => potential (Weights.line x a t) (Weights.line z b t)
  have hc : Continuous F := by
    unfold F potential Weights.line
    have hg := g_all
    fun_prop
  have h := line_test (F := F) (L := slope x z a b) (K := second x z a b) hc.continuousOn
    (fun t ht => by
      have he : Weights.line x a t ^ 2 + Weights.line z b t ^ 2 < 1 :=
        segment_disk hd hu ht.1 ht.2
      exact ⟨(line_derivatives he).1,(line_derivatives he).2,second_nonpos he⟩)
  simp only [F,potential,slope,Weights.slopeE,Weights.r2,Weights.dot,Weights.line,a,b,
    one_mul,zero_mul,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at h
  rw [show x+(u-x) = u by ring, show z+(v-z) = v by ring] at h
  rw [phi,phi,energy,energy,grad,grad,add_comm (z^2) (x^2)]
  linarith only [h]

theorem average {ι : Type*} [Fintype ι] {x z : ℝ} (hd : x^2+z^2 < 1)
    (w u v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hx : ∑ i, w i*u i = x) (hz : ∑ i, w i*v i = z) (hb : ∀ i, u i^2+v i^2 ≤ 1) :
    -(kappa*((∑ i, w i*u i^2)-x^2)) ≤ 2*((∑ i, w i*phi (u i) (v i))-phi x z) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (fixed_support hd (hb i)) (hw i))
  simp only [mul_add,mul_sub,mul_left_comm (w _) (grad x z),
    mul_left_comm (w _) (kappa*x),mul_left_comm (w _) (grad x z+kappa*x),
    mul_left_comm (w _) (grad z x),mul_left_comm (w _) (kappa/2),
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hm,hx,hz] at h
  linarith only [h]

end CQC.Cover.Plane.Fixed
