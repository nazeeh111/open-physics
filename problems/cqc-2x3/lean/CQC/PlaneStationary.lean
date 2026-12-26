import CQC.PlaneHessian
import CQC.PlaneLevel

/-! Injectivity of the gradient in the strictly ordered sector. Along
a level of the first component, positive curvature makes the second
component decrease wherever it exceeds the first. -/
noncomputable section
namespace CQC.Cover.Plane
open Set CQC.Hidden CQC.MomentLift

theorem derivative_grad {X Z : ℝ → ℝ} {a b t : ℝ}
    (hx : HasDerivAt X a t) (hz : HasDerivAt Z b t)
    (hl : 0 < X t ^ 2 + Z t ^ 2) (hd : X t ^ 2 + Z t ^ 2 < 1) :
    HasDerivAt (fun r => grad (X r) (Z r)) (variation (X t) (Z t) a b) t := by
  have h1 : X t^2 < 1 := by linarith only [hd,sq_nonneg (Z t)]
  have h2 : HasDerivAt f (fp (X t^2 + Z t^2)) (X t^2 + Z t^2) := deriv_f hl hd
  have hr := h2.comp t ((hx.pow 2).add (hz.pow 2))
  apply ((hx.mul hr).sub ((signed_deriv h1).comp t hx)).congr_deriv
  simp only [variation,Function.comp_apply,Nat.cast_ofNat]
  ring

theorem derivative_height {x z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (hd : x^2+z^2 < 1) :
    ∃ b, HasDerivAt (height (grad x z)) b x ∧ variation x z 1 b = 0 := by
  have hs : 0 < x^2+z^2 := by positivity
  have hx1 : x^2 < 1 := by linarith only [hd,sq_nonneg z]
  have hp := fp_pos hs hd
  let q := (1/(1-x^2)-f (x^2+z^2))/x
  have hq : HasDerivAt (demand (grad x z)) q x := by
    apply (((signed_deriv hx1).const_add (grad x z)).div (hasDerivAt_id' x) hx.ne').congr_deriv
    unfold q grad
    field_simp
    ring
  have hi : HasDerivAt radiusOf (fp (x^2+z^2))⁻¹ (demand (grad x z) x) := by
    rw [demand_at hx]
    exact inverse_deriv hs hd
  have hr := (hi.comp x hq).sub ((hasDerivAt_id' x).pow 2)
  have he : (radiusOf ∘ demand (grad x z)) x - x^2 = z^2 := by
    rw [Function.comp_apply,demand_at hx, recover_radius hs hd,add_sub_cancel_left]
  have hroot := hr.sqrt (show (radiusOf ∘ demand (grad x z)) x - x^2 ≠ 0 by
    rw [he]; exact (sq_pos_of_pos hz).ne')
  refine ⟨_,hroot,?_⟩
  dsimp only
  rw [he,Real.sqrt_sq hz.le,variation]
  unfold q
  have h1 := sub_pos.mpr hx1
  field_simp
  ring

theorem derivative_sign {x z b : ℝ} (hs : Sector x z) (h : variation x z 1 b = 0) :
    variation z x b 1 < 0 := by
  have hu := curve_positive (a := 1) (b := 0) hs (.inl one_ne_zero)
  rw [curvature,one_mul,zero_mul,add_zero] at hu
  have hb : b < 0 := by
    by_contra! hn
    have hx := hs.lo
    have hz := hs.lo.trans hs.lt
    have hf := fp_pos (by positivity) hs.disk
    unfold variation at h hu
    linarith only [h,hu,mul_nonneg (mul_nonneg (mul_nonneg
      (show (0:ℝ) ≤ 2 by norm_num) hf.le) hx.le) (mul_nonneg hz.le hn)]
  have he := curve_positive (a := 1) (b := b) hs (.inl one_ne_zero)
  rw [curvature,h,mul_zero,zero_add] at he
  exact neg_of_mul_pos_right he hb.le

theorem uniqueness_lt {x z u v : ℝ} (hl : Sector x z) (hr : Sector u v)
    (h : x < u) (he : grad x z = grad u v) : grad v u < grad z x := by
  let q := fun t => grad (height (grad x z) t) t
  have a : q x = grad z x := by
    unfold q
    rw [height_at hl.lo (hl.lo.trans hl.lt) hl.disk]
  have c : q u = grad v u := by
    unfold q
    rw [he,height_at hr.lo (hr.lo.trans hr.lt) hr.disk]
  rw [← c,← a]
  apply descent (p := grad x z) h (by rw [c,he]; exact hr.order)
  intro t ht
  obtain ⟨htp,hz,hd,hp⟩ := same_height hl hr he ht
  obtain ⟨b,hb,h0⟩ := derivative_height htp (htp.trans hz) hd
  rw [hp] at hb
  refine ⟨_,derivative_grad hb (hasDerivAt_id' t) (by positivity)
    (by rw [add_comm]; exact hd),?_⟩
  intro h
  exact derivative_sign ⟨htp,hz,hd,hp.trans_lt h⟩ h0

theorem unique_stationary {x z u v : ℝ} (hl : Sector x z) (hr : Sector u v)
    (he : grad x z = grad u v) (hf : grad z x = grad v u) : u = x ∧ v = z := by
  rcases lt_trichotomy x u with h|h|h
  · exact False.elim ((uniqueness_lt hl hr h he).ne hf.symm)
  · subst u
    refine ⟨rfl,?_⟩
    calc
      v = height (grad x v) x := (height_at hr.lo (hr.lo.trans hr.lt) hr.disk).symm
      _ = z := by rw [← he,height_at hl.lo (hl.lo.trans hl.lt) hl.disk]
  exact False.elim ((uniqueness_lt hr hl h he.symm).ne hf)

end CQC.Cover.Plane
