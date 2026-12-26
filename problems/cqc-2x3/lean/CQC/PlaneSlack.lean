import CQC.PlaneSupport
import CQC.PlaneWindow

/-! Moving the supporting point a certified distance gives a uniform
quadratic remainder. This applies to the entire closed disk. -/
noncomputable section
namespace CQC.Cover.Plane
open CQC.Hidden CQC.MomentLift Set

theorem line_deriv (x u t : ℝ) : HasDerivAt (line x u) (u-x) t := by
  apply (((hasDerivAt_id' t).mul_const (u-x)).const_add x).congr_deriv
  ring

theorem derivative_phi {X Z : ℝ → ℝ} {a b t : ℝ}
    (hx : HasDerivAt X a t) (hz : HasDerivAt Z b t)
    (hl : 0 < X t ^ 2 + Z t ^ 2) (hd : X t ^ 2 + Z t ^ 2 < 1) :
    HasDerivAt (fun r => phi (X r) (Z r)) (grad (X t) (Z t)*a+grad (Z t) (X t)*b) t := by
  have hr := (deriv_energy hl hd).comp t ((hx.pow 2).add (hz.pow 2))
  have h1 : X t^2 < 1 := by linarith only [hd,sq_nonneg (Z t)]
  have h2 : Z t^2 < 1 := by linarith only [hd,sq_nonneg (X t)]
  apply (((hr.div_const 2).sub ((deriv_g h1).comp t hx)).sub
    ((deriv_g h2).comp t hz)).congr_deriv
  simp only [Function.comp_apply,grad,Nat.cast_ofNat,add_comm (Z t ^ 2) (X t ^ 2)]
  ring

theorem moving {x z u v t : ℝ} (hl : 0 < line x u t ^ 2 + line z v t ^ 2)
    (hd : line x u t ^ 2 + line z v t ^ 2 < 1) :
    HasDerivAt (fun r => tangent (line x u r) (line z v r) u v)
      ((1-t)*curvature (line x u t) (line z v t) (u-x) (v-z)) t := by
  have hx := line_deriv x u t
  have hz := line_deriv z v t
  have a := (derivative_grad hx hz hl hd).mul (hx.const_sub u)
  have b := (derivative_grad hz hx (by rwa [add_comm]) (by rwa [add_comm])).mul (hz.const_sub v)
  apply (((derivative_phi hx hz hl hd).add a).add b).congr_deriv
  dsimp only
  rw [curvature,show u - line x u t = (1-t)*(u-x) by unfold line; ring,
    show v - line z v t = (1-t)*(v-z) by unfold line; ring]
  ring

theorem line_rate {x z u v r m : ℝ} (h : Window x z r m)
    (hd : x^2+z^2 < 1) (hu : u^2+v^2 ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 r) :
    m*mixed x z (u-x) (v-z) ≤
    (1-t)*curvature (line x u t) (line z v t) (u-x) (v-z) := by
  obtain ⟨ha,hb,hc,_,he,hj⟩ := h.along hd hu ht.1 ht.2
  have hm : 0 < m := pos_of_mul_pos_right
    ((by norm_num : (0:ℝ) < 2/100000000000000).trans_le h.slack) h.step.le
  have hx : 0 ≤ mixed x z (u-x) (v-z) := by unfold mixed; positivity
  have h1 : 0 ≤ mixed (line x u t) (line z v t) (u-x) (v-z) := by unfold mixed; positivity
  have h2 := curvature_bound (by positivity) hc (by linarith only [he,hm]) (u-x) (v-z)
  have h3 : 2*m*(99/100)^2*mixed x z (u-x) (v-z) ≤
      curvature (line x u t) (line z v t) (u-x) (v-z) := by
    refine le_trans ?_ h2
    linarith only [mul_le_mul_of_nonneg_left hj hm.le,
      mul_le_mul_of_nonneg_right he h1]
  have hl : 1 ≤ (1-t)*(2*(99/100)^2) := by linarith only [ht.2,h.tiny]
  linarith only [mul_le_mul_of_nonneg_left h3 (by linarith only [ht.2,h.tiny] : 0 ≤ 1-t),
    mul_le_mul_of_nonneg_right hl (mul_nonneg hm.le hx)]

theorem slack {a b x z u v : ℝ} (h : Margin.margin a b)
    (hx : a ≤ x) (hz : b ≤ z) (hd : x^2+z^2 < 1) (hu : u^2+v^2 ≤ 1) :
    tangent x z u v + 2/100000000000000 * mixed x z (u-x) (v-z) ≤ phi u v := by
  obtain ⟨r,m,hr⟩ := window_of_margin h hx hz
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivAt (fun t => tangent (line x u t) (line z v t) u v)
        ((1-t)*curvature (line x u t) (line z v t) (u-x) (v-z)) t := by
    obtain ⟨a1,b1,e,_⟩ := hr.along hd hu ht.1 ht.2
    exact moving (by positivity) e
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope _ _ hr.step
    (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
    (fun t ht => hdiff t (Ioo_subset_Icc_self ht))
  have l := line_rate hr hd hu (Ioo_subset_Icc_self ht)
  rw [e,sub_zero,le_div_iff₀ hr.step,show line x u 0 = x by simp [line],
    show line z v 0 = z by simp [line]] at l
  have hn : 0 ≤ mixed x z (u-x) (v-z) := by unfold mixed; positivity
  obtain ⟨h1,h2,h3,h4,_⟩ := hr.along hd hu hr.step.le le_rfl
  linarith only [l,mul_le_mul_of_nonneg_right hr.slack hn,support h1 h2 h3 h4 hu]

end CQC.Cover.Plane
