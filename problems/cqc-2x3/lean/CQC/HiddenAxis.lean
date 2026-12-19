import CQC.HiddenRadial

/-! Location of the sharp coefficient. Only the equation D u = 3/8
is used when choosing the minimizer. -/

open Set Filter Topology CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def dD (s : ℝ) := (1-(3-s)*D s)/(2*s*(1-s))
def dE (s : ℝ) := ((15-3*s)*D s-5)/(4*s^2)
def dAxis (s : ℝ) :=
  D s*(8*D s-3)/((1-s)*(1-2*(1-s)*D s)^2)

theorem deriv_f {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    HasDerivAt f (D s/(1-s)) s := by
  have hp := Real.sqrt_pos.mpr hs
  have he := Real.sq_sqrt hs.le
  have hd := (hasDerivAt_id' s).sqrt hs.ne'
  have h : HasDerivAt (fun x => A (Real.sqrt x))
      (1/(1-(Real.sqrt s)^2)*(1/(2*Real.sqrt s))) s :=
    (signed_deriv (by rwa [he] : (Real.sqrt s)^2 < 1)).comp s hd
  have hw := sub_pos.mpr ht
  apply HasDerivAt.congr_of_eventuallyEq ((h.div hd hp.ne').congr_deriv ?_)
  · filter_upwards [Ioi_mem_nhds hs] with t htp
    simp [f,H,(Real.sqrt_pos.mpr htp).ne']
  · unfold D
    rw [f,H,if_neg hp.ne',he]
    generalize hv : Real.sqrt s = r at hp he ⊢
    rw [← he] at hw ⊢
    field_simp
    ring

theorem deriv_D {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    HasDerivAt D (dD s) s := by
  have hd := hasDerivAt_id' s
  have hc := (hd.const_sub 1).mul (deriv_f hs ht)
  have hw := sub_pos.mpr ht
  apply ((hc.const_sub 1).div (hd.const_mul 2) (by positivity : (2:ℝ)*s ≠ 0)).congr_deriv
  unfold dD D
  field_simp
  ring

theorem deriv_E {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    HasDerivAt E (dE s) s := by
  have hd := hasDerivAt_id' s
  have hc := ((hd.const_sub 1).const_mul 3).mul (deriv_D hs ht)
  have hw := sub_pos.mpr ht
  apply ((hc.const_sub 1).div (hd.const_mul 2) (by positivity : (2:ℝ)*s ≠ 0)).congr_deriv
  unfold dD dE
  field_simp
  ring

theorem D_strict {s t : ℝ} (hs : 0 < s) (hu : s < t) (ht : t < 1) :
    D s < D t := by
  apply CQC.incOn (d := dD) hu
  · exact fun _ hz => deriv_D (hs.trans_le hz.1) (hz.2.trans_lt ht)
  intro z hz
  have hl := hs.trans hz.1
  have hr := hz.2.trans ht
  exact div_pos (strip hl hr).2.2.1 (mul_pos (by positivity) (sub_pos.mpr hr))

theorem E_strict {s t : ℝ} (hs : 0 < s) (hu : s < t) (ht : t < 1) :
    E s < E t := by
  apply CQC.incOn (d := dE) hu
  · exact fun _ hz => deriv_E (hs.trans_le hz.1) (hz.2.trans_lt ht)
  intro z hz
  have hl := hs.trans hz.1
  exact div_pos (strip hl (hz.2.trans ht)).2.2.2 (by positivity)

theorem denom_pos {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    0 < 1-2*(1-s)*D s := by
  linarith only [mul_pos hs (strip hs ht).1,(strip hs ht).2.1]

set_option maxHeartbeats 600000 in
theorem deriv_axis {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    HasDerivAt axis (dAxis s) s := by
  have hd := hasDerivAt_id' s
  have hh := deriv_D hs ht
  have hw := sub_pos.mpr ht
  have hp := denom_pos hs ht
  have hn := (hd.const_mul 4).mul (hh.pow 2)
  have hm := (((hd.const_sub 1).const_mul 2).mul hh).const_sub 1
  apply ((deriv_f hs ht).sub (hn.div hm hp.ne')).congr_deriv
  unfold dAxis dD
  field_simp
  ring

theorem root_value {s : ℝ} (hs : 0 < s) (ht : s < 1) (h : D s = 3/8) :
    axis s = optimal s := by
  have hp := sub_pos.mpr ht
  have hm : 0 < 1+3*s := by positivity
  have he : f s = (1-3*s/4)/(1-s) := by
    rw [eq_div_iff hp.ne']
    have hr := rel hs
    rw [h] at hr
    linarith only [hr]
  unfold axis optimal
  rw [h,he,show 1-2*(1-s)*(3/8) = (1+3*s)/4 by ring,div_div_eq_mul_div]
  field_simp
  ring

theorem minimum {u s : ℝ} (hu : 0 < u) (hu' : u < 1) (h : D u = 3/8)
    (hs : 0 < s) (hs' : s < 1) : optimal u ≤ axis s := by
  rw [← root_value hu hu' h]
  rcases lt_trichotomy u s with he | he | he
  · apply le_of_lt
    apply CQC.incOn (d := dAxis) he
    · exact fun _ hz => deriv_axis (hu.trans_le hz.1) (hz.2.trans_lt hs')
    intro z hz
    have h₀ := hu.trans hz.1
    have h₁ := hz.2.trans hs'
    have h₂ := D_strict hu hz.1 h₁
    exact div_pos (mul_pos (strip h₀ h₁).1 (by linarith only [h,h₂]))
      (mul_pos (sub_pos.mpr h₁) (sq_pos_of_pos (denom_pos h₀ h₁)))
  · exact le_of_eq (congrArg axis he)
  · have hn : -axis s < -axis u := by
      apply CQC.incOn (f := fun x => -axis x) (d := fun x => -dAxis x) he
      · exact fun _ hz => (deriv_axis (hs.trans_le hz.1) (hz.2.trans_lt hu')).neg
      intro z hz
      have h₀ := hs.trans hz.1
      have h₁ := hz.2.trans hu'
      have h₂ := D_strict h₀ hz.2 hu'
      exact neg_pos.mpr (div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (strip h₀ h₁).1 (by linarith only [h,h₂]))
        (mul_pos (sub_pos.mpr h₁) (sq_pos_of_pos (denom_pos h₀ h₁))))
    linarith only [hn]

end CQC.Hidden
