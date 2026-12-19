import CQC.HiddenCell

/-! The second rectangle test uses the exact minimum on the
horizontal axis, including a rectangle containing the minimizer. -/

noncomputable section
namespace CQC.Hidden

theorem axis_rising {s t : ℝ} (hs : 0 < s) (h : s ≤ t) (ht : t < 1)
    (hw : 3/8 ≤ D s) : axis s ≤ axis t := by
  rcases h.eq_or_lt with e|h
  · rw [e]
  apply le_of_lt
  apply CQC.incOn (d := dAxis) h
  · exact fun _ hx => deriv_axis (hs.trans_le hx.1) (hx.2.trans_lt ht)
  intro x hx
  have h₀ := hs.trans hx.1
  have h₁ := hx.2.trans ht
  have h₂ := D_strict hs hx.1 h₁
  exact div_pos (mul_pos (strip h₀ h₁).1 (by linarith only [hw,h₂]))
    (mul_pos (sub_pos.mpr h₁) (sq_pos_of_pos (denom_pos h₀ h₁)))

theorem axis_falling {s t : ℝ} (hs : 0 < s) (h : s ≤ t) (ht : t < 1)
    (hw : D t ≤ 3/8) : axis t ≤ axis s := by
  rcases h.eq_or_lt with e|h
  · rw [e]
  have hn : -axis s < -axis t := by
    apply CQC.incOn (f := fun x => -axis x) (d := fun x => -dAxis x) h
    · exact fun _ hx => (deriv_axis (hs.trans_le hx.1) (hx.2.trans_lt ht)).neg
    intro x hx
    have h₀ := hs.trans hx.1
    have h₁ := hx.2.trans ht
    have h₂ := D_strict h₀ hx.2 ht
    exact neg_pos.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (strip h₀ h₁).1 (by linarith only [hw,h₂]))
      (mul_pos (sub_pos.mpr h₁) (sq_pos_of_pos (denom_pos h₀ h₁))))
  linarith only [hn]

def ratioPart (p s : ℝ) :=
  4*(1-p)*D s*(D s)^2/(av s (D s) (E s)*av p (D s) (E s))

theorem refine_id {p b s : ℝ} (hs : 0 < s) (ht : s < 1)
    (hb : 0 < b) (he : s = rad2 p b) (hc : 0 < av p (D s) (E s)) (c : ℝ) :
    remR c p b s = axis s-c+b*(ratioPart p s-c*(f b-1)/b) := by
  have hw : 0 < av s (D s) (E s) := by rw [av_D hs]; exact denom_pos hs ht
  have ha : s*av p (D s) (E s)-p*av s (D s) (E s) = b*(1-p)*D s := by
    unfold av
    unfold rad2 at he
    linear_combination D s*he
  unfold remR axis xx ratioPart
  rw [← av_D hs]
  field_simp
  linear_combination 4*(D s)^2*av p (D s) (E s)*av s (D s) (E s)*b*ha

theorem center_le {s c : ℝ} (hs : 0 < s) (ht : s < 1) (hc : c ≤ cb) :
    Rect.center s ≤ axis s-c := by
  unfold Rect.center
  linarith only [axis_low hs ht,hc]

namespace InBox
variable {W : Rect} {p b : ℝ} (H : InBox W p b)
include H

theorem near_bound {c : ℝ} (hc : c ≤ cb) (ha : c ≤ axis (rad2 p b)) :
    W.near ≤ axis (rad2 p b)-c := by
  unfold Rect.near
  refine max_le (sub_nonneg.mpr ha) (max_le ?_ ?_)
  · split
    · rename_i hd
      have h : 0 < W.s := by
        rcases H.s0.eq_or_lt with he|he
        · have hx : dL 0 = 1/3 := by norm_num [dL,dlo,quo,pol]
          unfold Rect.d at hd
          rw [← he,hx] at hd
          norm_num at hd
        exact he
      have hr := axis_rising h H.sL H.sH (le_trans hd (d_bounds h H.s1).1)
      exact (center_le h H.s1 hc).trans (sub_le_sub hr le_rfl)
    · exact sub_nonneg.mpr ha
  · split
    · rename_i hd
      have h := H.sP.trans_le H.tU
      have ht : W.t < 1 := by
        rcases H.t1.eq_or_lt with he|he
        · have hx : dU 1 = 1/2 := by norm_num [dU,dup,ql,pol]
          unfold Rect.D1 at hd
          rw [he,hx] at hd
          norm_num at hd
        exact he
      have hr := axis_falling H.sP H.tU ht (le_trans (d_bounds h ht).2 hd)
      exact (center_le h ht hc).trans (sub_le_sub hr le_rfl)
    · exact sub_nonneg.mpr ha

theorem av_limit : W.D1 ≤ 2*W.E1 :=
  H.du2.trans (by linarith only [H.e1.1,H.e1.2])

theorem ratio_floor :
    4*(1-W.r)*W.d*W.d^2/(av W.t W.D1 W.E1*av W.r W.D1 W.E1) ≤ ratioPart p (rad2 p b) := by
  have h₁ := H.l0.trans H.lp
  have h₂ := H.d0.trans_le H.d1.1
  have h₃ := H.e0.trans_le H.e1.1
  have h₄ := av_pos H.sP.le H.sH.le h₂ h₃
  have h₅ := av_pos h₁ H.p1.le h₂ h₃
  have h₆ := av_mono H.sP.le H.tU H.t1 H.d1.2 H.e1.2 H.av_limit
  have h₇ := av_mono h₁ H.pr H.r1 H.d1.2 H.e1.2 H.av_limit
  have h₈ := mul_le_mul h₆ h₇ h₅.le (h₄.le.trans h₆)
  have ha : 0 ≤ 4*(1-W.r) := by linarith only [H.r1]
  have hn : 4*(1-W.r)*W.d*W.d^2 ≤
      4*(1-p)*D (rad2 p b)*(D (rad2 p b))^2 := by
    have hx : 4*(1-W.r) ≤ 4*(1-p) := by linarith only [H.pr]
    exact mul_le_mul (mul_le_mul hx H.d1.1 H.d0.le (ha.trans hx))
      (pow_le_pow_left₀ H.d0.le H.d1.1 _) (sq_nonneg _) (mul_nonneg (ha.trans hx) h₂.le)
  have hp := mul_pos h₄ h₅
  unfold ratioPart
  rw [div_le_div_iff₀ (hp.trans_le h₈) hp]
  exact mul_le_mul hn h₈ hp.le
    ((mul_nonneg (mul_nonneg ha H.d0.le) (sq_nonneg _)).trans hn)

theorem slope_bound {c : ℝ} (hc : c ≤ cb) (hn : W.n < 1) :
    W.slope ≤ ratioPart p (rad2 p b)-c*(f b-1)/b := by
  have hp := H.b0.trans_le H.bn
  have hq := secant H.b0 H.bn hn
  have ht : f W.n ≤ fU W.n := (f_bounds hp.le hn).2
  have h := hq.trans (div_le_div_of_nonneg_right (sub_le_sub ht le_rfl) hp.le)
  have hl : 0 ≤ f b-1 := by
    have h₁ := f_mono le_rfl H.b0.le H.b1
    rw [show f 0 = 1 by norm_num [f,CQC.MomentLift.H]] at h₁
    exact sub_nonneg.mpr h₁
  refine sub_le_sub H.ratio_floor ?_
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul hc h (div_nonneg hl H.b0.le) (ca_pos.le.trans ca_le_cb)

theorem refined {c : ℝ} (hc : c ≤ cb) (ha : c ≤ axis (rad2 p b)) (hn : W.n < 1) :
    W.near + b*W.slope ≤ remR c p b (rad2 p b) := by
  have ha' := av_pos (H.l0.trans H.lp) H.p1.le
    (H.d0.trans_le H.d1.1) (H.e0.trans_le H.e1.1)
  rw [refine_id H.sP H.sH H.b0 rfl ha']
  exact add_le_add (H.near_bound hc ha)
    (mul_le_mul_of_nonneg_left (H.slope_bound hc hn) H.b0.le)

theorem yields {c : ℝ} (hc : ca ≤ c) (hc' : c ≤ cb)
    (ha : c ≤ axis (rad2 p b)) (hw : W.good) :
    PositiveTwo c p b (rad2 p b) := by
  have hs := H.s_bound hc hc'
  have hj := H.j_bound hc hc'
  have hp := hw.1
  have h₀ : 0 ≤ W.j := mul_nonneg (by linarith only [H.lp,H.p1] : 0 ≤ 4*(1-W.l))
    (le_max_of_le_left (sq_nonneg _))
  have hR : b*W.j ≤ remR c p b (rad2 p b)*W.S := by
    rcases hw.2 with hm|⟨hn,hr⟩
    · exact (mul_le_mul_of_nonneg_right H.bn h₀).trans (hm.le.trans
        (mul_le_mul_of_nonneg_right (H.r_bound hc') hp.le))
    · have hg := line_endpoint (u := 0) (v := W.slope*W.S-W.j) H.mb H.bn
      simp only [zero_add] at hg
      have hh := hr.trans (add_le_add le_rfl hg)
      linarith only [hh,mul_le_mul_of_nonneg_right (H.refined hc' ha hn) hp.le]
  have hr := nonneg_of_mul_nonneg_left ((mul_nonneg H.b0.le h₀).trans hR) hp
  exact ⟨hp.trans_le hs,hj.trans (hR.trans (mul_le_mul_of_nonneg_left hs hr))⟩

end InBox
end CQC.Hidden
