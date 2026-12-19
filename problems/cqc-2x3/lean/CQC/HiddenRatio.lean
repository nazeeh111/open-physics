import CQC.HiddenTwo
import CQC.HiddenRoot

/-! Monotonicity of the scalar quotients used in the rectangles. -/

noncomputable section
namespace CQC.Hidden

theorem e_floor {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    2/5 ≤ eL s := by
  have h := sub_nonneg.mpr ht
  have hid (t : ℝ) : 5*elo t-8*ql t =
      (1-t)*(80640+1330560*t+2416560*t^2+548040*t^3) := by
    unfold elo ql pol
    ring
  have hpos : 0 ≤ 5*elo (1-s)-8*ql (1-s) := by
    rw [hid,sub_sub_cancel]
    positivity
  unfold eL
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 5) (mul_pos (by norm_num) (ql_pos h))]
  linarith only [hpos]

theorem d_ceil {s : ℝ} (ht : s ≤ 1) : dU s ≤ 1/2 := by
  have h := sub_nonneg.mpr ht
  unfold dU
  rw [div_le_div_iff₀ (mul_pos (by norm_num) (ql_pos h)) (by norm_num : (0:ℝ) < 2)]
  unfold dup ql pol
  linarith only [h,pow_nonneg h 2,pow_nonneg h 3,pow_nonneg h 4]

theorem av_mono {p P d D e E : ℝ} (hp : 0 ≤ p) (h : p ≤ P) (hP : P ≤ 1)
    (hd : d ≤ D) (he : e ≤ E) (hc : D ≤ 2*E) : av p d e ≤ av P D E := by
  unfold av
  linarith only [mul_nonneg (sub_nonneg.mpr (h.trans hP)) (sub_nonneg.mpr hd),
    mul_nonneg hp (sub_nonneg.mpr he),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hc)]

theorem xx_mono {p P d D e E : ℝ} (hp : 0 ≤ p) (h : p ≤ P) (hP : P ≤ 1)
    (hd : 0 < d) (hd' : d ≤ D) (he : 0 < e) (he' : e ≤ E) (hc : D ≤ 2*e) :
    xx P d E ≤ xx p D e := by
  have h₀ := hp.trans h
  have hd₀ := hd.trans_le hd'
  have he₀ := he.trans_le he'
  have ha := av_pos h₀ hP hd he₀
  have hb := av_pos h₀ hP hd₀ he₀
  unfold xx
  refine le_trans (b := D^2/av P D E) ?_ (div_le_div_of_nonneg_left
    (sq_nonneg _) (av_pos hp (h.trans hP) hd₀ he)
    (av_mono hp h hP le_rfl he' (by linarith only [hc,he'])))
  rw [div_le_div_iff₀ ha hb]
  unfold av
  have h₁ : 0 ≤ (1-P)*d*D*(D-d) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hP) hd.le) hd₀.le) (sub_nonneg.mpr hd')
  linarith only [h₁,mul_nonneg (mul_nonneg h₀ he₀.le)
    (sub_nonneg.mpr (pow_le_pow_left₀ hd.le hd' 2))]

theorem yy_mono {p P d D e E : ℝ} (hp : 0 ≤ p) (h : p ≤ P) (hP : P ≤ 1)
    (hd : 0 < d) (hd' : d ≤ D) (he : 0 < e) (he' : e ≤ E) (hc : D ≤ 2*E) :
    yy P d e ≤ yy p D E := by
  have h₀ := hp.trans h
  have hd₀ := hd.trans_le hd'
  have he₀ := he.trans_le he'
  have ha := av_pos h₀ hP hd he
  have hb := av_pos h₀ hP hd₀ he₀
  unfold yy
  refine le_trans (b := D*E/av P D E) ?_ (div_le_div_of_nonneg_left
    (mul_pos hd₀ he₀).le (av_pos hp (h.trans hP) hd₀ he₀)
    (av_mono hp h hP le_rfl le_rfl hc))
  rw [div_le_div_iff₀ ha hb]
  unfold av
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hP) hd.le) hd₀.le)
    (sub_nonneg.mpr he'),mul_nonneg (mul_nonneg (mul_nonneg h₀ he.le) he₀.le)
    (sub_nonneg.mpr hd')]

theorem av_D {s : ℝ} (h : 0 < s) : av s (D s) (E s) = 1-2*(1-s)*D s := by
  unfold av E
  rw [mul_div_cancel₀ _ (show 2*s ≠ 0 by positivity)]
  ring

theorem axis_low {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    fL s-4*s*xx s (dU s) (eL s) ≤ axis s := by
  have hd := (strip hs ht).1
  have hd' := (d_bounds hs ht).2
  have he := eL_pos ht.le
  have he' := (e_bounds hs ht).1
  have hq : dU s ≤ 2*eL s := by linarith only [d_ceil ht.le,e_floor hs.le ht.le]
  have h := xx_mono hs.le le_rfl ht.le hd hd' he he' hq
  unfold axis
  rw [← av_D hs, mul_div_assoc]
  exact sub_le_sub (f_bounds hs.le ht).1 (mul_le_mul_of_nonneg_left h (by positivity))

end CQC.Hidden
