import CQC.HiddenDisk

/-! A directional estimate for the reciprocal in Appendix C. The cost of the angular direction is paid by the second moment of a uniform parameter. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

def c : ℝ := 79/100

theorem quadratic {a b d : ℝ} (ha : 0 < a) (h : b^2 ≤ a*d) (x y : ℝ) :
    0 ≤ a*x^2 + 2*b*x*y + d*y^2 := by
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [sq_nonneg (a*x+b*y), mul_le_mul_of_nonneg_right h (sq_nonneg y)]

theorem scale_r {r : ℝ} (hr : 49/50 ≤ r) (ht : r < 1) :
    0 < D r ∧ D r ≤ 1/2 ∧ 12/25 ≤ E r := by
  have h : 0 < r := by linarith
  have l := strip h ht
  refine ⟨l.1,l.2.1.le,?_⟩
  rw [E,le_div_iff₀ (by positivity)]
  linarith only [ht,hr,mul_le_mul_of_nonneg_left l.2.1.le (sub_nonneg.mpr ht.le)]

theorem radial_piece {δ r a : ℝ} (hr : 49/50 ≤ r) (hr' : r < 1)
    (hd : 1-r ≤ δ) (ha : 0 ≤ a) (ha' : δ*a ≤ 1/2) (X d : ℝ) :
    3/100 * (X/δ)^2 - 6/5*d^2 ≤ fpp r/2*X^2 + 2*d*(fp r-a)*X := by
  have e := sub_pos.mpr hr'
  have hδ := e.trans_le hd
  obtain ⟨p,q,g⟩ := scale_r hr hr'
  have lo : -(1/2) ≤ D r - (1-r)*a := by
    linarith only [p,ha',mul_le_mul_of_nonneg_right hd ha]
  have hi : D r - (1-r)*a ≤ 1/2 := by linarith only [q,mul_nonneg e.le ha]
  have b2 : (D r - (1-r)*a)^2 ≤ 21/100*(6/5) := by
    nlinarith only [lo,hi]
  have j : (X/δ)^2 ≤ (X/(1-r))^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos e)
      (pow_le_pow_left₀ e.le hd 2)
  have id : fpp r/2*X^2 + 2*d*(fp r-a)*X =
      E r/2*(X/(1-r))^2 + 2*(D r-(1-r)*a)*(X/(1-r))*d := by
    unfold fp fpp
    field_simp
    ring
  rw [id]
  linarith only [j,quadratic (by norm_num) b2 (X/(1-r)) d,
    mul_le_mul_of_nonneg_right g (sq_nonneg (X/(1-r)))]

theorem spread_budget {δ a b k q g : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1/50) (hk : 71/50 ≤ k) (hg : 139/100 ≤ g)
    (ha : a^2 ≤ (17/100)^2) (hb : b ≤ 1/4)
    (hq : (δ*q)^2 ≤ (1/50)^2) (X Y d : ℝ) :
    0 ≤ 3/100*((X^2+X*Y+Y^2/3)/δ^2) - 6/5*d^2 +
      g*d^2 + 2*d*q*Y + k/4*X^2 - a*X*Y - b*Y^2 := by
  have c₁ : 0 ≤ k/4*X^2 - a*X*Y + 1/20*Y^2 := by
    have he : (-a/2)^2 ≤ k/4*(1/20) := by linarith only [ha,hk]
    linarith only [quadratic (by linarith only [hk]) he X Y]
  have c₂ : 0 ≤ 11/5000*(Y/δ)^2 + 2*d*q*Y + 19/100*d^2 := by
    have he : (δ*q)^2 ≤ 11/5000*(19/100) := by linarith only [hq]
    have h := quadratic (by norm_num) he (Y/δ) d
    rw [show 2*(δ*q)*(Y/δ)*d = 2*d*q*Y by field_simp; ring] at h
    exact h
  have c₃ : 1/400*(Y/δ)^2 ≤ 3/100*((X^2+X*Y+Y^2/3)/δ^2) := by
    rw [div_pow,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg (2*X+Y)]) (sq_nonneg _)
  have c₄ : (1/20+b)*Y^2 ≤ 3/10000*(Y/δ)^2 := by
    have hj : (1/20+b)*δ^2 ≤ 3/10000 := by
      linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg δ),sq_le_sq₀ hd.le
        (by norm_num : (0:ℝ) ≤ 1/50) |>.mpr hd']
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hd)]
    linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg Y)]
  linarith only [c₁,c₂,c₃,c₄,mul_le_mul_of_nonneg_right hg (sq_nonneg d)]

end CQC.Cover.Edge
