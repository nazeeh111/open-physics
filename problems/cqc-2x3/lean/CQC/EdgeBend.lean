import CQC.EdgeIntegral
import CQC.EdgePrice

/-! Completing a scalar square after averaging gives a sign for every second directional derivative of the reciprocal. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

variable {s t : ℝ}

def correction (s t : ℝ) := coef s t/2 + c*h t
def residue (s t : ℝ) := correction s t/2 - av 1 0 t 0 1 - c*s*h₁ t

theorem correction_estimates (p : High s t) :
    0 ≤ correction s t ∧ (1-s)*correction s t ≤ 1/2 ∧
    ((1-s)*residue s t)^2 ≤ (1/50)^2 := by
  obtain ⟨h0,h1,h2,h3,_⟩ := h_small p.2.1 p.small
  obtain ⟨b0,b1,_⟩ := low_angles p.2.1 p.small
  have i := sub_pos.mpr p.lt
  have j : 1-s ≤ 1/50 := by linarith only [p.1]
  have hp := edge_price p.1 p.2.1 p.2.2
  have hu := mul_le_mul h1 j (by linarith only [i]) (by norm_num)
  have hv := mul_le_of_le_one_left h2 p.lt.le
  have hn := mul_nonneg p.pos.le h2
  have hc : 0 ≤ correction s t := by
    unfold correction c
    linarith only [h0,p.pos_coef]
  have he : (1-s)*correction s t ≤ 1/25 := by
    unfold correction
    unfold c at hp ⊢
    linarith only [hp,hu]
  have e : -(1/2) ≤ residue s t := by
    unfold residue c
    linarith only [hc,b1,h3,hv]
  have f : residue s t ≤ correction s t/2 := by
    unfold residue c
    linarith only [b0,hn]
  refine ⟨hc,he.trans (by norm_num),?_⟩
  have hl : -(1/50) ≤ (1-s)*residue s t := by
    linarith only [mul_le_mul_of_nonneg_left e i.le,j]
  have hh : (1-s)*residue s t ≤ 1/50 := by
    linarith only [mul_le_mul_of_nonneg_left f i.le,he]
  nlinarith only [hl,hh]

theorem compensated (p : High s t) (X Y d : ℝ) :
    0 ≤ second s t X Y + 2*d*(variation s t X Y - coef s t/2*X) +
      base s t*d^2 + coef s t/4*X^2 := by
  obtain ⟨a0,a1,aq⟩ := correction_estimates p
  obtain ⟨hk,hg⟩ := coef_edge p.1 p.2.1 p.2.2
  obtain ⟨_,_,h1,h1',h2⟩ := h_small p.2.1 p.small
  have ha : (c*h₁ t)^2 ≤ (17/100)^2 := by
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num [c]) h1)
    unfold c
    linarith only [h1']
  have hb : av 2 0 t 0 1 + c*s*h₂ t ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_left h2 p.pos.le
    unfold c
    linarith only [h,p.lt,(low_angles p.2.1 p.small).2.2]
  have hc := spread_budget (sub_pos.mpr p.lt) (by linarith only [p.1])
    hk hg ha hb aq X Y d
  have hp := integrated_piece p a0 a1 X Y d
  rw [second,variation,av_scale 1,av_scale 2,pow_one]
  unfold residue correction at hc
  unfold correction at hp
  linarith only [hp,hc]

theorem square_min {G k P M X : ℝ} (hg : 0 < G) (hk : G ≤ k)
    (h : ∀ d, 0 ≤ M + 2*d*(P-k/2*X) + G*d^2 + k/4*X^2) :
    0 ≤ G*M-P^2+k*X*P := by
  have e := h (-(P-k/2*X)/G)
  have f : 0 ≤ G*M-(P-k/2*X)^2+G*(k/4)*X^2 := by
    apply (mul_nonneg hg.le e).trans_eq
    field_simp
    ring
  linarith only [f,mul_nonneg (mul_nonneg (hg.le.trans hk) (sub_nonneg.mpr hk)) (sq_nonneg X)]

theorem accel_nonpos (p : High s t) (X Y : ℝ) : accel s t X Y ≤ 0 := by
  have e : base s t ≤ coef s t := by
    rw [← coef_eq p.pos]
    exact mul_le_of_le_one_left p.pos_coef.le p.lt.le
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [p.pos])
      (square_min p.pos_base e (compensated p X Y))) (pow_pos p.pos_base _).le

end CQC.Cover.Edge
