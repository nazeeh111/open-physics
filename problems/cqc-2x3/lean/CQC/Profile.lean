import CQC.Tradeoff

/-! Consequences of the qutrit comparison, with the entropy bounds themselves
as hypotheses. Ratios are expressed without dividing by a measured information. -/
noncomputable section
namespace CQC.Tradeoff

def Comparison (r q h : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a*r + b*q ≤ weight a b * h

theorem weight_one {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (he : 3*(1-a)*(1-b)=a*b) : weight a b = 1 := by
  have hs : (a-b)^2 + 4*a*b/3 = (2-a-b)^2 := by linarith
  unfold weight
  rw [hs,Real.sqrt_sq (show 0 ≤ 2-a-b by linarith)]
  ring

theorem edge {r q h a b : ℝ} (hc : Comparison r q h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (he : 3*(1-a)*(1-b)=a*b) : a*r + b*q ≤ h := by
  simpa only [weight_one ha' hb' he,one_mul] using hc a b ha hb

theorem relative {r q h c g : ℝ} (hc : Comparison r q h)
    (h0 : 0 ≤ c) (h1 : c ≤ 1) (hg : h - r - (1-c)*q ≤ g) :
    -g ≤ (1-c)/(1+2*c)*r := by
  have hk : 0 < 1+2*c := by linarith
  have hl : 0 ≤ 3*c/(1+2*c) := by positivity
  have hu : 3*c/(1+2*c) ≤ 1 := (div_le_iff₀ hk).mpr (by linarith)
  have he : 3*(1-3*c/(1+2*c))*(1-(1-c))=3*c/(1+2*c)*(1-c) := by
    field_simp
    ring
  have hm := edge hc hl (sub_nonneg.mpr h1) hu (by linarith) he
  have heq : (1-c)/(1+2*c)=1-3*c/(1+2*c) := by
    field_simp
    ring
  rw [heq,sub_mul]
  linarith only [hg,hm]

private theorem ratio_helper {t d r q h g : ℝ} (hc : Comparison r q h)
    (hg : h - r - d*q ≤ g) (hg' : g < 0)
    (ht : 1 < t) (ht' : t < 3) (he : (3-t)^2=6*d) : q*(t^2/3) < r := by
  have hp : 0 < 2*t := by linarith
  have ha : 0 ≤ (3*t-3)/(2*t) := div_nonneg (by linarith) hp.le
  have hu : (3*t-3)/(2*t) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hb : 0 ≤ (3-t)/2 := by linarith
  have he₁ : 3*(1-(3*t-3)/(2*t))*(1-(3-t)/2)=(3*t-3)/(2*t)*((3-t)/2) := by
    have : 0 < t := by linarith
    field_simp
    ring
  have hm := edge hc ha hb hu (by linarith) he₁
  have hull : (3*t-3)/(2*t)*r+(3-t)/2*q < r+d*q := by linarith
  have step := mul_lt_mul_of_pos_left hull hp
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne'] at step
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3-t by linarith)
  have hm' : (3-t)^2*q*t=6*d*q*t := by rw [he]
  linarith only [step,hm']

theorem ratio {r q h c g : ℝ} (hc : Comparison r q h)
    (h0 : 3/4 ≤ c) (h1 : c < 1) (hg : h - r - (1-c)*q ≤ g) (hne : g < 0) :
    q * (Real.sqrt 3 - Real.sqrt (2*(1-c)))^2 < r := by
  have hv : 0 < 2*(1-c) := by linarith
  have hp := Real.sqrt_pos.mpr hv
  have hu := Real.sqrt_pos.mpr (show (0:ℝ)<3 by norm_num)
  have e : (Real.sqrt 3 * Real.sqrt (2*(1-c)))^2 = 6*(1-c) := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hv.le]
    ring
  have k := mul_pos hu hp
  let t := 3-Real.sqrt 3*Real.sqrt (2*(1-c))
  have ht : 1 < t := by
    unfold t
    nlinarith only [e,k,h0]
  have ht' : t < 3 := by unfold t; linarith
  have he : (3-t)^2 = 6*(1-c) := by unfold t; linarith only [e]
  have heq : (Real.sqrt 3-Real.sqrt (2*(1-c)))^2 = t^2/3 := by
    have hh : t = Real.sqrt 3 * (Real.sqrt 3-Real.sqrt (2*(1-c))) := by
      unfold t
      linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    rw [hh, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [heq]
  exact ratio_helper hc hg hne ht ht' he
end CQC.Tradeoff
