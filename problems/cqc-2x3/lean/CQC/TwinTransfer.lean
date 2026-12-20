import CQC.TwinLoss

/-! Scalar consequences of the estimated moments for both marginal ranks. -/

noncomputable section
namespace CQC.Twin

def reserve (t : ℝ) :=
  (1-10^5*t)/65536-1/10^7-10^12*t-18*(1/10^10+10^5*t)

theorem small_ratio {w t : ℝ} (hw : 2^1000*w ≤ t) (ht : t ≤ 1) :
    w ≤ 1/10^300 := by
  have h : (10:ℝ)^300 ≤ 2^1000 := by norm_num
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 10^300)]
  by_cases e : 0 ≤ w
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h e).trans (hw.trans ht)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge e) (by positivity)).trans zero_le_one

theorem reserve_bound {t : ℝ} (h : t ≤ 1/10^30) : 1/10^5 ≤ reserve t := by
  unfold reserve
  linarith only [h]

theorem small_flag {t p : ℝ} (ht : 0 ≤ t) (h : t ≤ 1/10^30)
    (hp : 99/100 ≤ p) :
    p*t/500 ≤ p*t/400-2*10^19*t^2 := by
  have hh : 2*10^19*t ≤ p/2000 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hh ht]

theorem column_bound (k A B s : ℝ) (hk : 0 ≤ k) (hk' : k < 650) (hs : B^2 ≤ s) :
    k*(A-B)^2 ≤ 650*A^2+(650*k/(650-k))*s := by
  have hp : 0 < 650-k := sub_pos.mpr hk'
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,← mul_assoc (650-k) (650*k/(650-k)) s,mul_div_cancel₀ _ hp.ne']
  linarith only [sq_nonneg ((650-k)*A+k*B),mul_le_mul_of_nonneg_left hs hk]

def coeff (e : ℝ) := 4*(1+1/10^10)/e
def price (k m : ℝ) := 650*k/(650-k)*(m+13/100)^2 + 66/100*k

inductive Band : ℝ → ℝ → ℝ → Prop
  | low : Band (30/1000) (141/100) 264
  | mid : Band (60/1000) (197/100) 257
  | high : Band (150/1000) (503/100) 674

theorem price_bound {ε m q : ℝ} (h : Band ε m q) :
    0 ≤ coeff ε ∧ coeff ε < 650 ∧ 0 ≤ price (coeff ε) m ∧
      q + 79/100*price (coeff ε) m < 1300 := by
  cases h <;> norm_num [coeff,price]

theorem price_apply {ε m q e : ℝ} (h : Band ε m q) (he : e ≤ 79/100) :
    q+e*price (coeff ε) m ≤ 1300 := by
  obtain ⟨_,_,h₀,h₁⟩ := price_bound h
  linarith only [h₁,mul_le_mul_of_nonneg_right he h₀]

theorem plane_transfer {G L J P e D F V U : ℝ}
    (he : 0 ≤ e)
    (hG : L+e*(J-P) ≤ 2*G)
    (hL : D ≤ L)
    (hJ : F ≤ J)
    (hP : P ≤ V)
    (hplane : e/65536*U ≤ D+e*(F-V)) :
    e/65536*U ≤ 2*G := by
  linarith only [hG,hL,hplane,mul_le_mul_of_nonneg_left hJ he,
    mul_le_mul_of_nonneg_left hP he]

set_option maxHeartbeats 900000 in
theorem lift_transfer {G L J P e D F V U t p W q A R b a : ℝ}
    (he : 0 ≤ e) (ht : 0 ≤ t) (ht' : t ≤ 1/10^30) (hp : 99/100 ≤ p)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hq : 0 ≤ q)
    (hG : L+e*(J-P) ≤ 2*G)
    (hL : (1-10^5*t)*p*D+(1386-b)*q ≤ L)
    (hJ : p*(F-(1/10^7)*U)+p*t*W/400+650*A ≤ J)
    (hP : P ≤ (1+1/10^10)*p*V + R + 2*10^19*t^2*W)
    (hR : R ≤ 650*A+a*q)
    (hprice : b+e*a ≤ 1300)
    (hF : -(10^7)*U ≤ F)
    (hV : V ≤ 18*U)
    (hplane : e/65536*U ≤ D+e*(F-V)) :
    86*q+e*p*(t*W/500+(1/10^5)*U) ≤ 2*G := by
  have hp' : 0 ≤ p := by linarith
  have h₀ : 0 ≤ (1-10^5*t)*p := mul_nonneg (by linarith) hp'
  have s₁ := mul_le_mul_of_nonneg_left hplane h₀
  have s₂ := mul_le_mul_of_nonneg_right hprice hq
  have s₃ := mul_le_mul_of_nonneg_left hF (show 0 ≤ e*p*10^5*t by positivity)
  have s₄ := mul_le_mul_of_nonneg_left hV (show 0 ≤ e*p*(1/10^10+10^5*t) by positivity)
  have s₅ := mul_le_mul_of_nonneg_left (reserve_bound ht') (show 0 ≤ e*p*U by positivity)
  unfold reserve at s₅
  have s₆ := mul_le_mul_of_nonneg_left (small_flag ht ht' hp) (show 0 ≤ e*W by positivity)
  linarith only [hG,hL,s₁,s₂,s₃,s₄,s₅,s₆,mul_le_mul_of_nonneg_left hJ he,
    mul_le_mul_of_nonneg_left hP he,mul_le_mul_of_nonneg_left hR he]

theorem zero_case {d e p t u f : ℝ} (hd : 0 ≤ d) (he : 0 < e)
    (hp : 0 < p) (ht : 0 < t) (hu : 0 ≤ u) (hf : 0 ≤ f)
    (h : 86*d+e*p*(t*f/500+(1/10^5)*u) ≤ 0) :
    d = 0 ∧ u = 0 ∧ f = 0 := by
  have h₁ : d = 0 := by
    by_contra hne
    have : 0 < d := hd.lt_of_ne (Ne.symm hne)
    exact (not_lt.mpr h) (by positivity)
  have h₂ : u = 0 := by
    by_contra hne
    have : 0 < u := hu.lt_of_ne (Ne.symm hne)
    exact (not_lt.mpr h) (by positivity)
  have h₃ : f = 0 := by
    by_contra hne
    have : 0 < f := hf.lt_of_ne (Ne.symm hne)
    exact (not_lt.mpr h) (by positivity)
  exact ⟨h₁,h₂,h₃⟩

end CQC.Twin
