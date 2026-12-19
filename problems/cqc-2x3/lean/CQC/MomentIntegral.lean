import CQC.MomentAverage
import CQC.MomentPower

/-! Exact bounds for the parameter of the mixed moment estimate and
its statement for the uniform measure. The integral bounds here use
a rational majorant in place of the article's binomial expansion. -/

open MeasureTheory
noncomputable section
namespace CQC.MomentLift

private theorem one_coordinate {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/25) :
    1 ≤ 1/(1-a) ∧ 1/(1-a) ≤ 1+(25/24)*a := by
  have h : 0 < 1-a := by linarith
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor
  · linarith
  · linarith only [mul_le_mul_of_nonneg_right ha' ha]

theorem reciprocal {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/25)
    (hb : 0 ≤ b) (hb' : b ≤ 1/25) :
    2 ≤ 1/kernel a b ∧ 1/kernel a b ≤ 2+7/2*(a+b) := by
  have h₁ : 0 < 1-a := by linarith
  have h₂ : 0 < 1-b := by linarith
  have h₃ : 0 < 1-a-b := by linarith
  have h₄ : 0 < 2-a-b := by linarith
  have he : 1/kernel a b = (1/(1-a)+1/(1-b))/(1-a-b) := by
    unfold kernel
    field_simp
    ring
  obtain ⟨hu,hv⟩ := one_coordinate ha ha'
  obtain ⟨hw,hx⟩ := one_coordinate hb hb'
  rw [he,le_div_iff₀ h₃,div_le_iff₀ h₃]
  constructor
  · linarith only [hu,hw,ha,hb]
  · have h := add_nonneg ha hb
    linarith only [hv,hx,h,mul_le_mul_of_nonneg_right (add_le_add ha' hb') h]

def lo (a : UnitPair) := 2 * powerPair 1 4 a

def hi (a : UnitPair) := lo a + 7/50 * (powerPair 2 6 a + powerPair 1 6 a)

theorem bracket {x z : ℝ} (hx : x^2 ≤ 1/25) (hz : z^2 ≤ 1/25) (a : UnitPair) :
    lo a ≤ integrand x z a ∧ integrand x z a ≤ hi a := by
  obtain ⟨hr,hr',hs,hs',hf⟩ := params a
  obtain ⟨hp,hq⟩ := reciprocal
    (mul_nonneg hr (sq_nonneg x)) ((mul_le_of_le_one_left (sq_nonneg x) hr').trans hx)
    (mul_nonneg hs (sq_nonneg z)) ((mul_le_of_le_one_left (sq_nonneg z) hs').trans hz)
  have hu := mul_le_mul_of_nonneg_left hp hf
  have hv := mul_le_mul_of_nonneg_left (hq.trans
    (show 2+7/2*(rpar a*x^2+spar a*z^2) ≤ 2+7/50*(rpar a+spar a) by
      linarith only [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hz hs])) hf
  rw [← div_eq_mul_one_div] at hu hv
  constructor
  · exact le_trans (le_of_eq (by unfold lo factor powerPair; ring)) hu
  · exact le_trans hv (le_of_eq (by unfold hi lo factor rpar spar powerPair; ring))

theorem range_average {x z : ℝ} (hx : x^2 ≤ 1/25) (hz : z^2 ≤ 1/25) :
    1/5 ≤ average (law.prod law) x z ∧ average (law.prod law) x z ≤ 13/60 := by
  have h₀ := integrable_kernel (law.prod law) (by linarith : x^2+z^2 < 1)
  have h₁ : Integrable lo (law.prod law) := (integrable_powerPair 1 4).const_mul _
  have h₂ : Integrable (fun a => powerPair 2 6 a + powerPair 1 6 a) (law.prod law) :=
    (integrable_powerPair 2 6).add (integrable_powerPair 1 6)
  have h₃ : Integrable hi (law.prod law) := h₁.add (h₂.const_mul (7/50:ℝ))
  have hu := integral_mono h₁ h₀ (fun a => (bracket hx hz a).1)
  have hv := integral_mono h₀ h₃ (fun a => (bracket hx hz a).2)
  have hl : (∫ a, lo a ∂law.prod law) = 1/5 := by
    unfold lo
    rw [integral_const_mul,square_power]
    norm_num
  have hh : (∫ a, hi a ∂law.prod law) = 13/60 := by
    unfold hi
    rw [integral_add h₁ (h₂.const_mul (7/50:ℝ)),hl,integral_const_mul,
      integral_add (integrable_powerPair 2 6) (integrable_powerPair 1 6),
      square_power,square_power]
    norm_num
  rw [hl] at hu
  rw [hh] at hv
  exact ⟨hu,hv⟩

def gamma (x z : ℝ) := x^2 * average (law.prod law) x z

theorem bounds {x z : ℝ} (hx : x^2 ≤ 1/25) (hz : z^2 ≤ 1/25) :
    x^2/5 ≤ gamma x z ∧ gamma x z ≤ 87/10000 := by
  obtain ⟨ha,hb⟩ := range_average hx hz
  unfold gamma
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg x)]
  · linarith only [hx,mul_le_mul_of_nonneg_left hb (sq_nonneg x)]

theorem uniform {ι : Type*} [Fintype ι] {x z : ℝ} (Q : BiasSum.Table ι x z)
    (h : ∀ i, Q.u i ^ 2 + Q.v i ^ 2 < 1)
    (hx : x^2 ≤ 1/25) (hz : z^2 ≤ 1/25) :
    x^2/5 ≤ gamma x z ∧ gamma x z ≤ 87/10000 ∧
    2*gamma x z*z*Q.gap moment ≤ Q.gap (realTerm (law.prod law)) :=
  ⟨(bounds hx hz).1,(bounds hx hz).2,mixed_moment _ Q h hx hz⟩

end CQC.MomentLift
