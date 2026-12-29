import CQC.OrbitRates
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The information of a bit that survives with probability t when
present. An explicit rare prior gives a strict test for every proposed
coefficient below t, including when t is one. -/
noncomputable section
namespace CQC.Orbit
open CQC.Entropy
set_option maxHeartbeats 2200000

def bitsLaw (p : ℝ) : Fin 2 → ℝ := ![1-p,p]

def binaryNats (p : ℝ) := entropy (bitsLaw p)

theorem binary_eq (p : ℝ) :
    binaryNats p = -((1-p)*Real.log (1-p) + p*Real.log p) := by
  simp [binaryNats,entropy,bitsLaw,Fin.sum_univ_two]

theorem binary_concave {t p : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    t*binaryNats p ≤ binaryNats (t*p) := by
  have e : t + (1-t) = 1 := by ring
  have a := Real.convexOn_mul_log.2 (show p ∈ Set.Ici (0:ℝ) from hp)
    (show (0:ℝ) ∈ Set.Ici (0:ℝ) by simp) ht (sub_nonneg.mpr ht') e
  have b := Real.convexOn_mul_log.2 (show 1-p ∈ Set.Ici (0:ℝ) from sub_nonneg.mpr hp')
    (show (1:ℝ) ∈ Set.Ici (0:ℝ) by simp) ht (sub_nonneg.mpr ht') e
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one,Real.log_one] at a b
  rw [show t*(1-p)+(1-t) = 1-t*p by ring] at b
  rw [binary_eq,binary_eq]
  linarith only [a,b]

theorem rare {t c : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hc : c < t) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      c * binaryNats p < binaryNats (t*p) - p*binaryNats t := by
  have htc := sub_pos.mpr hc
  let a := |binaryNats t|/(t-c)+1
  have ha : 0 < a := by unfold a; positivity
  let p := Real.exp (-a)
  have hp : 0 < p := Real.exp_pos _
  have hp' : p < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have u : binaryNats t < (t-c)*a := by
    unfold a
    rw [mul_add,mul_div_cancel₀ _ htc.ne']
    linarith only [le_abs_self (binaryNats t),htc]
  have v : p*a ≤ binaryNats p := by
    have k : Real.log p = -a := Real.log_exp _
    have j := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp'.le)
      (Real.log_nonpos (sub_nonneg.mpr hp'.le) (sub_le_self 1 hp.le))
    rw [binary_eq,k]
    linarith only [j]
  refine ⟨p,hp,hp',?_⟩
  linarith only [binary_concave ht.le ht' hp.le hp'.le,
    mul_lt_mul_of_pos_left u hp,mul_le_mul_of_nonneg_left v htc.le]

theorem rare_reference {t c : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 ≤ c) (hct : c < t) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ c * (-Real.log (1-p)) < -Real.log (1-t*p) := by
  let p := (t-c)/(2*t)
  have h : 2*t*p = t-c := mul_div_cancel₀ _ (by positivity)
  have hp : 0 < p := div_pos (sub_pos.mpr hct) (by positivity)
  have hp' : p < 1 := by
    unfold p
    rw [div_lt_iff₀ (by positivity : 0 < 2*t)]
    linarith only [ht,hc]
  have v : c < t*(1-p) := by linarith only [h,hct]
  have m := sub_pos.mpr hp'
  have n : 0 < 1-t*p := by nlinarith only [ht',hp,hp']
  have k := Real.log_le_sub_one_of_pos (inv_pos.mpr m)
  rw [Real.log_inv] at k
  have b : c*((1-p)⁻¹ - 1) < t*p := by
    rw [show (1-p)⁻¹ - 1 = p/(1-p) by field_simp,← mul_div_assoc,div_lt_iff₀ m]
    linarith only [mul_lt_mul_of_pos_right v hp]
  exact ⟨p,hp,hp',(mul_le_mul_of_nonneg_left k hc).trans_lt
    (b.trans_le (by linarith only [Real.log_le_sub_one_of_pos n]))⟩

end CQC.Orbit
#print axioms CQC.Orbit.binary_eq
#print axioms CQC.Orbit.binary_concave
#print axioms CQC.Orbit.rare
#print axioms CQC.Orbit.rare_reference
