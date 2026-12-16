import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite spectral and information inequalities in
"The low-temperature pressure exponent and the vacuum spectrum".
The polynomial approximation, Hilbert space arguments, thermodynamic
limits and applicability to Yang--Mills theory are external.
-/

namespace DilutePressure

/-- A polynomial minorant on positive energies has the needed sign
also on negative transfers, where the heat eigenvalue exceeds one. -/
theorem signed_band {α β : ℝ} (q : ℝ → ℝ) (hα : 0 ≤ α) (hab : α ≤ β) (hβ : β ≤ 1)
    (hq : ∀ x, 0 ≤ x → x ≤ 1 → (x-α)*(β-x)*(q x)^2 ≤ 2) (x : ℝ) :
    (x-α)*(β-x)*(q x)^2 ≤ if α < x ∧ x < β then (2:ℝ) else 0 := by
  split
  · next h => exact hq x (hα.trans h.1.le) (h.2.le.trans hβ)
  · next h =>
      push_neg at h
      apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      by_cases hl : α < x
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) (sub_nonpos.mpr (h hl))
      · by_cases hr : x ≤ β
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hl)) (sub_nonneg.mpr hr)
        · exact False.elim (hr ((not_lt.mp hl).trans hab))

/-- Scalar Gibbs inequality, allowing a zero numerator. -/
theorem log_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x-y ≤ x * (Real.log x - Real.log y) := by
  rcases hx.eq_or_lt with he|h
  · rw [← he]
    simpa using hy.le
  have hl := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne'] at hl
  have hh := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hh
  linarith only [hh]

noncomputable def kl (u v : ℝ) : ℝ :=
  u * (Real.log u - Real.log v) + (1-u)*(Real.log (1-u)-Real.log (1-v))

theorem kl_nonneg {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v < 1) :
    0 ≤ kl u v := by
  unfold kl
  linarith only [log_cost hu hv, log_cost (sub_nonneg.mpr hu') (sub_pos.mpr hv')]

private theorem active_cost {u q p : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hq : 0 < q) (hq' : q < 1) (hp : 0 < p) (h : q ≤ 2*p) :
    u * Real.log (1/p) - 2 ≤ kl u q := by
  have hk := kl_nonneg hu hu' (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hl := Real.log_le_log hq h
  have hm := Real.log_le_log (sub_pos.mpr hq') (show 1-q ≤ 1 by linarith)
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [Real.log_mul (by norm_num) hp.ne'] at hl
  rw [Real.log_one] at hm
  unfold kl at *
  rw [show (1:ℝ)-1/2=1/2 by norm_num, one_div, Real.log_inv] at hk
  rw [one_div, Real.log_inv]
  linarith only [hk, hc, hu', mul_le_mul_of_nonneg_left hc hu,
    mul_le_mul_of_nonneg_left hl hu, mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hu')]

/-- Lemma 6.1. The joint law has input-one probability p and
conditional success probabilities a and b for the two inputs. -/
theorem binary {p a b : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ p^2) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let q := (1-p)*a + p*b
    p*b*Real.log (1/p) - 2*p ≤ (1-p)*kl a q + p*kl b q := by
  intro q
  have hu : 0 < 1-p := by linarith
  have hv : p^2 ≤ p := by nlinarith
  have hw : q ≤ 2*p := by
    unfold q
    nlinarith only [ha', hv, mul_nonneg hp.le ha, mul_le_mul_of_nonneg_left hb' hp.le]
  have hm := mul_nonneg hp.le hb
  have hn := mul_nonneg hu.le ha
  have hx : 0 ≤ q := add_nonneg hn hm
  rcases hx.eq_or_lt with he|h
  · have h₁ : (1-p)*a=0 := by unfold q at he; linarith
    have h₂ : p*b=0 := by unfold q at he; linarith
    have h₃ := (mul_eq_zero.mp h₁).resolve_left hu.ne'
    have h₄ := (mul_eq_zero.mp h₂).resolve_left hp.ne'
    rw [← he, h₃, h₄]
    simp [kl, hp.le]
  have hq : q < 1 := by linarith
  have hz := kl_nonneg ha (show a ≤ 1 by linarith) h hq
  have hh := active_cost hb hb' h hq hp hw
  linarith only [mul_nonneg hu.le hz, mul_le_mul_of_nonneg_left hh hp.le]

/-- The same transition weight must occur in both the response and
the energy cost in order to retain the coefficient of the exponent. -/
theorem cell_gain {p a b δ t σ c W E : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ p^2) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : 0 ≤ t) (hs : 0 ≤ σ) (hl : Real.log (1/p) = σ*t)
    (hr : (1-δ)*W ≤ b) (he : E ≤ (1+δ)*c*W) :
    let q := (1-p)*a + p*b
    p * (t * W * (σ*(1-δ)-c*(1+δ)) - 2) ≤
      (1-p)*kl a q + p*kl b q - t*p*E := by
  intro q
  have hi := binary hp hp' ha ha' hb hb'
  dsimp only at hi
  rw [hl] at hi
  unfold q
  linarith only [hi,
    mul_le_mul_of_nonneg_left hr (show 0 ≤ p*t*σ by positivity),
    mul_le_mul_of_nonneg_left he (show 0 ≤ t*p by positivity)]

#print axioms signed_band
#print axioms log_cost
#print axioms kl_nonneg
#print axioms binary
#print axioms cell_gain
end DilutePressure
