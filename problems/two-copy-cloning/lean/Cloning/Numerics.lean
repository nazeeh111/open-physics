import Cloning.Original
import Cloning.Variational

/-! # The complex score and the numerical interval

The first three lemmas were supplied during independent verification of
the matrix model. The final lemma compares the two printed endpoints.
The variational certificate has a separate external expansion. -/

namespace Cloning.Game

open Matrix
noncomputable section

theorem scoreTraceReal {I : Type*} [Fintype I] {d P W : Mat I}
    (hd : density d) (hp : projection P) :
    ((P * W * d * W.conjTranspose).trace).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (P * W * d * W.conjTranspose).trace =
    (P * W * d * W.conjTranspose).trace
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hd.1.1, hp.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_mul_comm _ P, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Every summand of the complex trace score is already real. -/
theorem oneTrace {n m : ℕ} {d : Mat (World n m)} (hd : density d) (x : X)
    (A : Mat (Player n)) (B : Mat (Player m)) :
    ((check x * both A B * d * (both A B).conjTranspose).trace).im = 0 :=
    scoreTraceReal hd (check_projection x)

/-- Rigorous enclosures of the cubic strategy and Naig–Fenner upper bound. -/
theorem decimalEndpoints {s : ℝ} (h : Root s) :
    574815156205630467 / 10^18 < (s+4)/16 ∧ (s+4)/16 < 574815156205630468 / 10^18 ∧
    595695554634329676 / 10^18 < originalUpper ∧ originalUpper < 595695554634329677 / 10^18 := by
  have hl : poly (16 * (574815156205630467 / 10^18) - 4) < 0 := by norm_num [poly]
  have hr : 0 < poly (16 * (574815156205630468 / 10^18) - 4) := by norm_num [poly]
  have hz := h.zero
  have hs : 5 ≤ s := by linarith [h.lo]
  have hc : Real.sqrt 65 ^ 2 = (65 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (65 : ℝ)
  unfold originalUpper
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! bad
    have h1 : s ≤ 16 * (574815156205630467 / 10^18) - 4 := by linarith
    rcases h1.eq_or_lt with hh|hh
    · rw [← hh, hz] at hl
      exact (lt_irrefl _ hl)
    · linarith only [poly_strict hs hh,hl,hz]
  · by_contra! bad
    have h1 : 16 * (574815156205630468 / 10^18) - 4 ≤ s := by linarith
    rcases h1.eq_or_lt with hh|hh
    · rw [hh, hz] at hr
      exact (lt_irrefl _ hr)
    · linarith only [poly_strict (by norm_num) hh,hr,hz]
  · by_contra! bad
    let a : ℝ := 32*(595695554634329676 / 10^18)-11
    have h1 : Real.sqrt 65 ≤ a := by unfold a; linarith
    have h2 := mul_self_le_mul_self hn h1
    unfold a at h2
    nlinarith only [hc,h2]
  · by_contra! bad
    let a : ℝ := 32*(595695554634329677 / 10^18)-11
    have h1 : a ≤ Real.sqrt 65 := by unfold a; linarith
    have h2 := mul_self_le_mul_self (by unfold a; norm_num) h1
    unfold a at h2
    nlinarith only [hc,h2]

/-- Distance between the cubic value and the rational certificate value.
This arithmetic comparison does not assert optimality of either. -/
theorem residualWidth {s : ℝ} (h : Root s) :
    26784781847 / 10^14 < Variational.result - (s+4)/16 ∧
    Variational.result - (s+4)/16 < 26784781848 / 10^14 := by
  have ⟨lo,hi,_⟩ := decimalEndpoints h
  unfold Variational.result
  constructor <;> linarith only [lo,hi]

end
end Cloning.Game
