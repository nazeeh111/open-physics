import CQC.PlaneSpin
import CQC.CoverScores
import CQC.HiddenEntropy

/-! Entropy of a subnormalized qubit measured in arbitrary orthogonal
Bloch directions. The zero block is treated by the same formulas. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Entropy
open scoped Matrix ComplexOrder

def u (X : Frame A) (M : Mat A) := pol X M / mass M
def w (X Z : Frame A) (M : Mat A) := side X Z M / mass M

theorem mass_nonneg {M : Mat A} (hm : M.PosSemidef) : 0 ≤ mass M := by
  rw [mass_eq 1]
  exact add_nonneg (observed_nonneg _ hm _) (observed_nonneg _ hm _)

theorem weighted_pol (X : Frame A) {M : Mat A} (hm : M.PosSemidef) :
    mass M * u X M = pol X M := by
  rcases (mass_nonneg hm).eq_or_lt with he|he
  · rw [← he,zero_mul,pol]
    rw [mass_eq X] at he
    linarith only [he,observed_nonneg X hm 0,observed_nonneg X hm 1]
  rw [u,mul_div_cancel₀ _ he.ne']

theorem length_bound {X Z : Frame A} (hp : unbiased X Z) {M : Mat A}
    (hm : M.PosSemidef) :
    pol X M ^ 2 + pol Z M ^ 2 + side X Z M ^ 2 ≤ mass M ^ 2 := by
  obtain ⟨U,d,hd,hn⟩ := state_spectrum hm
  rw [spectral_length hp hm hd,mass_eq U,observed_spectrum hd]
  linarith only [mul_nonneg (hn 0) (hn 1)]

theorem weighted_side {X Z : Frame A} (hp : unbiased X Z) {M : Mat A} (hm : M.PosSemidef) :
    mass M * w X Z M = side X Z M := by
  rcases (mass_nonneg hm).eq_or_lt with he|he
  · rw [← he,zero_mul]
    nlinarith only [length_bound hp hm, congrArg (fun a : ℝ => a^2) he,
      sq_nonneg (pol X M), sq_nonneg (pol Z M)]
  rw [w,mul_div_cancel₀ _ he.ne']

theorem ball {X Z : Frame A} (hp : unbiased X Z) {M : Mat A} (hm : M.PosSemidef) :
    u X M ^ 2 + u Z M ^ 2 + w X Z M ^ 2 ≤ 1 := by
  unfold u w
  rcases (mass_nonneg hm).eq_or_lt with he|he
  · simp [← he]
  rw [div_pow,div_pow,div_pow,← add_div,← add_div,div_le_one (sq_pos_of_pos he)]
  exact length_bound hp hm

theorem scalar (x : ℝ) : Hidden.energy (x^2) = 2 * MomentLift.g x := by
  rw [Hidden.energy, Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,MomentLift.g,MomentLift.g,← sub_eq_add_neg,sub_neg_eq_add,add_comm]

theorem law_entropy (x : ℝ) : entropy (law x) = Real.log 2 - Hidden.energy (x^2)/2 := by
  have h (a : ℝ) : a/2 * Real.log (a/2) = (a * Real.log a - a * Real.log 2)/2 := by
    rw [div_eq_mul_inv, multiply_log,Real.log_inv]
    ring
  rw [entropy,Fin.sum_univ_two,scalar]
  simp only [law,signAt,if_true, show (1:A) ≠ 0 by decide, if_false,one_mul, neg_one_mul,
    ← sub_eq_add_neg,h,MomentLift.g]
  ring

theorem binary {d : A → ℝ} {p : ℝ} (h : p = d 0 + d 1) (hd : ∀ i, 0 ≤ d i) :
    entropy d = -(p*Real.log p) + p*(Real.log 2 - Hidden.energy (((d 0 - d 1)/p)^2)/2) := by
  let a := (d 0 - d 1)/p
  have b : p*a = d 0 - d 1 := by
    by_cases e : p = 0
    · rw [e,zero_mul]
      linarith only [h,hd 0,hd 1,e]
    exact mul_div_cancel₀ _ e
  have e (i : A) : d i = p * law a i := by
    fin_cases i <;> norm_num [law,signAt] <;> linarith only [h,b]
  rw [← law_entropy a]
  conv_lhs =>
    rw [entropy]
    arg 1
    arg 2
    ext i
    rw [e i,multiply_log]
  rw [sum_add_distrib,← sum_mul,law_total,one_mul,← mul_sum,entropy]
  ring

theorem block_entropy {X Z : Frame A} (hp : unbiased X Z) {M : Mat A} (hm : M.PosSemidef) :
    Real.log 2 * vonNeumann M = -(mass M*Real.log (mass M)) +
      mass M*(Real.log 2 - Hidden.energy (u X M ^ 2 + u Z M ^ 2 + w X Z M ^ 2)/2) := by
  obtain ⟨U,d,hd,hn⟩ := state_spectrum hm
  have h : mass M = d 0 + d 1 := by rw [mass_eq U,observed_spectrum hd]
  rw [entropy_eq hm.isHermitian hd,bits,mul_div_cancel₀ _
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',binary h hn]
  rw [u,u,w,div_pow,div_pow,div_pow,div_pow,← add_div,← add_div,spectral_length hp hm hd]

end CQC.Cover.Physical.Bloch
