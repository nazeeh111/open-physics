import Cloning.Cubic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination

/-! Normalization, residual estimate, and strict comparisons for the
integer certificate. The group-algebra expansion is checked separately. -/
namespace Cloning.Certificate

open scoped RealInnerProductSpace
noncomputable section

def scale : ℝ := 10^14
def endpoint : ℝ := 46024515712934785225154888576
def splitCoeff : ℝ := 46024515665220009248408885440
def residual : ℝ := 53646195035204206613216
def bound : ℝ := 1438267792472806888417546931 / 2500000000000000000000000000

theorem halfBound {x y r : ℝ} (hx : x^2 ≤ 1/2) (hy : y^2 ≤ 1/2)
    (h : |r| ≤ x*y) : |r| ≤ 1/2 := by
  nlinarith only [hx,hy,h,sq_nonneg (x-y)]

theorem integerBound {ι κ E : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E]
    (squares : κ → E) (c m : ι → ℝ) (a b score : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 2*a + 2*b = 1)
    (hm : ∀ i, |m i| ≤ 1/2)
    (hr : ∑ i, |c i| ≤ residual)
    (certificate : 4 * scale^2 * score + 4 * ∑ j, ‖squares j‖^2 =
       endpoint*a + splitCoeff*b + ∑ i, c i * m i) :
    score ≤ bound := by
  have h : ∑ i, c i * m i ≤ residual * (1/2) := by
    calc
      _ ≤ ∑ i, |c i| * (1/2) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ |c i*m i| := le_abs_self _
          _ = |c i| * |m i| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hm i) (abs_nonneg _)
      _ = (∑ i, |c i|) * (1/2) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by norm_num)
  have hp : 0 ≤ ∑ j, ‖squares j‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi : 4*scale^2*bound = (endpoint+residual)/2 := by
    norm_num [scale,bound,endpoint,residual]
  have hbb : splitCoeff*b ≤ endpoint*b :=
    mul_le_mul_of_nonneg_right (by norm_num [splitCoeff,endpoint]) hb
  have hmax : 0 ≤ endpoint*a := mul_nonneg (by norm_num [endpoint]) ha
  apply le_of_mul_le_mul_left _ (show 0 < 4 * scale^2 by norm_num [scale])
  linarith only [h, hp, hi, certificate,hbb,hmax,congrArg (fun z => endpoint * z) hn]

theorem comparison (s : ℝ) (h : Root s) :
    5748151562056304 / 10^16 < (s+4)/16 ∧
    bound < 575307117 / 10^9 ∧
    bound < 143839842311026678166819 / 250000000000000000000000 := by
  constructor
  · let lo : ℝ := 16 * 5748151562056304 / 10^16 - 4
    have he : poly lo < 0 := by norm_num [poly,lo]
    have hl : lo < s := by
      by_contra! hle
      rcases lt_or_eq_of_le hle with ht|ht
      · have hz := poly_strict (show 5 ≤ s by linarith [h.lo]) ht
        linarith only [h.zero,he,hz]
      · rw [← ht,h.zero] at he
        exact lt_irrefl _ he
    unfold lo at hl
    linarith
  · norm_num [bound]

end
end Cloning.Certificate
