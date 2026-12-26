import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Complementary magnitudes on the Hamming support. -/
namespace Q733.HammingBias
open Finset Real
noncomputable section
set_option maxHeartbeats 900000

theorem product_log (a b c d e f g h r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hyp : r^2 = (e*f*(g*h))/(a*b*(c*d))) :
    2*log r = -(log (a/e) + log (b/f) + log (c/g) + log (d/h)) := by
  have H := congrArg log hyp
  rw [log_pow, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul he.ne' hf.ne', log_mul hg.ne' hh.ne',
    log_mul (by positivity) (by positivity), log_mul ha.ne' hb.ne', log_mul hc.ne' hd.ne'] at H
  rw [log_div ha.ne' he.ne', log_div hb.ne' hf.ne', log_div hc.ne' hg.ne',
    log_div hd.ne' hh.ne']
  norm_num at H
  linarith

theorem both_slices (d b q : ℝ)
    (positive : 2*q = -4*(d+b)) (negative : 2*q = -4*(d-b)) :
    b=0 ∧ q = -2*d := by
  constructor <;> linarith

theorem flipped (a b c d x z F t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : x=c/a) (hz : z=d/b) (L : log (a/b) = F)
    (key : log (c/d) = 2*t) :
    log (x/z) = -(F-2*t) := by
  rw [hx,hz, log_div (by positivity) (by positivity),
      log_div hc.ne' ha.ne', log_div hd.ne' hb.ne']
  rw [log_div ha.ne' hb.ne'] at L
  rw [log_div hc.ne' hd.ne'] at key
  linarith

theorem pair_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < (a^2-b^2) * log (a/b) := by
  rw [log_div ha.ne' hb.ne']
  rcases lt_or_gt_of_ne hab with h | h
  · have hq : a^2 < b^2 := by nlinarith
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hq) (sub_neg.mpr (log_lt_log ha h))
  · have hq : b^2 < a^2 := by nlinarith
    exact mul_pos (sub_pos.mpr hq) (sub_pos.mpr (log_lt_log hb h))

theorem pair_nonnegative (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a^2-b^2) * log (a/b) := by
  by_cases h : a=b
  · simp [h]
  · exact (pair_positive a b ha hb h).le

theorem opposite (a b F : ℝ)
    (zero_or_log : (a=0 ∧ b=0) ∨ (0<a ∧ 0<b ∧ log (a/b) = -F)) :
    (a^2-b^2)*F ≤ 0 := by
  rcases zero_or_log with ⟨rfl,rfl⟩ | ⟨ha,hb,h⟩
  · simp
  · have g := pair_nonnegative a b ha hb
    rw [h,mul_neg] at g
    exact neg_nonneg.mp g

theorem balance {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (a b : ι → ℝ) (u v F : κ → ℝ)
    (ha : ∀ i ∈ S, 0 < a i) (hb : ∀ i ∈ S, 0 < b i)
    (h : ∀ i ∈ T, (u i=0 ∧ v i=0) ∨
      (0<u i ∧ 0<v i ∧ log (u i / v i) = -F i))
    (agree : ∑ i ∈ S, ((a i)^2-(b i)^2) * log (a i / b i) =
      ∑ i ∈ T, ((u i)^2-(v i)^2) * F i) :
    ∀ i ∈ S, a i=b i := by
  intro i hi
  by_contra hne
  have pos := pair_positive _ _ (ha i hi) (hb i hi) hne
  have bound := single_le_sum (f := fun j => ((a j)^2-(b j)^2) * log (a j/b j))
    (fun j hj => pair_nonnegative _ _ (ha j hj) (hb j hj)) hi
  rw [agree] at bound
  exact (not_lt.mpr (le_trans bound
    (sum_nonpos (fun j hj => opposite _ _ _ (h j hj))))) pos

end
end Q733.HammingBias
