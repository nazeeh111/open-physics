import Q733.FourCopies
import Mathlib.Tactic.NormNum

/-! End inequalities for the three-copy gate tests. The orbit sums
and nonnegative forms are inputs. These proofs do not run the
coefficient enumerators. -/
namespace Q733.GateMargins
noncomputable section
open Finset
variable {ι : Type*}
set_option maxHeartbeats 1300000

theorem pairs (D f e : ℝ) (pos : 0 < D)
    (hf : 0 ≤ f) (he : e = 0) (h : 9 * D + f + e = 0) : False := by
  linarith

theorem bounded_residual (S : Finset ι) (m w : ι → ℝ)
    (hm : ∀ i ∈ S, |m i| ≤ 1) :
    ∑ i ∈ S, w i * m i ≤ ∑ i ∈ S, |w i| := by
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ |w i * m i| := le_abs_self _
    _ = |w i| * |m i| := abs_mul _ _
    _ ≤ |w i| * 1 := mul_le_mul_of_nonneg_left (hm i hi) (abs_nonneg _)
    _ = |w i| := mul_one _

theorem third (S : Finset ι) (m w : ι → ℝ) (f p : ℝ)
    (hm : ∀ i ∈ S, |m i| ≤ 1)
    (hw : ∑ i ∈ S, |w i| = 18887742)
    (hp : p = 1/18) (hf : 0 ≤ f)
    (total : 1000000000000000 * p^3 + f = ∑ i ∈ S, w i * m i) :
    False := by
  have b := bounded_residual S m w hm
  rw [hw, ← total, hp] at b
  norm_num at b
  linarith only [b,hf]

theorem fourth_bound (S : Finset ι) (m w : ι → ℝ) (h : ℝ)
    (hh : 0 < h) (hn : ∑ i ∈ S, (m i)^2 ≤ 27)
    (he : 27 * (∑ i ∈ S, (w i)^2) < h^2) :
    ∑ i ∈ S, w i * m i < h := by
  have ht (i : ι) (_ : i ∈ S) :
      (54*h)*(w i * m i) ≤ 729*(w i)^2 + h^2*(m i)^2 := by
    nlinarith only [sq_nonneg (27*w i - h*m i)]
  have a := sum_le_sum ht
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at a
  have b := mul_le_mul_of_nonneg_left hn (sq_nonneg h)
  by_contra! H
  have c := mul_le_mul_of_nonneg_left H (show 0 ≤ 54*h by linarith)
  nlinarith only [a,b,c,he]

theorem fourth_gap :
    (25684811309759:ℤ)^2 - 27 * 2125572036592917380548 =
        659652141572935828279363285 := by
  norm_num

theorem fourth (S : Finset ι) (m w : ι → ℝ) (f : ℝ)
    (hn : ∑ i ∈ S, (m i)^2 ≤ 27)
    (hw : ∑ i ∈ S, (w i)^2 = 2125572036592917380548)
    (hf : 0 ≤ f)
    (total : 25684811309759 + f = ∑ i ∈ S, w i * m i) : False := by
  have e : 27 * (∑ i ∈ S, (w i)^2) < (25684811309759:ℝ)^2 := by
    rw [hw]
    norm_num
  have b := fourth_bound S m w 25684811309759 (by norm_num) hn e
  linarith only [b,hf,total]

end
end Q733.GateMargins
