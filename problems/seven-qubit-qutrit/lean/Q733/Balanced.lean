import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Real spectral inequalities after loss of a triple. The inputs are
the eigenvalue sums and the integer estimates of the finite checks.
No diagonalization or enumeration of the three-copy forms occurs here. -/

namespace Q733.Balanced
noncomputable section
open Finset
set_option maxHeartbeats 800000

theorem six (s q : ℝ) (cs : s^2 ≤ 6 * (1+q)/16) (bound : q < 1440/1000) :
    s < 96/100 := by
  by_contra! h
  nlinarith only [cs, bound, h, sq_nonneg (s - 96/100)]

private lemma bulk (x : ℝ) (h : (x-2)^2 < 1) :
    x*(x-2)^2 ≤ 3*(x-2)^2 := by
  have a : x ≤ 3 := by nlinarith only [h, sq_nonneg (x-3)]
  exact mul_le_mul_of_nonneg_right a (sq_nonneg _)

private lemma small (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1/200) :
    x*(x-2)^2 ≤ 4*x := by
  have h : (x-2)^2 ≤ 4 := by nlinarith only [a, mul_le_mul_of_nonneg_left b a]
  exact (mul_le_mul_of_nonneg_left h a).trans_eq (mul_comm _ _)

theorem spectral_tail {ι : Type*} (A B : Finset ι) (t : ι → ℝ)
    (q e : ℝ) (nonneg : ∀ i, 0 ≤ t i)
    (squares : ∑ i ∈ A, (t i-2)^2 =
        16*(q-1) + 4*(∑ i ∈ B, t i) - ∑ i ∈ B, (t i)^2)
    (cube : (∑ i ∈ A, t i*(t i-2)^2) + ∑ i ∈ B, t i*(t i-2)^2 = 16*(e-4*q))
    (hq : q < 1041/1000) (he : 7*q-e < 2995/1000) :
    1/3200 < (∑ i ∈ B, t i)/16 := by
  by_contra! bad
  have hB : ∑ i ∈ B, t i ≤ 1/200 := by linarith only [bad]
  have h0 : 0 ≤ ∑ i ∈ B, (t i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hA : ∑ i ∈ A, (t i-2)^2 < 1 := by linarith only [squares,hB,h0,hq]
  have ha : ∑ i ∈ A, t i*(t i-2)^2 ≤ 3*∑ i ∈ A, (t i-2)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => bulk (t i) ?_
    exact lt_of_le_of_lt (single_le_sum (f:=fun j => (t j-2)^2)
      (fun _ _ => sq_nonneg _) hi) hA
  have hb : ∑ i ∈ B, t i*(t i-2)^2 ≤ 4*∑ i ∈ B, t i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => small (t i) (nonneg i) ?_
    exact (single_le_sum (f:=t) (fun j _ => nonneg j) hi).trans hB
  linarith only [ha,hb,hB,h0,squares,cube,he]

theorem line_plane (c p q : ℝ) (nonneg : 0 ≤ c)
    (a : p=c/9) (b : q=1+2*c/9) (d : 2*q-p < 1924/1000) : False := by
  linarith only [nonneg,a,b,d]

theorem factorization (b a c f : ℝ)
    (first : a=b/2) (second : f=c/2) (x : c/2 ≤ a) (y : b/2 ≤ f) :
    a=c/2 ∧ f=b/2 := by
  constructor <;> linarith

theorem no_hiding (p q u t : ℝ)
    (triple : p=(8*t-1)/9) (four : q=(16*t+7)/9)
    (zeros : p=u) (certificate : q-2*u < 986/1000) : False := by
  linarith only [triple,four,zeros,certificate]

end
end Q733.Balanced
