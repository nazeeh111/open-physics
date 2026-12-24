import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! The estimate in the eigenbasis of the real seven-site matrix.
The weights are squares of components of the single-site mean vector. -/
namespace Q733.AxisSchur
noncomputable section
open Finset
set_option maxHeartbeats 650000

theorem gap_sum {ι : Type*} (S : Finset ι) (w b : ι → ℝ) (μ h p j : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hb : ∀ i ∈ S, b i ≤ h)
    (hμ : ∀ i ∈ S, μ-b i ≤ 3/2)
    (ht : ∑ i ∈ S, w i = μ)
    (hp : ∑ i ∈ S, (μ-b i)*w i = p)
    (hj : ∑ i ∈ S, -(b i)*((μ-b i)*w i) = j) :
    μ*(μ-h) ≤ p - (2/3)*(h*p+j) := by
  have step (i : ι) (hi : i ∈ S) : (μ-h)*w i ≤ (μ-b i)*w i -
      (2/3)*(h*((μ-b i)*w i) + -(b i)*((μ-b i)*w i)) := by
    have k := mul_nonneg (sub_nonneg.mpr (hb i hi)) (sub_nonneg.mpr (hμ i hi))
    linarith only [mul_nonneg k (hw i hi)]
  have hh := sum_le_sum step
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_add_distrib,← mul_sum,ht,hp,hj] at hh
  linarith only [hh]

theorem gap_equal {ι : Type*} (S : Finset ι) (w b : ι → ℝ) (h p j : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hb : ∀ i ∈ S, h-b i ≤ 3/2)
    (hp : ∑ i ∈ S, w i = p)
    (hj : ∑ i ∈ S, -(b i)*w i = j) :
    h*(h-h) ≤ p - (2/3)*(h*p+j) := by
  have hh := sum_le_sum (s := S) (f := fun i => h*w i + -(b i)*w i)
    (g := fun i => (3/2)*w i)
    (fun i hi => by dsimp only; linarith only [mul_le_mul_of_nonneg_right (hb i hi) (hw i hi)])
  rw [sum_add_distrib,← mul_sum,← mul_sum,hp,hj] at hh
  linarith only [hh]

theorem fourth_power {ι : Type*} (S : Finset ι) (t : ι → ℝ) (m : ℝ)
    (ht : ∀ i ∈ S, 0 ≤ t i) (hm : 0 < m)
    (h1 : ∑ i ∈ S, t i = m) (h2 : ∑ i ∈ S, (t i)^2 = 1) :
    1 ≤ m^2 * ∑ i ∈ S, (t i)^4 := by
  have q (i : ι) (hi : i ∈ S) :
      0 ≤ m^3*(t i)^4-3*m*(t i)^2+2*t i := by
    have h := mul_nonneg (ht i hi) (sq_nonneg (m*t i-1))
    have h' : 0 ≤ m*t i+2 := by linarith only [mul_nonneg hm.le (ht i hi)]
    linarith only [mul_nonneg h h']
  have f := sum_nonneg q
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,h1,h2] at f
  apply le_of_mul_le_mul_left _ hm
  linarith only [f]

theorem odd_identity (t : Fin 7 → ℝ) (ht : ∀ i, t i = 1 ∨ t i = -1) :
    1 ≤ (∑ i, t i)^2 := by
  classical
  let u := univ.filter (fun i => t i = 1)
  have elem (i : Fin 7) : t i = 2 * (if t i = 1 then 1 else 0) - 1 := by
    rcases ht i with h|h <;> norm_num [h]
  have eq : ∑ i, t i = 2*(u.card:ℝ)-7 := by
    rw [sum_congr rfl (fun i _ => elem i),sum_sub_distrib,← mul_sum,← sum_filter]
    simp [u]
  have n : u.card ≤ 7 := (card_le_univ u).trans (by simp)
  rw [eq]
  generalize u.card = k at n ⊢
  interval_cases k <;> norm_num
end
end Q733.AxisSchur
