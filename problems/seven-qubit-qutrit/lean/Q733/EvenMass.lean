import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Rational interpolation for the spin-even reduction on a four-site
set. The inputs are upper estimates verified by finite integer sums. -/

namespace Q733.EvenMass
noncomputable section

theorem rank_range (r : ℕ) (x : ℝ) (hr : 2*r ≤ 3*8)
    (hc : 1 ≤ (r:ℝ)*x) (hb : 16*x - 1 < 1256/1000) :
    8 ≤ r ∧ r ≤ 12 ∧ 1/12 ≤ x ∧ x < 141/1000 := by
  have a : r ≤ 12 := by omega
  have b : (r:ℝ) ≤ 12 := by exact_mod_cast a
  have hx : 0 < x := by
    by_contra! h
    have ar : (0:ℝ) ≤ r := by exact_mod_cast Nat.zero_le r
    linarith [mul_nonpos_of_nonneg_of_nonpos ar h]
  have l : 8 ≤ r := by
    by_contra! h
    have k : r ≤ 7 := by omega
    have v : (r:ℝ) ≤ 7 := by exact_mod_cast k
    nlinarith
  refine ⟨l,a,?_,?_⟩ <;> nlinarith

theorem spectral_variance (x z : ℝ) (l : 1/12 ≤ x) (h : x < 141/1000)
    (s1 : 195/1000*x-z < 9160/1000000)
    (s2 : 225/1000*x-z < 12522/1000000)
    (s3 : 255/1000*x-z < 16102/1000000)
    (s4 : 375/1000*x-z < 32055/1000000) :
    70/1000000 < z-x^2 := by
  rcases le_total x (11/100) with a|a
  · nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr a)]
  rcases le_total x (12/100) with b|b
  · nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  rcases le_total x (135/1000) with c|c
  · nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]
  nlinarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr h.le)]

theorem all_but_one {α : Type*} (S : Finset α) (D : α → ℝ) (c : ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2*c < D i + D j) :
    (S.filter (fun i => D i ≤ c)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨mi,si⟩ := Finset.mem_filter.mp hi
  obtain ⟨mj,sj⟩ := Finset.mem_filter.mp hj
  by_contra ne
  linarith only [si,sj,h i mi j mj ne]

end
end Q733.EvenMass
