import Balanced
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Worst-case value for exactly k equal linear degree budgets.

The feasible costs are upper bounds for the product evaluated at
arbitrary independent points of the interval. This gives an equivalent
infimum formulation of the product of uniform norms.
-/
noncomputable section
open Polynomial Finset
namespace Tradeoffs

def Normalized (k q : ℕ) (P : ℝ[X]) : Prop :=
  P.natDegree = 2*(k*q) ∧ (∀ x, 0 ≤ P.eval x) ∧
  (∀ x, |x| ≤ 1 → P.eval x ≤ 1) ∧
  ∃ x : ℝ, |x| ≤ 1 ∧ P.eval x = 1

def feasible (k q : ℕ) (P : ℝ[X]) : Set ℝ :=
  {r | ∃ F : Fin k → ℂ[X], (∀ i, (F i).natDegree ≤ q) ∧
    (∀ x : ℝ, P.eval x = ∏ i, ‖(F i).eval (x:ℂ)‖^2) ∧
    ∀ x : Fin k → ℝ, (∀ i, |x i| ≤ 1) →
      ∏ i, ‖(F i).eval (x i:ℂ)‖ ≤ r}

def W (k q : ℕ) : ℝ :=
  sSup {c : ℝ | ∃ P : ℝ[X], Normalized k q P ∧ c = sInf (feasible k q P)}

private theorem cost_nonneg {k q : ℕ} {P : ℝ[X]} :
    BddBelow (feasible k q P) := by
  refine ⟨0, ?_⟩
  rintro r ⟨F,_,_,h⟩
  exact le_trans (by positivity) (h (fun _ => 0) (by simp))

/-- The sharp logarithmic order, including the stronger lower power
floor(k/2) times ceil(k/2) divided by k, with explicit constants. -/
theorem worst_case (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    (2*(q:ℝ))^(2*(k:ℝ)/9) ≤
    (2*(q:ℝ))^((↑(k/2 * (k-k/2) : ℕ) : ℝ)/(k:ℝ)) ∧
    (2*(q:ℝ))^((↑(k/2 * (k-k/2) : ℕ) : ℝ)/(k:ℝ)) ≤ W k q ∧
    W k q ≤ (2*(q:ℝ))^(734836*k) := by
  let u := (2*(q:ℝ))^(734836*k)
  let S := {c : ℝ | ∃ P : ℝ[X], Normalized k q P ∧ c = sInf (feasible k q P)}
  have ku : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have one : 1 ≤ 2*(q:ℝ) := by exact_mod_cast (show 1 ≤ 2*q by omega)
  have feasible_upper (P : ℝ[X]) (h : Normalized k q P) : u ∈ feasible k q P :=
    uniform_construction k q hk hq P h.1 h.2.1 h.2.2.1
  have ub : ∀ c ∈ S, c ≤ u := by
    rintro c ⟨P,h,rfl⟩
    exact csInf_le cost_nonneg (feasible_upper P h)
  obtain ⟨P,hd,hp,h1,hn,hl⟩ := balanced_lower k q hk hq
  have ht : Normalized k q P := ⟨hd,hp,h1,-1,by norm_num,hn⟩
  have hm : sInf (feasible k q P) ∈ S := ⟨P,ht,rfl⟩
  refine ⟨Real.rpow_le_rpow_of_exponent_le one ?_,?_,csSup_le ⟨_,hm⟩ ub⟩
  · have hdiv : 2*k*k ≤ k/2*(k-k/2)*9 := by
      have h : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
      have hp : 1 ≤ k/2 := by omega
      generalize k/2 = b at *
      rcases h with h | h
      · rw [h,show 2*b-b = b by omega]
        nlinarith
      · rw [h,show 2*b+1-b = b+1 by omega]
        nlinarith
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 9) ku).mpr
    exact_mod_cast hdiv
  · refine le_trans ?_ (le_csSup (show BddAbove S from ⟨u,ub⟩) hm)
    apply le_csInf ⟨u,feasible_upper P ht⟩
    rintro c ⟨F,hc,hf,hv⟩
    obtain ⟨x,hx,lo⟩ := hl F hc hf
    refine le_trans ?_ (hv x fun i => (hx i).le)
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : k ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ ku.ne',
        Real.rpow_natCast]
    exact lo

end Tradeoffs

#print axioms Tradeoffs.worst_case
