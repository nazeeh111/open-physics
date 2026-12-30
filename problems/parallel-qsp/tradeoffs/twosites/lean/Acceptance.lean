import CountSelection

/-! Independent statement checks. All polynomial equalities below hold
on the entire real line. The cost is tested on the continuous interval. -/

noncomputable section
namespace TwoSiteAcceptance
open Polynomial Finset ExactPair

theorem all_k_and_q (k q r : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hr : 0 < r) (hrk : r < k) (hrd : 2*r ≤ k*q)
    (ω : ℝ) (hw : 0 < ω) (he : Real.log ω + ω = -1) :
    let x := (r:ℝ)/((k:ℝ)*q)
    Real.exp (((↑(r*(k-r) : ℕ):ℝ)/(k:ℝ)) *
       ((2*Real.log (2/(ω*x))-x)/(2-x))) < Tradeoffs.W k q :=
  corrected_worst_case hk hq hr hrk hrd (show Omega ω from ⟨hw,he⟩)

theorem smallest_case : Tradeoffs.W 2 1 = 3 + 2 * Real.sqrt 2 :=
  first_exact

theorem arbitrary_slack (r s k q : ℕ) (hr : 0<r) (hs : 0<s) (hc : r+s≤k*q) :
    ∃ (z : ℝ) (P : ℝ[X]), 0<z ∧ z<1 ∧ P.natDegree=2*(r+s) ∧
      (∀ x, 0≤P.eval x) ∧ (∀ x, |x|≤1 → P.eval x≤1) ∧ P.eval (-1)=1 ∧
      IsLeast (Tradeoffs.feasible k q P) (z^table r s q k r s)⁻¹ ∧
      IsGreatest {c : ℝ | ∃ Q : ℝ[X], UnitPair r s Q ∧
        c=sInf (Tradeoffs.feasible k q Q)} (z^table r s q k r s)⁻¹ := by
  obtain ⟨z,h⟩ := shape_exists hr hs
  rw [table_exact hc]
  refine ⟨z,witness r s z,h.hz,h.h1,witness_degree h,?_,witness_bound h,
    witness_at h,two_site_exact h hc,two_site_worst h hc⟩
  intro x
  rw [witness_eval h]
  exact sq_nonneg _

theorem independent_points (r s k q : ℕ) (z : ℝ) (h : Shape r s z)
    (F : Fin k → ℂ[X]) (hd : ∀ j, (F j).natDegree ≤ q)
    (he : ∀ x : ℝ, (witness r s z).eval x = ∏ j, ‖(F j).eval (x:ℂ)‖^2) :
    ∃ xs : Fin k → ℝ, (∀ i, |xs i|=1) ∧
      (z^loss r s k q)⁻¹ ≤ ∏ i, ‖(F i).eval (xs i:ℂ)‖ :=
  any_factor_lower h F hd he

theorem relative (r s k q : ℕ) (z ε : ℝ) (h : Shape r s z) (hk : 0<k)
    (he : r+s=k*q) (hε : ε<1)
    (F : Fin k → ℂ[X]) (hd : ∀ j, (F j).natDegree ≤ q)
    (hF : ∀ x : ℝ, |x|≤1 →
      |(∏ j, ‖(F j).eval (x:ℂ)‖^2) - (witness r s z).eval x| ≤
      ε*(witness r s z).eval x) :
    ∃ xs : Fin k → ℝ, (∀ i, |xs i|=1) ∧
      Real.sqrt (1-ε)*(z^loss r s k q)⁻¹ ≤ ∏ i, ‖(F i).eval (xs i:ℂ)‖ :=
  exact_relative h hk he F hd hε hF

theorem exact_envelope (k q : ℕ) (hk : 2≤k) (hq : 1≤q) :
    IsGreatest {c : ℝ | ∃ r s : ℕ, 0<r ∧ 0<s ∧ r+s=k*q ∧
      ∃ P : ℝ[X], UnitPair r s P ∧ c=sInf (Tradeoffs.feasible k q P)}
      ((Icc 1 (k/2)).sup' (show (Icc 1 (k/2)).Nonempty
          from ⟨1,mem_Icc.mpr (by omega)⟩)
        (fun m => (tuned m (k*q-m)^(q*(m*(k-m))))⁻¹)) :=
  all_saturated_pairs hk hq

theorem grid_test (k q j m : ℕ) (hk : 2≤k) (hq : 1≤q)
    (hm : m∈Icc 1 (k/2)) (hj : j∈Icc 1 (k/2)) (ω : ℝ) (hw : Omega ω)
    (hc : pairCost k q j ≤ pairCost k q m) :
    curvature q ω*((grid k m-predicted q ω)^2 - (grid k j-predicted q ω)^2) <
      3/2*(grid k j)^3 + allowance q ω :=
  selection hk hq hm hj hw hc

end TwoSiteAcceptance
end
