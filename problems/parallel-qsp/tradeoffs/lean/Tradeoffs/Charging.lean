import Tradeoffs.Products

/-!
The local price tests used in the quadratic matching verifier.
A common evaluation point may be chosen separately in each bin.
-/
noncomputable section
open Finset
namespace Tradeoffs

theorem price_test {n k : ℕ} (c : Fin n → Fin k)
    (hc : ∀ j, (univ.filter (fun i => c i = j)).card ≤ 2)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (f : Fin n → ℝ → ℝ)
    (hs : ∀ i, ∃ t : ℝ, |t| ≤ 1 ∧ p i ≤ f i t)
    (hd : ∀ i j, i ≠ j → ∃ t : ℝ, |t| ≤ 1 ∧ p i * p j ≤ f i t * f j t) :
    ∃ x : Fin k → ℝ, (∀ j, |x j| ≤ 1) ∧
      ∏ i, p i ≤ ∏ i, f i (x (c i)) := by
  have localTest (b : Finset (Fin n)) (hb : b.card ≤ 2) :
      ∃ t : ℝ, |t| ≤ 1 ∧ ∏ i ∈ b, p i ≤ ∏ i ∈ b, f i t := by
    rcases (show b.card = 0 ∨ b.card = 1 ∨ b.card = 2 by omega) with h|h|h
    · rw [card_eq_zero.mp h]
      exact ⟨0, by norm_num, by simp⟩
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h
      simpa using hs i
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
      simpa [hij] using hd i j hij
  choose x hx hprod using fun j => localTest _ (hc j)
  refine ⟨x, hx, ?_⟩
  rw [← prod_fiberwise univ c p, ← prod_fiberwise univ c (fun i => f i (x (c i)))]
  refine prod_le_prod (fun j _ => prod_nonneg (fun i _ => hp i)) ?_
  intro j _
  refine (hprod j).trans (le_of_eq ?_)
  apply prod_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

/-- A weighted price certificate requires no choice of logarithm, even
when the evaluation bound on a component is zero. -/
theorem calibrated_price {n k : ℕ} (c : Fin n → Fin k)
    (hc : ∀ j, (univ.filter (fun i => c i = j)).card ≤ 2)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (z : Fin n → ℂ)
    (hs : ∀ i, ∃ t : ℝ, |t| ≤ 1 ∧ p i ≤ ‖(t:ℂ)-z i‖^2)
    (hd : ∀ i j, i ≠ j → ∃ t : ℝ, |t| ≤ 1 ∧
      p i * p j ≤ ‖(t:ℂ)-z i‖^2 * ‖(t:ℂ)-z j‖^2)
    (a : ℝ) (ha : 0 ≤ a) :
    ∃ x : Fin k → ℝ, (∀ j, |x j| ≤ 1) ∧
      a * ∏ i, p i ≤ a * (∏ i, ‖(x (c i):ℂ)-z i‖)^2 := by
  obtain ⟨x,hx,h⟩ := price_test c hc p hp (fun i t => ‖(t:ℂ)-z i‖^2) hs hd
  refine ⟨x,hx,mul_le_mul_of_nonneg_left ?_ ha⟩
  rw [prod_pow] at h
  exact h

end Tradeoffs
