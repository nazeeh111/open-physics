import FixedCap

/-!
# Direct interfaces and exact tests for the optional first-packet module

Neither exported interface mentions the internal rounding trajectory.
-/

noncomputable section
open Finset Real
namespace Acceptance

theorem simultaneous_smooth {I : Finset ℕ} {p : ℕ} (P : ℕ → Polynomial ℝ)
    (hp : ∀ i ∈ I, (P i).natDegree ≤ 2) (size : p ≤ I.card) :
    ∃ F ⊆ I, F.card = p ∧
      ∀ x M : ℝ, 0 ≤ M →
      (∀ i ∈ I, 0 ≤ (P i).eval x ∧ (P i).eval x ≤ 3/4 ∧ (P i).eval x ≤ M) →
      ((p:ℝ)/I.card) * (∑ i ∈ I, -log (1-(P i).eval x)/2) ≤
        (∑ i ∈ F, -log (1-(P i).eval x)/2) + 14*M :=
  Alignment.Vanish.uniform_round P hp size

/-- The allowance A is fixed. The argument does not need to compute L.
The hypothesis on the full product can be used with its actual minimum
loss L. This makes the coefficient meaningful for the product of norms. -/
theorem first_packet {k n : ℕ} (a b : ℕ → ℝ) {L A : ℝ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hL : 0 ≤ L) (hA : L ≤ A) :
    let q := n/k
    let f (i : ℕ) (x : ℝ) := √(((x-a i)^2+(b i)^2) /
      max ((0-a i)^2+(b i)^2) ((1-a i)^2+(b i)^2))
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∏ i ∈ range n, f i x ≤ exp (-L)) →
    ∃ S ⊆ range n, S.card = q ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (∏ i ∈ S, f i x) * exp L ≤ exp ((1-1/(k:ℝ))*A+177*(1+A/k)*A/(k*q)) := by
  intro q f h
  have k0 : 0 < k := by omega
  have q0 : 0 < q := Nat.div_pos hn k0
  have low : k*q ≤ (range n).card := by
    rw [card_range,mul_comm]
    exact Nat.div_mul_le_self _ _
  have high : (range n).card < k*(q+1) := by
    rw [card_range,mul_comm]
    exact (Nat.div_lt_iff_lt_mul k0).mp (by unfold q; omega)
  exact Alignment.Vanish.cartesian_packet a b hk q0 low high hL hA h

end Acceptance

namespace Alignment
namespace Vanish
namespace Tests

theorem first_three : (∑ t ∈ range 3, charge t) + future 3 = 1663/128 := by
  norm_num [sum_range_succ,charge,future]

theorem uneven : fraction 11 35 3 = 1/4 := by
  norm_num [fraction]

theorem correction : (1-1/(3:ℝ))/(3*11-1) = 1/48 := by norm_num

theorem unit_curve (x : ℝ) : shape 1 0 1 x = 1-x^2 := by
  unfold shape
  ring

end Tests
end Vanish
end Alignment
