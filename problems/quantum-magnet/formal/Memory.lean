import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Finite algebra and counting used by the spectral and equilibrium papers.
All matrix, positivity, and semigroup assumptions are external. In particular
this file is not a Lean proof of a theorem about three-dimensional matter.
-/
open Finset
namespace Memory

/-- The two overlap losses in the rotating-amplitude comparison. -/
theorem rotationLoss (z e f : ℝ) (he : e ≤ z) (hf : 0 ≤ f)
    (h : z^2 ≤ e*f) : z ≤ f := by
  by_contra! hbad
  have hz : 0 < z := lt_of_le_of_lt hf hbad
  nlinarith [mul_le_mul_of_nonneg_right he hf, mul_pos hz (sub_pos.mpr hbad)]

/-- A nonnegative weighted variance controls a mean conditional concurrence.
The input x_i is the length complement sqrt(1-r_i^2). -/
theorem steering {ι : Type*} (s : Finset ι) (p x y : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (hy : ∀ i ∈ s, x i ^ 2 + y i = 1) :
    (∑ i ∈ s, p i * x i)^2 + ∑ i ∈ s, p i * y i ≤ 1 := by
  let a := ∑ i ∈ s, p i * x i
  have h : 0 ≤ ∑ i ∈ s, (p i - p i*y i - (p i*x i)*(2*a) + p i*a^2) := by
    apply Finset.sum_nonneg
    intro i hi
    rw [show y i = 1 - (x i)^2 by linarith [hy i hi]]
    nlinarith [mul_nonneg (hp i hi) (sq_nonneg (x i - a))]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hs] at h
  change a ^ 2 + ∑ i ∈ s, p i * y i ≤ 1
  change 0 ≤ 1 - (∑ i ∈ s, p i * y i) - a * (2*a) + 1*a^2 at h
  nlinarith

/-- Classical fidelity lower bound in the measurement diagonalizing the
positive transport matrix. y_i = sqrt(p_i/q_i), Q^2 = sum p_i^2/q_i.
The result also applies if some p_i vanish. -/
theorem affinity {ι : Type*} (s : Finset ι) (q y : ι → ℝ) (Q : ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hy : ∀ i ∈ s, 0 ≤ y i) (hQ : 0 < Q)
    (h2 : ∑ i ∈ s, q i * y i ^ 2 = 1)
    (h4 : ∑ i ∈ s, q i * y i ^ 4 = Q^2) :
    1 ≤ Q * ∑ i ∈ s, q i * y i := by
  have h : 0 ≤ ∑ i ∈ s, (q i * y i ^ 4 + (q i*y i)*(2*Q^3) -
                             (q i*y i^2)*(3*Q^2)) := by
    apply Finset.sum_nonneg
    intro i hi
    have h0 : 0 ≤ q i*y i*(y i - Q)^2*(y i + 2*Q) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hq i hi) (hy i hi)) (sq_nonneg _))
        (by linarith [hy i hi])
    convert h0 using 1
    ring
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, h2, h4] at h
  by_contra! hb
  have aux := mul_lt_mul_of_pos_left hb (sq_pos_of_pos hQ)
  linarith

/-- One-step concurrence contraction implies a bound for the entire
uninterrupted experiment. -/
theorem powers (c : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h0 : c 0 ≤ 1) (step : ∀ n, c (n+1) ≤ a*c n) (n : ℕ) :
    c n ≤ a^n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ, mul_comm]
    exact (step n).trans (mul_le_mul_of_nonneg_left ih ha)

/-- Recovery bound used after improving the time threshold. -/
theorem recovery (c f g : ℝ) (hf : 0 ≤ f)
    (h : 1 ≤ f * (1 + g)) (hg : g ≤ 3*(1-c^2)) :
    1 ≤ f * (4 - 3*c^2) := by
  nlinarith [mul_le_mul_of_nonneg_left hg hf]

section Projection
variable {G : Type*} [AddCommGroup G]

/-- The projection to the two differences and a single coordinate
determines the inverse image. -/
theorem fiber_unique {x y z x' y' z' : G} (ha : x-z=x'-z') (hb : y-z=y'-z')
    (hc : x=x' ∨ y=y' ∨ z=z') : x=x' ∧ y=y' ∧ z=z' := by
  have h : z=z' := by
    rcases hc with h|h|h
    · rw [h] at ha
      exact sub_right_injective ha
    · rw [h] at hb
      exact sub_right_injective hb
    · exact h
  rw [h] at ha hb
  exact ⟨sub_left_injective ha, sub_left_injective hb, h⟩

/-- A diagonal fiber of the seam in a torus has at most 3 |S| slots.
Here F is the set of possible third coordinates at fixed (x-z,y-z). -/
theorem fiber_count [DecidableEq G] (S F : Finset G) (a b : G)
    (mem : ∀ z ∈ F, a+z ∈ S ∨ b+z ∈ S ∨ z ∈ S) :
    F.card ≤ 3*S.card := by
  let A := S.image (fun x => x-a)
  let B := S.image (fun y => y-b)
  have sub : F ⊆ A ∪ B ∪ S := by
    intro z hz
    rcases mem z hz with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨a+z,h,by abel⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨b+z,h,by abel⟩))
    · exact mem_union_right _ h
  have ha : A.card ≤ S.card := card_image_le
  have hb : B.card ≤ S.card := card_image_le
  linarith [card_le_card sub,card_union_le (A ∪ B) S,card_union_le A B]

end Projection

#print axioms rotationLoss
#print axioms steering
#print axioms affinity
#print axioms powers
#print axioms recovery
#print axioms fiber_unique
#print axioms fiber_count
end Memory
