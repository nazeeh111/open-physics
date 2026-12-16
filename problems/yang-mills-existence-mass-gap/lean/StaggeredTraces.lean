import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Disjoint contractions and the Hilbert--Schmidt estimate in Section 2
of "A spectral bound for shifted transfers and vanishing residual
entropy on Wilson tori". The proof is by indices over arbitrary finite
alphabets. It includes the movement of the two outer complex adjoints
and summation with no cardinality cost. The weight factorization,
spectral extraction, and Wilson geometry are separate analytic steps.
-/

namespace StaggeredTraces
open scoped ComplexConjugate

variable {A D I J Z X Y : Type*}
variable [Fintype A] [Fintype D] [Fintype I] [Fintype J]
variable [Fintype Z] [Fintype X] [Fintype Y]

theorem complex_cs {S : Type*} [Fintype S] (f g : S → ℂ) :
    ‖∑ i, conj (f i) * g i‖ ^ 2 ≤ (∑ i, ‖f i‖ ^ 2) * ∑ i, ‖g i‖ ^ 2 := by
  have h : ‖∑ i, conj (f i) * g i‖ ≤ ∑ i, ‖f i‖ * ‖g i‖ := by
    simpa only [norm_mul, Complex.norm_conj] using
      (norm_sum_le Finset.univ (fun i ↦ conj (f i) * g i))
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖f i‖) (fun i ↦ ‖g i‖))

/-- The adjoint is contractive on each vector in the output space. -/
def AdjContract (U : A → Y → I → ℂ) : Prop :=
  ∀ f : A → ℂ, (∑ y, ∑ i, ‖∑ a, conj (U a y i) * f a‖ ^ 2) ≤ ∑ a, ‖f a‖ ^ 2

noncomputable def lhs (U : A → Y → I → ℂ) (L : Z → A → J → ℂ)
    (y : Y) (p : Z × I × J) :=
  ∑ a, conj (U a y p.2.1) * L p.1 a p.2.2

noncomputable def rhs (V : D → X → J → ℂ) (M : Z → D → I → ℂ)
    (x : X) (p : Z × I × J) :=
  ∑ d, conj (V d x p.2.2) * M p.1 d p.2.1

/-- Free endpoint labels y and x occur on the two opposite outer factors. -/
noncomputable def pair (U : A → Y → I → ℂ) (V : D → X → J → ℂ)
    (L : Z → A → J → ℂ) (M : Z → D → I → ℂ) (y : Y) (x : X) :=
  ∑ z, ∑ ad : A × D, conj (∑ j, L z ad.1 j * V ad.2 x j) *
                            (∑ i, U ad.1 y i * M z ad.2 i)

omit [Fintype X] [Fintype Y] in
theorem movement (U : A → Y → I → ℂ) (V : D → X → J → ℂ)
    (L : Z → A → J → ℂ) (M : Z → D → I → ℂ) (y : Y) (x : X) :
    pair U V L M y x = ∑ p : Z × I × J, conj (lhs U L y p) * rhs V M x p := by
  unfold pair lhs rhs
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  let term : A × D → I × J → ℂ := fun ad ij ↦
    conj (L z ad.1 ij.2 * V ad.2 x ij.2) * (U ad.1 y ij.1 * M z ad.2 ij.1)
  calc
    _ = ∑ ad, ∑ ij, term ad ij := by
      apply Finset.sum_congr rfl
      intro ad _
      rw [Fintype.sum_prod_type, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
    _ = ∑ ij, ∑ ad, term ad ij := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ij _
      rw [Fintype.sum_prod_type, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      dsimp [term]
      simp only [map_mul, starRingEnd_self_apply]
      ring

theorem left_budget (U : A → Y → I → ℂ) (L : Z → A → J → ℂ)
    (hU : AdjContract U) :
    (∑ y, ∑ p, ‖lhs U L y p‖ ^ 2) ≤ ∑ z, ∑ j, ∑ a, ‖L z a j‖ ^ 2 := by
  simp only [lhs, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z _
  calc
    _ = ∑ j, ∑ y, ∑ i, ‖∑ a, conj (U a y i) * L z a j‖ ^ 2 := by
      rw [Finset.sum_comm (s := Finset.univ (α := J))]
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hU (fun a ↦ L z a j)

theorem right_budget (V : D → X → J → ℂ) (M : Z → D → I → ℂ)
    (hV : AdjContract V) :
    (∑ x, ∑ p, ‖rhs V M x p‖ ^ 2) ≤ ∑ z, ∑ i, ∑ d, ‖M z d i‖ ^ 2 := by
  simp only [rhs, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z _
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ ↦ hV (fun d ↦ M z d i)

theorem pair_budget (U : A → Y → I → ℂ) (V : D → X → J → ℂ)
    (L : Z → A → J → ℂ) (M : Z → D → I → ℂ)
    (hU : AdjContract U) (hV : AdjContract V) :
    (∑ y, ∑ x, ‖pair U V L M y x‖ ^ 2) ≤
       (∑ z, ∑ j, ∑ a, ‖L z a j‖ ^ 2) * (∑ z, ∑ i, ∑ d, ‖M z d i‖ ^ 2) := by
  calc
    _ ≤ ∑ y, ∑ x, (∑ p, ‖lhs U L y p‖ ^ 2) * (∑ p, ‖rhs V M x p‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro x _
      rw [movement]
      exact complex_cs _ _
    _ = (∑ y, ∑ p, ‖lhs U L y p‖ ^ 2) * (∑ x, ∑ p, ‖rhs V M x p‖ ^ 2) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ ≤ _ := mul_le_mul (left_budget U L hU) (right_budget V M hV)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Two interior contractions on the weighted chain. The first contraction
hypothesis only uses vectors supported on one value of the first input.
The second one only uses individual columns. -/
theorem interior_budget (U V : A → X → X → ℂ) (h : X → ℂ)
    (hU : ∀ x (f : X → ℂ),
      (∑ a, ‖∑ r, U a x r * f r‖ ^ 2) ≤ ∑ r, ‖f r‖ ^ 2)
    (hV : ∀ r s, (∑ b, ‖V b r s‖ ^ 2) ≤ 1) :
    (∑ x, ∑ s, ∑ b, ∑ a,
      ‖∑ r, U a x r * (h x * h r * h s * V b r s)‖ ^ 2) ≤
         (∑ i, ‖h i‖ ^ 2) ^ 3 := by
  calc
    _ ≤ ∑ x, ∑ s, ∑ b, ∑ r, ‖h x * h r * h s * V b r s‖ ^ 2 := by
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro s _
      exact Finset.sum_le_sum fun b _ ↦ hU x (fun r ↦ h x * h r * h s * V b r s)
    _ ≤ ∑ x, ∑ s, ∑ r, ‖h x‖ ^ 2 * ‖h r‖ ^ 2 * ‖h s‖ ^ 2 := by
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro r _
      simp only [norm_mul, mul_pow, ← Finset.mul_sum]
      exact mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (hV r s)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      ring

/-- The squared overlap summed over all row and column labels has no
extra factor from the two intermediate identity maps. -/
theorem sixth_budget {P Q : Type*} [Fintype P] [Fintype Q]
    (U : A → Y → I → ℂ) (V : D → X → J → ℂ)
    (L : P → Z → A → J → ℂ) (M : Q → Z → D → I → ℂ)
    (hU : AdjContract U) (hV : AdjContract V) (w : ℝ)
    (hL : (∑ p, ∑ z, ∑ j, ∑ a, ‖L p z a j‖ ^ 2) ≤ w^3)
    (hM : (∑ q, ∑ z, ∑ i, ∑ d, ‖M q z d i‖ ^ 2) ≤ w^3) :
    (∑ p, ∑ q, ∑ y, ∑ x, ‖pair U V (L p) (M q) y x‖ ^ 2) ≤ w^6 := by
  calc
    _ ≤ ∑ p, ∑ q, (∑ z, ∑ j, ∑ a, ‖L p z a j‖ ^ 2) *
                     (∑ z, ∑ i, ∑ d, ‖M q z d i‖ ^ 2) := by
      apply Finset.sum_le_sum; intro p _
      exact Finset.sum_le_sum fun q _ ↦ pair_budget U V (L p) (M q) hU hV
    _ = (∑ p, ∑ z, ∑ j, ∑ a, ‖L p z a j‖ ^ 2) *
           (∑ q, ∑ z, ∑ i, ∑ d, ‖M q z d i‖ ^ 2) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ ≤ w^3 * w^3 := by
      have ha : 0 ≤ (∑ p, ∑ z, ∑ j, ∑ a, ‖L p z a j‖ ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact mul_le_mul hL hM
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (ha.trans hL)
    _ = _ := by ring

#print axioms complex_cs
#print axioms movement
#print axioms left_budget
#print axioms right_budget
#print axioms pair_budget
#print axioms interior_budget
#print axioms sixth_budget

end StaggeredTraces
