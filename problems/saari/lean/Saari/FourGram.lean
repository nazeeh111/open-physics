import Saari.MechanicsRigid
import Mathlib.Tactic.LinearCombination

/-!
# Four derivatives of the centered Gram matrix at one time

The first two tests force the first two derivatives of every spring
coefficient to vanish. The next two then have the frozen-coefficient
form. This file works at a single configuration, without an assumption
on its rank or any separation of frequencies.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Saari.Mechanics

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coupling (G : ℝ) (x : ι → E) (i j : ι) := G / ‖x i - x j‖ ^ 3

omit [Fintype ι] [InnerProductSpace ℝ E] in
theorem coupling_symm (G : ℝ) (x : ι → E) (i j : ι) :
    coupling G x i j = coupling G x j i := by
  simp only [coupling, norm_sub_rev (x i)]

theorem spring_acceleration (G : ℝ) (m : ι → ℝ) (x : ι → E) :
    spring m (coupling G x) x = acceleration G m x := by
  ext i
  unfold spring coupling acceleration
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_sub (x i) (x j), smul_neg, ← neg_smul]
  congr 1
  ring

/-- These are the four frozen derivative arrays, evaluated using the
initial positions and velocities alone. The first two are the exact
Newtonian derivatives. The last two are exact when the first two vanish. -/
structure FourGram (m : ι → ℝ) (c : ι → ι → ℝ) (x v : ι → E) : Prop where
  first (i j : ι) : ⟪x i, v j⟫ + ⟪v i, x j⟫ = 0
  second (i j : ι) : ⟪x i, spring m c x j⟫ + ⟪spring m c x i, x j⟫ +
    2 * ⟪v i, v j⟫ = 0
  third (i j : ι) : ⟪x i, spring m c v j⟫ + ⟪spring m c v i, x j⟫ +
    3 * ⟪v i, spring m c x j⟫ + 3 * ⟪spring m c x i, v j⟫ = 0
  fourth (i j : ι) :
    ⟪x i, spring m c (spring m c x) j⟫ + ⟪spring m c (spring m c x) i, x j⟫ +
    4 * ⟪v i, spring m c v j⟫ + 4 * ⟪spring m c v i, v j⟫ +
    6 * ⟪spring m c x i, spring m c x j⟫ = 0

namespace FourGram

variable {m : ι → ℝ} {c : ι → ι → ℝ} {x v : ι → E} (h : FourGram m c x v)
include h

private theorem first_right (i j : ι) :
    ⟪x i, spring m c v j⟫ + ⟪v i, spring m c x j⟫ = 0 := by
  simp only [spring, inner_sum, real_inner_smul_right, inner_sub_right,
    ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_eq_zero fun k _ => mul_eq_zero.mpr
    (Or.inr (by linarith only [h.first i k,h.first i j]))

private theorem second_right (i j : ι) :
    ⟪x i, spring m c (spring m c x) j⟫ + ⟪spring m c x i, spring m c x j⟫ +
      2 * ⟪v i, spring m c v j⟫ = 0 := by
  let p := spring m c x
  change ⟪x i, spring m c p j⟫ + ⟪p i, spring m c x j⟫ + 2 * ⟪v i, spring m c v j⟫ = 0
  simp only [spring, inner_sum, real_inner_smul_right, inner_sub_right,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h₁ : ⟪x i, p k⟫ + ⟪p i, x k⟫ + 2 * ⟪v i, v k⟫ = 0 := h.second i k
  have h₂ : ⟪x i, p j⟫ + ⟪p i, x j⟫ + 2 * ⟪v i, v j⟫ = 0 := h.second i j
  linear_combination c j k * m k * (h₁ - h₂)

/-- Velocity Gram derivatives vanish as well. No basis choices are needed. -/
theorem velocity (i j : ι) :
    ⟪v i, spring m c x j⟫ + ⟪spring m c x i, v j⟫ = 0 ∧
    ⟪v i, spring m c v j⟫ + ⟪spring m c v i, v j⟫ +
      2 * ⟪spring m c x i, spring m c x j⟫ = 0 := by
  have h₁ := h.first_right j i
  rw [real_inner_comm (spring m c v i), real_inner_comm (spring m c x i)] at h₁
  have h₂ := h.second_right j i
  rw [real_inner_comm (spring m c (spring m c x) i),
      real_inner_comm (spring m c x i), real_inner_comm (spring m c v i)] at h₂
  constructor
  · linarith only [h.first_right i j,h₁,h.third i j]
  · linarith only [h.second_right i j,h₂,h.fourth i j]

/-- One generator carries both position to velocity and velocity to force. -/
theorem generator [FiniteDimensional ℝ E] (hm : ∀ i, 0 < m i)
    (hc : ∀ i j, c i j = c j i) :
    ∃ A : E →L[ℝ] E, (∀ z w, ⟪A z, w⟫ = -⟪z, A w⟫) ∧
      (∀ i, A (x i) = v i) ∧ ∀ i, A (v i) = spring m c x i := by
  let R : ι ⊕ ι → E := Sum.elim x v
  let W : ι ⊕ ι → E := Sum.elim v (spring m c x)
  let K := Submodule.span ℝ (Set.range R)
  have hq (i : ι) : x i ∈ K := Submodule.subset_span ⟨Sum.inl i,rfl⟩
  have hw (k : ι ⊕ ι) : W k ∈ K := by
    rcases k with i | i
    · exact Submodule.subset_span ⟨Sum.inr i,rfl⟩
    · change spring m c x i ∈ K
      exact K.sum_mem fun j _ => K.smul_mem _ (K.sub_mem (hq j) (hq i))
  have hp := mixed_vanish hm hc x v h.second (fun i j => (h.velocity i j).2)
  have hsk (k l : ι ⊕ ι) : ⟪W k, R l⟫ + ⟪R k, W l⟫ = 0 := by
    rcases k with i | i <;> rcases l with j | j
    · rw [add_comm]
      exact h.first i j
    · rw [add_comm]
      exact hp i j
    · change ⟪spring m c x i, x j⟫ + ⟪v i, v j⟫ = 0
      rw [real_inner_comm (x j), real_inner_comm (v j)]
      exact hp j i
    · rw [add_comm]
      exact (h.velocity i j).1
  obtain ⟨A,hA,hW⟩ := exists_skew_extension R W hw hsk
  exact ⟨A,hA,fun i => hW (Sum.inl i),fun i => hW (Sum.inr i)⟩

end FourGram
end Saari.Mechanics
