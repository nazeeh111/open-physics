import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite-fibre cancellations on connected face sets. The local geometry
supplies a crossing link on every nontrivial cut. The projections on
infinite-volume Gibbs states and their identification are analytic. -/
noncomputable section
open Finset
namespace YangMills.Planes
variable {Ω ι κ : Type*} [Fintype Ω]

/-- Replacing one link by its entire fibre cancels any centered factor
when the rest of the integrand is unchanged. No commutativity is needed. -/
theorem move [Fintype κ] [Nonempty κ] (p f g : Ω → ℝ) (τ : κ → Equiv.Perm Ω)
    (hp : ∀ z x, p (τ z x) = p x) (hg : ∀ z x, g (τ z x) = g x)
    (hf : ∀ x, ∑ z, f (τ z x) = 0) :
    (∑ x, p x * (f x * g x)) = 0 := by
  have id (z : κ) :
      (∑ x, p x * (f (τ z x) * g x)) = ∑ x, p x * (f x * g x) := by
    calc
      _ = ∑ x, p (τ z x) * (f (τ z x) * g (τ z x)) :=
        sum_congr rfl fun x _ => by rw [hp,hg]
      _ = _ := Equiv.sum_comp (τ z) (fun x => p x * (f x * g x))
  have h : (∑ z, ∑ x, p x * (f (τ z x) * g x)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    rw [← mul_sum,← sum_mul,hf,zero_mul,mul_zero]
  simp only [id,sum_const,card_univ,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- An active graph supplies an incident free edge from face i to
the complementary face j. Only i and j can use that edge. -/
theorem cut [Fintype κ] [Nonempty κ] (p : Ω → ℝ) (F : ι → Ω → ℝ)
    (s : Finset ι) (i j : ι) (hi : i ∈ s) (hj : j ∉ s)
    (τ : κ → Equiv.Perm Ω) (hp : ∀ z x, p (τ z x) = p x)
    (hb : ∀ r, r ≠ i → r ≠ j → ∀ z x, F r (τ z x) = F r x)
    (hc : ∀ x, ∑ z, F i (τ z x) = 0) :
    ∑ x, p x * (∏ r ∈ s, F r x) = 0 := by
  classical
  let g (x : Ω) := ∏ r ∈ s.erase i, F r x
  have h (x : Ω) : (∏ r ∈ s, F r x) = F i x * g x :=
    (mul_prod_erase s (fun r => F r x) hi).symm
  simp_rw [h]
  refine move p (F i) g τ hp ?_ hc
  intro z x
  refine prod_congr rfl fun r hr => ?_
  obtain ⟨hne,hmem⟩ := mem_erase.mp hr
  exact hb r hne (fun e => hj (e ▸ hmem)) z x

def moment (p : Ω → ℝ) (F : ι → Ω → ℝ) (s : Finset ι) : ℝ :=
  ∑ x, p x * (∏ r ∈ s, F r x)

def weight (p : Ω → ℝ) (F : ι → Ω → ℝ) (s : Finset ι) : ℝ :=
  ∑ x, p x * (∏ r ∈ s, (1 + F r x))

theorem expand (p : Ω → ℝ) (F : ι → Ω → ℝ) (s : Finset ι) :
    weight p F s = ∑ t ∈ s.powerset, moment p F t := by
  unfold weight moment
  simp_rw [prod_one_add,mul_sum]
  exact sum_comm

theorem openFaces (p : Ω → ℝ) (F : ι → Ω → ℝ) (s : Finset ι)
    (one : ∑ x, p x = 1)
    (h : ∀ t ⊆ s, t ≠ ∅ → moment p F t = 0) :
    weight p F s = 1 := by
  classical
  rw [expand, sum_eq_single (∅ : Finset ι)]
  · simpa [moment] using one
  · exact fun t ht hne => h t (mem_powerset.mp ht) hne
  · simp

/-- All proper nonempty moments vanish. Dropping one factor gives
the sharp bound independent of the area, including fixed perimeters. -/
theorem plane (p : Ω → ℝ) (F : ι → Ω → ℝ) (s : Finset ι)
    (i : ι) (hi : i ∈ s) (k : ℝ)
    (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1)
    (hb : ∀ x r, 0 ≤ 1 + F r x ∧ 1 + F r x ≤ k)
    (h : ∀ t ⊆ s, t ≠ ∅ → t ≠ s → moment p F t = 0) :
    weight p F s = 1 + moment p F s ∧
    -1 ≤ moment p F s ∧ moment p F s ≤ k-1 := by
  classical
  have ne : (∅ : Finset ι) ≠ s := by
    intro e
    rw [← e] at hi
    simp at hi
  have hs : s ∈ s.powerset := mem_powerset.mpr Subset.rfl
  have ident : weight p F s = 1 + moment p F s := by
    rw [expand,← sum_erase_add _ _ hs]
    congr 1
    rw [sum_eq_single (∅ : Finset ι)]
    · simpa [moment] using one
    · intro t ht hne
      obtain ⟨hd,hh⟩ := mem_erase.mp ht
      exact h t (mem_powerset.mp hh) hne hd
    · simp [ne]
  have dropped : weight p F (s.erase i) = 1 := by
    refine openFaces p F _ one fun t ht he => ?_
    refine h t (ht.trans (erase_subset _ _)) he ?_
    intro eq
    subst t
    exact (mem_erase.mp (ht hi)).1 rfl
  have pos : 0 ≤ weight p F s := by
    refine sum_nonneg fun x _ => mul_nonneg (hp x) ?_
    exact prod_nonneg fun r _ => (hb x r).1
  have top : weight p F s ≤ k := by
    calc
      _ ≤ k * weight p F (s.erase i) := by
        unfold weight
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [← mul_prod_erase s (fun r => 1 + F r x) hi, mul_left_comm k]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hb x i).2 (prod_nonneg fun r _ => (hb x r).1))
          (hp x)
      _ = k := by rw [dropped,mul_one]
  exact ⟨ident, by linarith only [pos,ident], by linarith only [top,ident]⟩

#print axioms move
#print axioms cut
#print axioms expand
#print axioms openFaces
#print axioms plane

end YangMills.Planes
