import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite entropy and projection calculations for
"Boundary conditioning on refining gauge lattices".
Here the information assumptions are inequalities and identities for
an entropy table. No measure construction or infinite limit is formalized.
-/

namespace HistoryInformation

section Entropy

variable {α : Type*} [SemilatticeSup α]

def cmi (h : α → ℝ) (a b c : α) : ℝ :=
  h (a ⊔ c) + h (b ⊔ c) - h c - h (a ⊔ b ⊔ c)

def mi (h : α → ℝ) (a b : α) : ℝ :=
  h a + h b - h (a ⊔ b)

/-- Entropy chain rule, with joint observations represented by joins. -/
theorem chain (h : α → ℝ) (a b c d : α) :
    cmi h (a ⊔ b) c d = cmi h a c d + cmi h b c (a ⊔ d) := by
  simp only [cmi, sup_assoc, sup_left_comm, sup_comm]
  ring

/-- At one Markov step, the latest observation may have additional
conditioning from older levels. It is bounded by observing only the
latest exterior when the entire latest field is on the first side. -/
theorem remote (h : α → ℝ) (A V O P Q : α) (h₀ : O ≤ P) (h₁ : O ≤ V)
    (hm : cmi h (P ⊔ A) Q V = 0) (hc : 0 ≤ cmi h P Q O)
    (hd : 0 ≤ cmi h V Q (P ⊔ A)) :
    cmi h A Q P ≤ cmi h V Q O := by
  have ht := chain h (P ⊔ A) V Q O
  have hu := chain h V (P ⊔ A) Q O
  have ha : P ⊔ A ⊔ O = P ⊔ A :=
    sup_eq_left.mpr (h₀.trans le_sup_left)
  rw [chain h P A Q O, ha, sup_eq_left.mpr h₀] at ht
  rw [sup_comm V (P ⊔ A), sup_eq_left.mpr h₁, hm, add_zero] at hu
  linarith only [ht, hu, hc, hd]

/-- The three terms used to coarsen two separated regions. -/
theorem two_regions (h : α → ℝ) (u v j k : α)
    (hmono : mi h u v ≤ mi h (u ⊔ j) (v ⊔ k)) :
    mi h u v ≤ mi h j k + cmi h u (v ⊔ k) j + cmi h v j k := by
  apply hmono.trans_eq
  simp only [mi, cmi, sup_assoc, sup_left_comm, sup_comm]
  ring

end Entropy

/-- Conditional independence identifies a product with the product
of its two boundary predictors, here in finite weighted form. -/
theorem boundary {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (p : ι → ℝ) (q : ι → κ → ℝ) (r : ι → τ → ℝ)
    (f : κ → ℝ) (g : τ → ℝ) :
    (∑ i, ∑ j, ∑ k, p i * q i j * r i k * f j * g k) =
      ∑ i, p i * (∑ j, q i j * f j) * (∑ k, r i k * g k) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc (p i), Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms chain
#print axioms remote
#print axioms two_regions
#print axioms boundary

end HistoryInformation
