import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.NormNum

/-! Two unit vectors in one orbit span contradict orthonormality
of the union of both error orbits, for Hermitian errors. -/
namespace Q733.HammingBessel
open Finset
open scoped ComplexConjugate
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [Fintype ι]

theorem expansion (u : ι → E) (h : Orthonormal ℂ u) (a : ι → ℂ) :
    ∑ i, ‖@inner ℂ _ _ (u i) (∑ j, a j • u j)‖^2 = ‖∑ j, a j • u j‖^2 := by
  simp_rw [h.inner_right_fintype a]
  have p := h.inner_sum a a (s := univ)
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E, p, map_sum]
  refine sum_congr rfl ?_
  intro i _
  change ‖a i‖ ^ 2 = (conj (a i) * a i).re
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem orbit_sum (T : ι → E → E) (ψ y : E)
    (herm : ∀ i a b, @inner ℂ _ _ (T i a) b = @inner ℂ _ _ a (T i b))
    (orth : Orthonormal ℂ (fun i => T i ψ)) (hy : ‖y‖=1)
    (membership : ∃ a : ι → ℂ, y = ∑ i, a i • T i ψ) :
    (∑ i, ‖@inner ℂ _ _ (T i y) ψ‖^2) = 1 := by
  have g : ∀ i, ‖@inner ℂ _ _ (T i y) ψ‖ = ‖@inner ℂ _ _ (T i ψ) y‖ := by
    intro i
    rw [herm i y ψ]
    exact norm_inner_symm (𝕜 := ℂ) y (T i ψ)
  simp_rw [g]
  obtain ⟨a,eq⟩ := membership
  rw [eq, expansion (fun i => T i ψ) orth a, ← eq, hy, one_pow]

theorem obstruction (T : ι → E → E) (ψ : E) (v : Fin 2 → E)
    (herm : ∀ i a b, @inner ℂ _ _ (T i a) b = @inner ℂ _ _ a (T i b))
    (hp : ‖ψ‖ = 1) (unit : ∀ j, ‖v j‖ = 1)
    (orth : Orthonormal ℂ (fun i => T i ψ))
    (both : Orthonormal ℂ (fun z : Fin 2 × ι => T z.2 (v z.1)))
    (mem : ∀ j, ∃ a : ι → ℂ, v j = ∑ i, a i • T i ψ) : False := by
  have bound := both.sum_inner_products_le (s := univ) ψ
  have mass := fun j => orbit_sum T ψ (v j) herm orth (unit j) (mem j)
  rw [Fintype.sum_prod_type, hp] at bound
  simp_rw [mass] at bound
  norm_num at bound

end
end Q733.HammingBessel
