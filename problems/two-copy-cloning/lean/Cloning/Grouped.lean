import Cloning.Bounds

/-! Bound on the coefficients of the input variations. -/

namespace Cloning.Variational
noncomputable section

/-- Group rows by their source vectors. A row can use any contraction
of its source. Unused slots may have coefficient zero. The index k
collects the block, factor column and input sector. -/
theorem groupedInput {κ J ι E : Type*} [Fintype κ] [Fintype J] [Fintype ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : κ → J → ι → ℝ) (g : J → E) (v : κ → J → ι → E)
    (hv : ∀ k j i, ‖v k j i‖ ≤ ‖g j‖) (hg : ∑ j, ‖g j‖ ^ 2 = 1) :
    ∑ k, ‖∑ j, ∑ i, f k j i • v k j i‖ ^ 2 ≤
      ∑ k, ∑ j, (∑ i, |f k j i|) ^ 2 := by
  refine Finset.sum_le_sum fun k _ => ?_
  have h : ‖∑ j, ∑ i, f k j i • v k j i‖ ≤ ∑ j, (∑ i, |f k j i|) * ‖g j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv k j i) (abs_nonneg _)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => ∑ i, |f k j i|) (fun j => ‖g j‖)
  rw [hg,mul_one] at cs
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans cs

end
end Cloning.Variational
