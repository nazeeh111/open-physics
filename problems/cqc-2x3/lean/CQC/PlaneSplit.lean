import CQC.Born

/-! Direct qutrit geometry in the support argument. The two vectors
spanning the plane need not be real in the original coordinates. -/

noncomputable section
namespace CQC.Born
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A vector along a measured ray forces the other readout to be uniform.
We avoid choosing a complex phase. -/
theorem unit_mass_unbiased (Q R : Basis3 E)
    (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/3) {u : E} (hu : ‖u‖ = 1)
    (i : Fin 3) (h : prob Q u i = 1) (j : Fin 3) : prob R u j = 1/3 := by
  have h0 : ⟪Q i, u - ⟪Q i,u⟫_ℂ • Q i⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Q.orthonormal.1 i]
    simp
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (⟪Q i,u⟫_ℂ • Q i) (u - ⟪Q i,u⟫_ℂ • Q i)
    (by rw [inner_smul_left, h0, mul_zero])
  unfold prob at h
  rw [add_sub_cancel, norm_smul, Q.orthonormal.1 i, mul_one, hu] at e
  have hv : u = ⟪Q i,u⟫_ℂ • Q i := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (by nlinarith only [e,h] : ‖u - ⟪Q i,u⟫_ℂ • Q i‖ ^ 2 = 0)))
  have hr : ‖⟪R j,Q i⟫_ℂ‖^2 = 1/3 := by
    rw [← inner_conj_symm, RCLike.norm_conj, hm]
  unfold prob
  rw [hv, inner_smul_right, norm_mul, mul_pow, h, hr, one_mul]

private theorem one_of_disjoint (p q : Fin 3 → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hd : ∀ i, p i * q i = 0) :
    (∃ i, p i = 1) ∨ (∃ i, q i = 1) := by
  rw [Fin.sum_univ_three] at hp hq
  rcases mul_eq_zero.mp (hd 0) with a|a <;>
    rcases mul_eq_zero.mp (hd 1) with b|b <;>
      rcases mul_eq_zero.mp (hd 2) with c|c <;>
        first | exact Or.inl ⟨0, by linarith⟩ | exact Or.inl ⟨1, by linarith⟩ |
          exact Or.inl ⟨2, by linarith⟩ | exact Or.inr ⟨0, by linarith⟩ |
          exact Or.inr ⟨1, by linarith⟩ | exact Or.inr ⟨2, by linarith⟩

/-- Two perfect records in the first readout cannot remain disjoint
in the second readout. No orthogonality hypothesis on u,v is needed. -/
theorem disjoint_obstruction (Q R : Basis3 E)
    (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/3) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hd : ∀ i, prob Q u i * prob Q v i = 0) :
    ∑ j, prob R u j * prob R v j = 1/3 := by
  have total (S : Basis3 E) (w : E) (hw : ‖w‖ = 1) : ∑ i, prob S w i = 1 := by
    simp only [prob, S.sum_sq_norm_inner, hw, one_pow]
  rcases one_of_disjoint _ _ (total Q u hu) (total Q v hv) hd with ⟨i,h⟩|⟨i,h⟩
  · simp only [unit_mass_unbiased Q R hm hu i h, ← mul_sum, total R v hv, mul_one]
  · simp only [unit_mass_unbiased Q R hm hv i h, ← sum_mul, total R u hu, one_mul]

/-- On the plane spanned by q and r, the direction r orthogonalized
against q has squared overlap 1/2 with either other ray of Q. -/
def otherRay (q r : E) := (Real.sqrt (3/2) : ℂ) • (r - ⟪q,r⟫_ℂ • q)

theorem split_readout (Q R : Basis3 E)
    (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/3) (i j k : Fin 3) (a b : ℂ) :
    prob Q (a • Q i + b • otherRay (Q i) (R j)) k =
      if k = i then ‖a‖ ^ 2 else ‖b‖ ^ 2 / 2 := by
  unfold prob otherRay
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_sub_right, inner_smul_right]
  have he : ⟪Q k,Q i⟫_ℂ = if k = i then 1 else 0 :=
    (orthonormal_iff_ite.mp Q.orthonormal) k i
  by_cases e : k = i
  · subst k
    simp [he]
  simp only [he, if_neg e, mul_zero, sub_zero, zero_add]
  rw [norm_mul, mul_pow,
      norm_mul, mul_pow, hm, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/2)]
  ring

end CQC.Born
