import CQC.RayApplication
import CQC.RayWhitening
import CQC.RayGrid

/-! Exact weights and entropy bounds with grid and spectral
hypotheses. The independent integer checks supply the finite
Gram certificates outside Lean. -/

noncomputable section
namespace CQC.Ray

open CQC.Entropy CQC.Hidden CQC.Hidden.Weights CQC.Hidden.Spectral

def factor (β : ℝ) := Real.sqrt (1+β^2+2*β/3)

theorem factor_pos {β : ℝ} (hb : 0 ≤ β) : 0 < factor β := by
  unfold factor
  positivity

theorem equal_factor : factor 1 = Real.sqrt (8/3) := by norm_num [factor]

theorem first_factor : factor (2/5) = Real.sqrt (107/3)/5 := by
  have h : Real.sqrt (107/3) / 5 = Real.sqrt ((107/3)/5^2) := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 107/3),Real.sqrt_sq (by norm_num)]
  rw [h]
  norm_num [factor]

theorem second_factor : factor (5/2) = Real.sqrt (107/3)/2 := by
  have h : Real.sqrt (107/3) / 2 = Real.sqrt ((107/3)/2^2) := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 107/3),Real.sqrt_sq (by norm_num)]
  rw [h]
  norm_num [factor]

variable {δ : Type*} [Fintype δ] {β : ℝ}

abbrev GridCertificate (δ : Type*) [Fintype δ] (β : ℝ) :=
  Certificate δ (weighted firstGrid otherGrid β) (factor β)

theorem grid_cost (C : GridCertificate δ β) (hb : 0 ≤ β) (p q : Grid → ℝ) :
    (joint p q).low * (1+β-factor β) ≤
      cost (fun i => subform (firstGrid i) p q) +
      β * cost (fun i => subform (otherGrid i) p q) :=
  arbitrary_pair first_resolution other_resolution C (factor_pos hb) hb p q

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {A K : Type*} [Fintype A] [Fintype K]
variable {z x y : ℝ} {U : OrthonormalBasis K ℂ E} {l : K → ℝ}
  {R : ClosedLaw (Fin 3) x z y} {D : Blocks U l R A}

theorem raw_test (hl : ∀ i, 0 ≤ l i) (b : BinaryData F D)
    (C : GridCertificate δ β) (hb : 0 ≤ β) (p q : Grid → ℝ)
    (hm : b.forms = fun i => subform (firstGrid i) p q) :
    (crossedTerm R + Recovery.gain * max 0 ((joint p q).low*(1+β-factor β) -
      β*cost (fun i => subform (otherGrid i) p q))) / Real.log 2 ≤ b.gapBits := by
  apply le_trans _ (data_ineq hl b)
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ Recovery.gain_pos.le
  apply max_le
  · exact Finset.sum_nonneg fun _ _ => columns_pos _ _
  · rw [hm]
    exact sub_le_iff_le_add.mpr (grid_cost C hb p q)

/-- In the positive case we give explicit normalized coordinates
on the same real two-dimensional subspace of matrices. -/
theorem normalized_test (hl : ∀ i, 0 ≤ l i) (b : BinaryData F D)
    (C : GridCertificate δ β) (hb : 0 ≤ β) (p q : Grid → ℝ)
    (hm : b.forms = fun i => subform (firstGrid i) p q)
    (hpos : 0 < (joint p q).low) :
    ∃ (u v : Grid → ℝ) (r s t : ℝ), joint u v = Form.idForm ∧
      p = combine r 0 u v ∧ q = combine s t u v ∧
      (crossedTerm R + Recovery.gain * ((joint p q).low *
        max 0 (1+β-factor β-β*cost (fun i => subform (otherGrid i) u v)))) /
        Real.log 2 ≤ b.gapBits := by
  obtain ⟨u,v,r,s,t,he,hp,hq⟩ := whiten p q hpos
  refine ⟨u,v,r,s,t,he,hp,hq,?_⟩
  rw [hp,hq,joint_change,he]
  have hg := realize first_resolution other_resolution u v he β
  apply corrected_bound hl b C hg (factor_pos hb) hb r s 0 t
  rw [hm,hp,hq]
  simp only [subform_change]

end CQC.Ray
