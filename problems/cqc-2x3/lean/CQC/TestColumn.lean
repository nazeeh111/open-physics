import CQC.TestReflection
import CQC.TestBinary

/-! A retained qubit column contributes the square of the off-diagonal
Bloch components multiplied by the scalar inverse logarithmic mean.
The basis phases are arbitrary. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing
open scoped Matrix ComplexOrder ComplexConjugate

theorem erase_spectrum {X : Mat A} (h : X.PosSemidef) :
    Resolves (Testing.erase id X) 1 (observed 1 X) := by
  change coordinates 1 (Testing.erase id X) = _
  rw [coords_id]
  ext i j : 1
  by_cases he : i = j
  · subst j
    rw [diagR,diagonal_apply_eq,observed_real 1 h,coords_id]
    simp [Testing.erase]
  simp [Testing.erase,diagR,diagonal_apply,he]

theorem erased_quadratic {X : Mat A} (h : X.PosDef) :
    quadratic (Testing.erase id X) (X - Testing.erase id X) =
      2 * ‖X 0 1‖^2 / Fisher.logMean (observed 1 X 0) (observed 1 X 1) := by
  have hc := erase_pd id h
  have hp : (Testing.erase id X + (X - Testing.erase id X)).PosDef := by
    rw [show Testing.erase id X + (X - Testing.erase id X) = X by abel]
    exact h
  have hm : (Testing.erase id X + -(X - Testing.erase id X)).PosDef := by
    rw [erase_reflected]
    exact frame_pd _ h
  have he : ‖X 1 0‖ = ‖X 0 1‖ := by
    have e : conj (X 0 1) = X 1 0 := h.isHermitian.apply 1 0
    rw [← e,RCLike.norm_conj]
  rw [quadratic_eq hc hp hm (h.isHermitian.sub hc.isHermitian) (erase_spectrum h.posSemidef),
    coords_id,Fisher.energy]
  simp only [Fin.sum_univ_two,sub_apply,Testing.erase,id_eq,if_true,show (0:A) ≠ 1 by decide,
    show (1:A) ≠ 0 by decide,if_false,sub_self,norm_zero,sub_zero,he,
    Fisher.logMean_comm (observed 1 X 1) (observed 1 X 0)]
  ring

theorem column_quadratic {X Z : Frame A} (hp : unbiased X Z) {M : Mat A} (h : M.PosDef) :
    quadratic (Testing.erase id (coordinates Z M))
      (coordinates Z M - Testing.erase id (coordinates Z M)) =
      mass M * ((u X M ^ 2 + w X Z M ^ 2) * Hidden.f ((u Z M)^2)) := by
  have ho : observed 1 (coordinates Z M) = observed Z M := by
    funext i
    rw [observed,coords_id]
    rfl
  rw [erased_quadratic (frame_pd Z h),ho,div_eq_mul_one_div,binary_logMean Z h]
  have e := off_length hp h.posSemidef
  have hm := mass_pos h
  field_simp
  linarith only [congrArg (fun r : ℝ => r * Hidden.f ((u Z M)^2)) e]

end CQC.Cover.Physical.Bloch
