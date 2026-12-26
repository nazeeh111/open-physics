import CQC.ScoreLaws

/-! Linear and quadratic functions of the centered measured scores.
No simplicity or nonzero-eigenvalue assumption is used. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem mapped_zero (Q : Setting) (M : Mat AB) :
    mapped Q M (fun _ => 0) = 0 := by
  simp [mapped,likelihood,inFrame,diagR]

theorem mapped_scale (Q : Setting) (M : Mat AB) (k : ℝ) (p : ℝ → ℝ) :
    mapped Q M (fun s => k*p s) = k • mapped Q M p := by
  have he (Y : Frame B) (N : Mat B) :
      coordinates Y (k • N) = k • coordinates Y N := by
    rw [coordinates,Matrix.mul_smul,Matrix.smul_mul,coordinates]
  apply coordinates_injective Q.second
  rw [he,mapped,mapped,likelihood,likelihood,coordinates_inFrame,coordinates_inFrame]
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [diagR,Complex.real_smul]
  simp [diagR,diagonal_apply,h]

theorem mapped_linear (Q : Setting) (M : Mat AB) (k : ℝ) :
    mapped Q M (fun s => k*s) = k • centeredScore Q M := by
  rw [← mapped_id]
  exact mapped_scale Q M k id

theorem mapped_quadratic (Q : Setting) (M : Mat AB) (k : ℝ) :
    mapped Q M (fun s => k*s^2) = k • (centeredScore Q M*centeredScore Q M) := by
  rw [← mapped_id,mapped_product,mapped_scale]
  simp only [sq,id_eq]

end CQC.Cover.Physical.Bloch
