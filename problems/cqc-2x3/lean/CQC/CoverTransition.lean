import CQC.CoverBasis

/-! Change of basis between a joint spectral resolution and a product
basis. No choice of order within a repeated eigenspace is required. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker

variable {Q : Setting} {V : Frame AB} {M : Mat AB} {u : AB → ℝ}

def changeBasis (S : Setting) (W : Frame AB) := star (tensor S) * (W : Mat AB)

def weights (S : Setting) (W : Frame AB) (r k : AB) :=
  Complex.normSq (changeBasis S W r k)

theorem rows_total (S : Setting) (W : Frame AB) (r : AB) :
    ∑ k, weights S W r k = 1 := by
  have h : changeBasis S W * star (changeBasis S W) = 1 := by
    rw [changeBasis, Matrix.star_mul, star_star, Matrix.mul_assoc,
      ← Matrix.mul_assoc (W : Mat AB), onto, one_mul, tensor_left]
  have e := congrArg (fun N : Mat AB => N r r) h
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
    Matrix.one_apply_eq, Complex.star_def, Complex.mul_conj] at e
  apply Complex.ofReal_injective
  simpa only [weights, Complex.ofReal_sum, Complex.ofReal_one] using e

theorem columns_total (S : Setting) (W : Frame AB) (k : AB) :
    ∑ r, weights S W r k = 1 := by
  have h : star (changeBasis S W) * changeBasis S W = 1 := by
    rw [changeBasis, Matrix.star_mul, star_star, Matrix.mul_assoc,
      ← Matrix.mul_assoc (tensor S), tensor_right, one_mul, isometry]
  have e := congrArg (fun N : Mat AB => N k k) h
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
    Matrix.one_apply_eq, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at e
  apply Complex.ofReal_injective
  simpa only [weights, Complex.ofReal_sum, Complex.ofReal_one] using e

theorem diagonal_transport (S : Setting) (h : Resolves M V u) (i : A) (j : B) :
    ∑ k, weights S V (i,j) k * u k = bornTable S M i j := by
  have e : changeBasis S V * diagR u * star (changeBasis S V) =
      star (tensor S) * M * tensor S := by
    unfold Resolves at h
    rw [changeBasis, ← h, Matrix.star_mul, star_star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Mat AB), onto, one_mul,
      ← Matrix.mul_assoc (V : Mat AB), onto, one_mul]
  have v (r k : AB) :
      changeBasis S V r k * (u k : ℂ) * star (changeBasis S V r k) =
        ((weights S V r k * u k : ℝ) : ℂ) := by
    rw [mul_right_comm, Complex.ofReal_mul]
    exact congrArg (· * (u k : ℂ)) (Complex.mul_conj _)
  rw [bornTable, ← e, Matrix.mul_apply]
  simp only [diagR, mul_diagonal, star_eq_conjTranspose, conjTranspose_apply, v,
    Complex.re_sum, Complex.ofReal_re]

theorem matches_spectrum {N : Mat AB} {d : AB → ℝ}
    (h : Resolves M V u) (t : star (tensor Q) * N * tensor Q = diagR d) :
    (∀ r k, weights Q V r k = 0 ∨ u k = d r) ↔ M = N := by
  have e : changeBasis Q V * diagR u = star (tensor Q) * M * (V : Mat AB) := by
    unfold Resolves at h
    rw [changeBasis, ← h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Mat AB), onto, one_mul]
  have f : diagR d * changeBasis Q V = star (tensor Q) * N * (V : Mat AB) := by
    rw [changeBasis, ← t]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (tensor Q), tensor_right, one_mul]
  have he : changeBasis Q V * diagR u = diagR d * changeBasis Q V ↔ M = N := by
    rw [e,f]
    refine ⟨fun eq => ?_, fun eq => by rw [eq]⟩
    have a := congrArg (fun X : Mat AB => tensor Q * X * star (V : Mat AB)) eq
    simp only [Matrix.mul_assoc] at a
    rw [← Matrix.mul_assoc (tensor Q), tensor_right, one_mul,
      ← Matrix.mul_assoc (tensor Q), tensor_right, one_mul, onto, Matrix.mul_one,
      Matrix.mul_one] at a
    exact a
  rw [← he]
  constructor
  · intro z
    ext r k : 1
    rw [diagR, diagR, mul_diagonal, diagonal_mul]
    rcases z r k with h0|h0
    · rw [Complex.normSq_eq_zero.mp h0, zero_mul, mul_zero]
    · rw [h0, mul_comm]
  · intro z r k
    by_cases h0 : changeBasis Q V r k = 0
    · exact .inl (Complex.normSq_eq_zero.mpr h0)
    have a := congrArg (fun X : Mat AB => X r k) z
    simp only [diagR, mul_diagonal, diagonal_mul] at a
    rw [mul_comm (changeBasis Q V r k)] at a
    exact .inr (Complex.ofReal_injective (mul_right_cancel₀ h0 a))

end CQC.Cover.Physical
