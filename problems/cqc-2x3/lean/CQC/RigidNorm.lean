import CQC.SmallJordan

/-! Squared Hilbert--Schmidt bounds with the commutators explicit.
The inputs use upper bounds on ordinary operator norms. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch.Near
open Matrix CQC.Testing CQC.CentralMatrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2200000

theorem parallelogram (A B : Mat Physical.B) :
    hs (A+B) + hs (A-B) = 2*hs A+2*hs B := by
  simp only [hs,conjTranspose_add,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.add_mul,Matrix.mul_add,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

theorem add_bound (A B : Mat Physical.B) : hs (A+B) ≤ 2*hs A+2*hs B := by
  linarith only [parallelogram A B,hs_nonneg (A-B)]

theorem sub_bound (A B : Mat Physical.B) : hs (A-B) ≤ 2*hs A+2*hs B := by
  linarith only [parallelogram A B,hs_nonneg (A+B)]

theorem reflect (X Y : Mat B) : (trace (Yᴴ*X)).re = (trace (Xᴴ*Y)).re := by
  rw [← conjTranspose_conjTranspose X,← conjTranspose_mul,trace_conjTranspose]
  simp [Complex.star_def]

theorem young (X Y : Mat B) (r : ℝ) :
    0 ≤ r^2 * hs X + hs Y + 2*r*(trace (Xᴴ*Y)).re := by
  have e := hs_nonneg (r • X + Y)
  simp only [hs,conjTranspose_add,conjTranspose_smul,star_trivial,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul,reflect X Y] at e
  unfold hs
  linarith only [e]

variable {U P : Mat B} {a b : ℝ}

theorem swap_cost (T : Mat B) (hu : U.IsHermitian)
    (su : Size U a) (sp : Size P b) :
    hs (P*U*T) ≤ 2*a^2*hs (P*T) + 2*b^2*hs (U*T-T*U) := by
  have e : P*U*T = P*T*U + P*(U*T-T*U) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,add_sub_cancel]
  have h := add_bound (P*T*U) (P*(U*T-T*U))
  rw [e]
  linarith only [h,right_bound su.squared hu.eq (P*T),left_bound sp.squared (U*T-T*U)]

theorem symmetric_cost (T : Mat B) (hu : U.IsHermitian)
    (su : Size U a) (sp : Size P b) :
    hs (symmProd U P*T) ≤ 3/2*a^2*hs (P*T) + b^2*hs (U*T-T*U) := by
  rw [symmProd,Matrix.smul_mul,hs_scale,Matrix.add_mul,Matrix.mul_assoc U]
  linarith only [add_bound (U*(P*T)) (P*U*T),left_bound su.squared (P*T),
    swap_cost T hu su sp]

theorem bracket_cost (T : Mat B) (hu : U.IsHermitian)
    (su : Size U a) (sp : Size P b) :
    hs ((P*U-U*P)*T) ≤ 6*a^2*hs (P*T) + 4*b^2*hs (U*T-T*U) := by
  rw [Matrix.sub_mul, Matrix.mul_assoc U]
  linarith only [sub_bound (P*U*T) (U*(P*T)),left_bound su.squared (P*T),
    swap_cost T hu su sp]

theorem sandwich_cost (T : Mat B) (ht : T.IsHermitian) (hu : U.IsHermitian)
    (hp : P.IsHermitian) (su : Size U a) (sp : Size P b) :
    hs ((P*U-U*P)*T+T*(P*U-U*P)) ≤
      24*a^2*hs (P*T) + 16*b^2*hs (U*T-T*U) := by
  have h : hs (T*(P*U-U*P)) = hs ((P*U-U*P)*T) := by
    rw [← hs_star,conjTranspose_mul,conjTranspose_sub,conjTranspose_mul,
      conjTranspose_mul,hu.eq,hp.eq,ht.eq,← neg_sub,Matrix.neg_mul]
    simp only [hs,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  linarith only [h,add_bound ((P*U-U*P)*T) (T*(P*U-U*P)),bracket_cost T hu su sp]

end CQC.Cover.Physical.Bloch.Near
#print axioms CQC.Cover.Physical.Bloch.Near.parallelogram
#print axioms CQC.Cover.Physical.Bloch.Near.add_bound
#print axioms CQC.Cover.Physical.Bloch.Near.sub_bound
#print axioms CQC.Cover.Physical.Bloch.Near.reflect
#print axioms CQC.Cover.Physical.Bloch.Near.young
#print axioms CQC.Cover.Physical.Bloch.Near.swap_cost
#print axioms CQC.Cover.Physical.Bloch.Near.symmetric_cost
#print axioms CQC.Cover.Physical.Bloch.Near.bracket_cost
#print axioms CQC.Cover.Physical.Bloch.Near.sandwich_cost
