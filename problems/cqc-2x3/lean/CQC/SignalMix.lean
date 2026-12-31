import CQC.SignalSpectrum

/-! Entropy of a mixture of two pure states with known squared
overlap q. We use only the projector identities, so the formula
also evaluates a mixture of product rays without choosing phases. -/
noncomputable section
namespace CQC.TwoSignals
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 5500000

variable {ι : Type*} [Fintype ι] {P Q : Mat ι} {p q : ℝ}

structure Rays (P Q : Mat ι) (q : ℝ) : Prop where
  herm_left : P.IsHermitian
  herm_right : Q.IsHermitian
  trace_left : trace P = 1
  trace_right : trace Q = 1
  project_left : P*P = P
  project_right : Q*Q = Q
  joint : trace (P*Q) = (q:ℂ)
  left : P*Q*P = q • P
  right : Q*P*Q = q • Q

def mixture (p : ℝ) (P Q : Mat ι) := p • P + (1-p) • Q

theorem mixed_trace (h : Rays P Q q) (p : ℝ) : trace (mixture p P Q) = 1 := by
  rw [mixture,trace_add,trace_smul,trace_smul,h.trace_left,h.trace_right,
    Complex.real_smul,Complex.real_smul]
  push_cast
  ring

theorem square_difference (h : Rays P Q q) (p : ℝ) :
    mixture p P Q * mixture p P Q - mixture p P Q =
      (p*(1-p)) • (P*Q+Q*P-P-Q) := by
  have m (X : Mat ι) : (1-p) • X = X - p • X := by rw [sub_smul,one_smul]
  simp only [mixture,m,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,h.project_left,h.project_right,
    MulAction.mul_smul,smul_add,smul_sub]
  abel

theorem square_trace (h : Rays P Q q) (p : ℝ) :
    trace (mixture p P Q * mixture p P Q) =
      (((1+((2*p-1)^2+4*p*(1-p)*q))/2 : ℝ):ℂ) := by
  have e := congrArg Matrix.trace (square_difference h p)
  rw [trace_sub,mixed_trace h,trace_smul,trace_sub,trace_sub,trace_add,
    Matrix.trace_mul_comm Q P,h.joint,h.trace_left,h.trace_right,Complex.real_smul] at e
  rw [sub_eq_iff_eq_add.mp e]
  push_cast
  ring

theorem cubic (h : Rays P Q q) (p : ℝ) :
    mixture p P Q * mixture p P Q * mixture p P Q - mixture p P Q * mixture p P Q +
      ((1-((2*p-1)^2+4*p*(1-p)*q))/4 : ℝ) • mixture p P Q = 0 := by
  let E := P*Q+Q*P-P-Q
  have l : E*P = (q-1) • P := by
    unfold E
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.add_mul,h.left,Matrix.mul_assoc Q P P,
      h.project_left,sub_smul,one_smul]
    abel
  have r : E*Q = (q-1) • Q := by
    unfold E
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.add_mul,h.right,Matrix.mul_assoc P Q Q,
      h.project_right,sub_smul,one_smul]
    abel
  have t : E * mixture p P Q = (q-1) • mixture p P Q := by
    rw [mixture,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,l,r,
      smul_add,smul_comm p,smul_comm (1-p)]
  rw [← Matrix.sub_mul,square_difference h,Matrix.smul_mul]
  change (p*(1-p)) • (E * mixture p P Q) + _ = _
  rw [t,smul_smul,← add_smul,show p*(1-p)*(q-1) +
    (1-((2*p-1)^2+4*p*(1-p)*q))/4 = 0 by ring,zero_smul]

theorem mixed_entropy [DecidableEq ι] (h : Rays P Q q) (hp : 0 ≤ p) (hr : p ≤ 1) (hq : 0 ≤ q) :
    vonNeumann (mixture p P Q) = entropy p q := by
  have hm : (mixture p P Q).IsHermitian := by
    unfold IsHermitian mixture
    rw [conjTranspose_add,conjTranspose_smul,conjTranspose_smul,h.herm_left.eq,h.herm_right.eq]
    simp
  have ht : 0 ≤ (2*p-1)^2 + 4*p*(1-p)*q := by
    have k := sub_nonneg.mpr hr
    positivity
  exact evaluated ht hm (mixed_trace h p) (square_trace h p) (cubic h p)

variable {κ : Type*} [Fintype κ] {U V : Mat κ} {t : ℝ}

theorem product_rays (a : Rays P Q q) (b : Rays U V t) :
    Rays (P ⊗ₖ U) (Q ⊗ₖ V) (q*t) := by
  have herm (X : Mat ι) (Y : Mat κ) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
      (X ⊗ₖ Y).IsHermitian := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [conjTranspose_apply,kronecker_apply,StarMul.star_mul,
      hx.apply,hy.apply,mul_comm]
  have scalar (X : Mat ι) (Y : Mat κ) :
      (q • X) ⊗ₖ (t • Y) = (q*t) • (X ⊗ₖ Y) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [kronecker_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul]
    ring
  refine ⟨herm _ _ a.herm_left b.herm_left, herm _ _ a.herm_right b.herm_right,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [trace_kronecker,a.trace_left,b.trace_left,mul_one]
  · rw [trace_kronecker,a.trace_right,b.trace_right,mul_one]
  · rw [← mul_kronecker_mul,a.project_left,b.project_left]
  · rw [← mul_kronecker_mul,a.project_right,b.project_right]
  · rw [← mul_kronecker_mul,trace_kronecker,a.joint,b.joint,Complex.ofReal_mul]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,a.left,b.left,scalar]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,a.right,b.right,scalar]

end CQC.TwoSignals
#print axioms CQC.TwoSignals.mixed_trace
#print axioms CQC.TwoSignals.square_difference
#print axioms CQC.TwoSignals.square_trace
#print axioms CQC.TwoSignals.cubic
#print axioms CQC.TwoSignals.mixed_entropy
#print axioms CQC.TwoSignals.product_rays
