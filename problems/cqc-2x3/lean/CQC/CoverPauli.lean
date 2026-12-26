import CQC.CoverFairPhysical

/-! Real Pauli components for two arbitrary complex unbiased frames.
The trace-square identity is homogeneous and applies to every conditional block. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

def component (S X : Mat A) := (trace (S*X)).re

def normalAxis (U V : Frame A) : Mat A := Complex.I • (axis U * axis V)

theorem real_trace_pair {S X : Mat A} (hs : S.IsHermitian) (hx : X.IsHermitian) :
    (component S X : ℂ) = trace (S * X) := by
  apply Complex.conj_eq_iff_re.mp
  change star (trace (S * X)) = _
  rw [← trace_conjTranspose,conjTranspose_mul,hs.eq,hx.eq,trace_mul_comm]

theorem real_trace_scalar {S : Mat A} (hs : S.IsHermitian) : ((trace S).re : ℂ) = trace S := by
  apply Complex.conj_eq_iff_re.mp
  change star (trace S) = _
  rw [← trace_conjTranspose,hs.eq]

theorem normal_hermitian {U V : Frame A} (hp : unbiased U V) :
    (normalAxis U V).IsHermitian := by
  change star (normalAxis U V) = _
  have h : star (axis U) = axis U := axis_hermitian _
  have k : star (axis V) = axis V := axis_hermitian _
  rw [normalAxis,star_smul,Matrix.star_mul,h,k,Complex.star_def,
    Complex.conj_I,axes_anti (unbiased_reverse hp),neg_smul,smul_neg,neg_neg]

theorem normal_trace {U V : Frame A} (hp : unbiased U V) :
    trace (normalAxis U V) = 0 := by rw [normalAxis,trace_smul,axis_cross hp,smul_zero]

theorem normal_sandwich {U V : Frame A} (hp : unbiased U V) (S : Mat A) :
    normalAxis U V * S * normalAxis U V =
      axis U * (axis V * S * axis V) * axis U := by
  unfold normalAxis
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
    neg_one_smul]
  conv_lhs => rhs; rhs; rw [axes_anti hp]
  simp only [Matrix.mul_neg,neg_neg,Matrix.mul_assoc]

theorem normal_square {U V : Frame A} (hp : unbiased U V) :
    normalAxis U V * normalAxis U V = 1 := by
  simpa only [Matrix.mul_one,axis_square] using normal_sandwich hp 1

theorem traceless_pair (S X : Mat A) (ht : trace X = 0) :
    S*X + X*S = trace S • X + trace (S*X) • (1 : Mat A) := by
  have h : X 1 1 = - X 0 0 := by
    simp only [trace,diag_apply,Fin.sum_univ_two] at ht
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ht)
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [trace,Matrix.mul_apply,Fin.sum_univ_two,h,one_apply] <;> ring

theorem pauli_sandwich (S X : Mat A) (ht : trace X = 0) (hq : X * X = 1) :
    S + X*S*X = trace S • (1 : Mat A) + trace (S*X) • X := by
  have h := congrArg (fun T => T*X) (traceless_pair S X ht)
  dsimp only at h
  rw [Matrix.add_mul,Matrix.mul_assoc S X X,hq,Matrix.mul_one,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul,hq,one_mul] at h
  exact h

theorem pauli_expansion {U V : Frame A} (hp : unbiased U V) (S : Mat A) :
    S + S = trace S • (1 : Mat A) + trace (S*axis U) • axis U +
      trace (S*axis V) • axis V + trace (S*normalAxis U V) • normalAxis U V := by
  have hu := pauli_sandwich S (axis U) (axis_trace U) (axis_square U)
  have hv := pauli_sandwich S (axis V) (axis_trace V) (axis_square V)
  have hw := pauli_sandwich S (normalAxis U V) (normal_trace hp) (normal_square hp)
  have hr : axis U * axis V * axis U = - axis V := by
    rw [axes_anti hp,Matrix.neg_mul,Matrix.mul_assoc,axis_square,Matrix.mul_one]
  rw [normal_sandwich hp,show axis V * S * axis V = _ from eq_sub_of_add_eq' hv,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,axis_square,
    hr,smul_neg, show axis U * S * axis U = _ from eq_sub_of_add_eq' hu] at hw
  rw [show trace (S * normalAxis U V) • normalAxis U V = _ from
    eq_sub_of_add_eq' hw.symm]
  abel

theorem pauli_square {U V : Frame A} (hp : unbiased U V) {S : Mat A}
    (hs : S.IsHermitian) :
    2*(trace (S*S)).re = (trace S).re^2 + component S (axis U)^2 +
      component S (axis V)^2 + component S (normalAxis U V)^2 := by
  have he := congrArg (fun T => trace (S * T)) (pauli_expansion hp S)
  dsimp only at he
  simp only [Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_one,trace_smul,
    smul_eq_mul, ← real_trace_pair hs (axis_hermitian U),
    ← real_trace_pair hs (axis_hermitian V), ← real_trace_pair hs (normal_hermitian hp)] at he
  rw [← real_trace_scalar hs] at he
  have h := congrArg Complex.re he
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] at h
  linarith only [h]

end CQC.Cover.Physical
