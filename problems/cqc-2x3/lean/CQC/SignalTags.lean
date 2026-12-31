import CQC.SignalSpin
import CQC.SignalMix

/-! Two pure preparation signals on Alice's side and two fixed,
nonorthogonal qutrit labels on Bob's side. No phase convention for
a qubit eigenvector is needed. -/
noncomputable section
namespace CQC.TwoSignals
open Matrix Finset CQC.Cover.Physical CQC.Signals
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 8000000

noncomputable def basisLabel : Mat B := selector 0
def flatLabel : Mat B := fun _ _ => (1/3:ℂ)

theorem labels : Rays basisLabel flatLabel (1/3) := by
  have hl : basisLabel.IsHermitian := by
    ext i j : 1
    by_cases e : i = j
    · subst j
      by_cases hi : i = 0 <;> simp [basisLabel,selector,hi]
    simp [conjTranspose_apply,basisLabel,selector,diagonal_apply,e,Ne.symm e]
  have hr : flatLabel.IsHermitian := by
    ext i j : 1
    simp [flatLabel]
  have pair (i j : B) : (basisLabel*flatLabel) i j = if i = 0 then 1/3 else 0 := by
    simp [basisLabel,selector,Matrix.diagonal_mul,flatLabel,ite_mul]
  have pair' (i j : B) : (flatLabel*basisLabel) i j = if j = 0 then 1/3 else 0 := by
    simp [basisLabel,selector,Matrix.mul_diagonal,flatLabel,mul_ite]
  refine ⟨hl,hr,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [basisLabel,selector,trace_diagonal]
  · norm_num [trace,flatLabel,B,Fin.sum_univ_three]
  · ext i j : 1
    simp only [basisLabel,selector,Matrix.diagonal_mul,diagonal_apply]
    by_cases hi : i = 0 <;> simp [hi]
  · ext i j : 1
    norm_num [Matrix.mul_apply,flatLabel,B,Fin.sum_univ_three]
  · simp [trace,diag_apply,pair]
  · ext i j : 1
    have t : (basisLabel*flatLabel*basisLabel) i j =
        (if i = 0 then (1/3:ℂ) else 0)*(if j = 0 then 1 else 0) := by
      rw [show basisLabel*flatLabel*basisLabel =
        basisLabel*flatLabel*diagonal (fun j => if j = 0 then 1 else 0) from rfl,
        Matrix.mul_diagonal,pair]
    rw [t]
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [basisLabel,selector,Complex.real_smul]
      simp [basisLabel,selector,diagonal_apply,hj,Ne.symm hj]
    simp [basisLabel,selector,diagonal_apply,hi]
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.smul_apply]
  norm_num [pair',flatLabel,ite_mul,Complex.real_smul]

theorem spin_rays {a b c d y z : ℝ}
    (hx : a^2+b^2+y^2 = 1) (hz : c^2+d^2+z^2 = 1) :
    Rays (spin a b y) (spin c d z) (overlap a b c d y z) := by
  refine ⟨spin_hermitian _ _ _,spin_hermitian _ _ _,
    spin_trace _ _ _,spin_trace _ _ _,spin_square hx,spin_square hz,
    spin_pair _ _ _ _ _ _,?_,?_⟩
  · rw [sandwiched _ _ (spin_det hx),spin_pair]
    ext i j : 1
    simp [Complex.real_smul]
  rw [sandwiched _ _ (spin_det hz),Matrix.trace_mul_comm,spin_pair]
  ext i j : 1
  simp [Complex.real_smul]

def prepare (a b c d p : ℝ) (w : ℝ × ℝ) : Mat AB :=
  mixture p (spin a b w.1 ⊗ₖ basisLabel) (spin c d w.2 ⊗ₖ flatLabel)

theorem tensor_right_reduction (M : Mat (Fin 2)) (N : Mat B) :
    redB (M ⊗ₖ N) = trace M • N := by
  ext i j : 1
  simp only [redB,Matrix.sum_apply,submatrix_apply,kronecker_apply,smul_apply,
    trace,diag_apply,smul_eq_mul,Finset.sum_mul]

theorem marginals (a b c d p : ℝ) (w : ℝ × ℝ) :
    redA (prepare a b c d p w) = mixture p (spin a b w.1) (spin c d w.2) ∧
    redB (prepare a b c d p w) = mixture p basisLabel flatLabel := by
  unfold prepare mixture
  rw [reduce_left,reduce_right,redA_tensor,redA_tensor,tensor_right_reduction,
    tensor_right_reduction,labels.trace_left,labels.trace_right,spin_trace,spin_trace]
  simp

theorem corner_info {a b c d p y z : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : a^2+b^2+y^2 = 1) (hz : c^2+d^2+z^2 = 1) :
    quantum (prepare a b c d p (y,z)) = information p (overlap a b c d y z) := by
  have pair := spin_rays hx hz
  have hq := (bounds hx hz).1
  have joint := mixed_entropy (product_rays pair labels) hp hp'
    (mul_nonneg hq (by norm_num))
  rw [show overlap a b c d y z * (1/3) = overlap a b c d y z / 3 by ring] at joint
  rw [quantum,(marginals _ _ _ _ _ _).1,(marginals _ _ _ _ _ _).2]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (mixed_entropy pair hp hp' hq)
      (mixed_entropy labels hp hp' (by norm_num))) joint

end CQC.TwoSignals
#print axioms CQC.TwoSignals.labels
#print axioms CQC.TwoSignals.spin_rays
#print axioms CQC.TwoSignals.marginals
#print axioms CQC.TwoSignals.corner_info
