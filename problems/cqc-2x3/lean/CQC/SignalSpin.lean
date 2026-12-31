import CQC.SignalRange
import CQC.SignalDiscard

/-! Explicit qubit preparations with two observed Pauli components.
The hidden coordinate is varied on its full closed interval. The
radius condition needs no division, even at a collapsed interval. -/
noncomputable section
namespace CQC.TwoSignals
open Matrix CQC.Signals CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
set_option maxHeartbeats 6000000

def spin (a b y : ℝ) : Mat (Fin 2) :=
  !![Complex.mk ((1+b)/2) 0, Complex.mk (a/2) (-y/2);
     Complex.mk (a/2) (y/2), Complex.mk ((1-b)/2) 0]

theorem spin_hermitian (a b y : ℝ) : (spin a b y).IsHermitian := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [spin,conjTranspose_apply,Complex.star_def,Complex.ext_iff,neg_div]

theorem spin_trace (a b y : ℝ) : trace (spin a b y) = 1 := by
  apply Complex.ext
  · simp [trace,Fin.sum_univ_two,spin]
    ring
  · simp [trace,Fin.sum_univ_two,spin]

theorem spin_transpose (a b y : ℝ) : (spin a b y)ᵀ = spin a b (-y) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [spin]

theorem spin_square {a b y : ℝ} (h : a^2+b^2+y^2 = 1) :
    spin a b y * spin a b y = spin a b y := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [spin,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;>
    nlinarith only [h]

theorem spin_det {a b y : ℝ} (h : a^2+b^2+y^2 = 1) :
    (spin a b y).det = 0 := by
  apply Complex.ext <;>
    norm_num [Matrix.det_fin_two, spin, Complex.mul_re, Complex.mul_im] <;>
    nlinarith only [h]

theorem spin_pair (a b c d y z : ℝ) :
    trace (spin a b y * spin c d z) = (overlap a b c d y z : ℂ) := by
  apply Complex.ext <;>
    simp [trace,Matrix.mul_apply,Fin.sum_univ_two,spin,overlap,Complex.mul_re,Complex.mul_im] <;>
    ring

theorem sandwiched (P Q : Mat (Fin 2)) (h : P.det = 0) :
    P*Q*P = trace (P*Q) • P := by
  rw [Matrix.det_fin_two] at h
  ext i j : 1
  have two (t : Fin 2) : t = 0 ∨ t = 1 := by fin_cases t <;> decide
  rcases two i with rfl|rfl <;> rcases two j with rfl|rfl <;>
    simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two,smul_apply,smul_eq_mul]
  · linear_combination -Q 1 1 * h
  · linear_combination Q 0 1 * h
  · linear_combination Q 1 0 * h
  · linear_combination -Q 0 0 * h

theorem spin_affine (a b y z t s : ℝ) (h : t+s = 1) :
    spin a b (t*y+s*z) = t • spin a b y + s • spin a b z := by
  rw [show s = 1-t by linarith only [h]]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spin,Complex.smul_re,Complex.smul_im] <;> ring

theorem spin_positive {a b y u : ℝ} (h : a^2+b^2+u^2 = 1) (hy : |y| ≤ u) :
    (spin a b y).PosSemidef := by
  have pure (z : ℝ) (hz : a^2+b^2+z^2 = 1) : (spin a b z).PosSemidef := by
    have v := posSemidef_conjTranspose_mul_self (spin a b z)
    rwa [(spin_hermitian _ _ _).eq,spin_square hz] at v
  obtain ⟨t,ht,he⟩ := interpolate hy
  rw [← he,spin_affine _ _ _ _ _ _ (sub_add_cancel 1 t)]
  exact (positive_scale (pure (-u) (by rwa [neg_sq])) (sub_nonneg.mpr ht.2)).add
    (positive_scale (pure _ h) ht.1)

end CQC.TwoSignals
#print axioms CQC.TwoSignals.spin_hermitian
#print axioms CQC.TwoSignals.spin_trace
#print axioms CQC.TwoSignals.spin_transpose
#print axioms CQC.TwoSignals.spin_square
#print axioms CQC.TwoSignals.spin_det
#print axioms CQC.TwoSignals.spin_pair
#print axioms CQC.TwoSignals.sandwiched
#print axioms CQC.TwoSignals.spin_affine
#print axioms CQC.TwoSignals.spin_positive
