import CQC.SignalTags
import CQC.TiltedBases

/-! The standard bases on both sides and the Hadamard and Fourier frames.
The formulas recover both measured distributions before using
positivity or any entropy inequality. -/
noncomputable section
namespace CQC.TwoSignals
open Matrix Finset CQC.Cover CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 7500000

noncomputable def first : Setting := ⟨1,1⟩
def second : Setting := ⟨Support.Tilt.H,Support.Tilt.W⟩

theorem unbiased_pair : paired first second := by
  constructor
  · intro i j
    simpa [first,second,Physical.A] using Support.Tilt.flat_two i j
  · intro i j
    simpa [first,second,Physical.B] using Support.Tilt.flat_three i j

noncomputable def flag (i : B) : ℝ := if i = 0 then 1 else 0

theorem first_label (j : B) :
    coordinates first.second basisLabel j j = (flag j : ℂ) ∧
    coordinates first.second flatLabel j j = ((1/3:ℝ):ℂ) := by
  have e (M : Mat B) : coordinates first.second M = M := by
    change star (1:Mat B) * M * 1 = _
    simp
  rw [e,e]
  simp [flag,basisLabel,selector,flatLabel,apply_ite Complex.ofReal]

theorem flat_column : inFrame second.second (selector 0) = flatLabel := by
  have h (i : B) : (second.second : Mat B) i 0 = (Real.sqrt (1/3):ℂ) := by
    fin_cases i <;> rfl
  ext i j : 1
  rw [inFrame,Matrix.mul_apply]
  simp only [selector,Matrix.mul_diagonal,star_eq_conjTranspose,
    conjTranspose_apply,Complex.star_def,mul_ite,ite_mul,zero_mul,mul_zero,mul_one,
    sum_ite_eq',mem_univ,if_true,h,Complex.conj_ofReal,flatLabel]
  rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
  norm_num

theorem second_label (j : B) :
    coordinates second.second basisLabel j j = ((1/3:ℝ):ℂ) ∧
    coordinates second.second flatLabel j j = (flag j : ℂ) := by
  constructor
  · change (star (Support.Tilt.W : Mat B) * selector (0:B) * (Support.Tilt.W : Mat B)) j j = _
    rw [Matrix.mul_apply]
    simp only [selector,Matrix.mul_diagonal,star_eq_conjTranspose,
      conjTranspose_apply,Complex.star_def,mul_ite,ite_mul,zero_mul,mul_zero,mul_one,
      sum_ite_eq',mem_univ,if_true]
    rw [mul_comm,Complex.mul_conj,Support.Tilt.flat_three]
  rw [← flat_column,coordinates_inFrame]
  simp [selector,flag,apply_ite Complex.ofReal]

theorem read_z (a b y : ℝ) (i : Physical.A) :
    observed first.first (spin a b y) i = law b i := by
  have e (M : Mat Physical.A) : coordinates first.first M = M := by
    change star (1:Mat Physical.A) * M * 1 = _
    simp
  rw [observed,e]
  fin_cases i <;> simp [spin,law,signAt,sub_eq_add_neg]

theorem read_x (a b y : ℝ) (i : Physical.A) :
    observed second.first (spin a b y) i = law a i := by
  have h (z : ℝ) (hz : z^2 = 1/2) :
      ((star (Support.Tilt.had z) * spin a b y * Support.Tilt.had z) i i).re = law a i := by
    fin_cases i <;>
      norm_num [Support.Tilt.had,Matrix.mul_apply,spin,law,signAt,Fin.sum_univ_two,
        star_eq_conjTranspose,conjTranspose_apply,Complex.star_def,Complex.mul_re,Complex.mul_im] <;>
      linarith only [hz,congrArg (fun r : ℝ => r*a) hz,congrArg (fun r : ℝ => r*b) hz]
  exact h _ (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2))

theorem component (S : Setting) (M : Mat Physical.A) (L : Mat B)
    (i : Physical.A) (j : B) {r : ℝ} (h : coordinates S.second L j j = (r:ℂ)) :
    bornTable S (M ⊗ₖ L) i j = observed S.first M i * r := by
  rw [bornTable,tensor_star,tensor,← mul_kronecker_mul,← mul_kronecker_mul,kronecker_apply]
  change (coordinates S.first M i i * coordinates S.second L j j).re = _
  rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rfl

theorem observed_sum_pair (S : Setting) (p : ℝ) (M N : Mat AB) (i : Physical.A) (j : B) :
    bornTable S (mixture p M N) i j = p * bornTable S M i j + (1-p) * bornTable S N i j := by
  simp [bornTable,mixture,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

def qTable (b d p : ℝ) (i : Physical.A) (j : B) : ℝ :=
  p*(law b i * flag j) + (1-p)*(law d i * (1/3))
def rTable (a c p : ℝ) (i : Physical.A) (j : B) : ℝ :=
  p*(law a i * (1/3)) + (1-p)*(law c i * flag j)

theorem tables (a b c d p : ℝ) (w : ℝ × ℝ) :
    bornTable first (prepare a b c d p w) = qTable b d p ∧
    bornTable second (prepare a b c d p w) = rTable a c p := by
  constructor
  · funext i j
    rw [prepare,observed_sum_pair,component _ _ _ _ _ (first_label j).1,
      component _ _ _ _ _ (first_label j).2,read_z,read_z]
    rfl
  funext i j
  rw [prepare,observed_sum_pair,component _ _ _ _ _ (second_label j).1,
    component _ _ _ _ _ (second_label j).2,read_x,read_x]
  rfl

end CQC.TwoSignals
#print axioms CQC.TwoSignals.unbiased_pair
#print axioms CQC.TwoSignals.first_label
#print axioms CQC.TwoSignals.flat_column
#print axioms CQC.TwoSignals.second_label
#print axioms CQC.TwoSignals.read_z
#print axioms CQC.TwoSignals.read_x
#print axioms CQC.TwoSignals.tables
