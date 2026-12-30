import CQC.ChordPoint

/-! Label a pure qubit by a qutrit basis vector. Every weight
may be zero. Positivity is checked before the two terms are added. -/
noncomputable section
namespace CQC.Cover.Readout
open Matrix CQC.Entropy CQC.Cover.Physical
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 3200000

def label (Y : Frame Physical.B) (j : Physical.B) : Mat Physical.B := inFrame Y (selector j)

theorem label_trace (Y : Frame Physical.B) (j : Physical.B) : trace (label Y j) = 1 := by
  rw [label,inFrame,trace_mul_cycle,isometry,one_mul,selector,trace_diagonal]
  simp

theorem label_star (Y : Frame Physical.B) (j : Physical.B) : star (label Y j) = label Y j := by
  have e : star (selector j) = selector j := by
    ext a b : 1
    by_cases h : a = b
    · subst b
      by_cases hj : a = j <;> simp [selector,star_eq_conjTranspose,hj]
    simp [selector,star_eq_conjTranspose,diagonal_apply,h,Ne.symm h]
  rw [label,inFrame,Matrix.star_mul,Matrix.star_mul,star_star,e,Matrix.mul_assoc]

theorem label_square (Y : Frame Physical.B) (j : Physical.B) : label Y j * label Y j = label Y j := by
  apply coordinates_injective Y
  rw [coordinates_mul,label,coordinates_inFrame]
  ext a b : 1
  simp only [selector,Matrix.diagonal_mul,diagonal_apply]
  split_ifs <;> simp_all

def tagged (X : Frame Physical.A) (R : Setting) (x r : ℝ) (j : Physical.B) : Mat AB :=
  point X R.first x r ⊗ₖ label R.second j

variable {X : Frame Physical.A} {R : Setting} {x r p : ℝ}

theorem tagged_state (hp : unbiased X R.first) (hr : x^2+r^2=1) (j : Physical.B) :
    State (tagged X R x r j) := by
  have h : star (tagged X R x r j) =
      star (point X R.first x r) ⊗ₖ star (label R.second j) := by
    ext ⟨a,b⟩ ⟨c,d⟩ : 1
    simp only [tagged,star_eq_conjTranspose,conjTranspose_apply,kronecker_apply,
      StarMul.star_mul]
    exact mul_comm _ _
  constructor
  · have g := posSemidef_conjTranspose_mul_self (tagged X R x r j)
    rw [← star_eq_conjTranspose,h,point_star,label_star,tagged,← mul_kronecker_mul,
      point_square hp hr,label_square] at g
    exact g
  rw [tagged,trace_kronecker,point_trace,label_trace,one_mul]

theorem scaled_psd {M : Mat AB} (hm : M.PosSemidef) (h : 0 ≤ p) :
    (p • M).PosSemidef := by
  refine ⟨?_,fun v => ?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_smul,star_trivial,hm.1.eq]
  rw [smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
  have a : 0 ≤ (p:ℂ) := by
    simp only [Complex.le_def,Complex.zero_re,Complex.zero_im,Complex.ofReal_re,
      Complex.ofReal_im,and_true]
    exact h
  exact mul_nonneg a (hm.2 v)

theorem tagged_born (hp : unbiased X R.first) (x r : ℝ) (j : Physical.B) (i : Physical.A) (k : Physical.B) :
    bornTable R (tagged X R x r j) i k = if k = j then law r i else 0 := by
  rw [bornTable,tagged,tensor_star,tensor,← mul_kronecker_mul,← mul_kronecker_mul,
    kronecker_apply]
  change ((coordinates R.first (point X R.first x r) i i) *
    (coordinates R.second (inFrame R.second (selector j)) k k)).re = _
  rw [coordinates_inFrame,selector,diagonal_apply_eq]
  split
  · rw [mul_one]
    exact point_second hp x r i
  rw [mul_zero,Complex.zero_re]

theorem tagged_bias (hp : unbiased X R.first) (x r : ℝ) (j : Physical.B) :
    bias (redA (tagged X R x r j)) X = x := by
  rw [tagged,redA_tensor,label_trace,one_smul,point_first hp]

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.label_trace
#print axioms CQC.Cover.Readout.label_star
#print axioms CQC.Cover.Readout.label_square
#print axioms CQC.Cover.Readout.tagged_state
#print axioms CQC.Cover.Readout.scaled_psd
#print axioms CQC.Cover.Readout.tagged_born
#print axioms CQC.Cover.Readout.tagged_bias
