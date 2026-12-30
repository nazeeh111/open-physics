import CQC.ChordLabel

/-! A density matrix with two labelled pure states on Alice.
We keep the third qutrit outcome, of zero probability, in the table.
No strict inequality is needed for either nonnegative weight. -/
noncomputable section
namespace CQC.Cover.Readout
open Matrix CQC.Entropy CQC.Cover.Boundary CQC.Cover.Physical
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3200000

def prepared (Q R : Setting) (x r p : ℝ) : Mat AB :=
  p • tagged Q.first R x r 0 + (1-p) • tagged Q.first R x (-r) 1

def pairWeights (p : ℝ) : Physical.B → ℝ :=
  fun j => if j = 0 then p else if j = 1 then 1-p else 0

def pairScores (r : ℝ) : Physical.B → ℝ :=
  fun j => if j = 0 then r else -r

variable {Q R : Setting} {x r p z : ℝ}

theorem prepared_state (hp : unbiased Q.first R.first) (hr : x^2+r^2=1)
    (hl : 0 ≤ p) (hu : p ≤ 1) : State (prepared Q R x r p) := by
  have a := tagged_state hp hr 0
  have b := tagged_state hp (show x^2+(-r)^2=1 by rw [neg_sq,hr]) 1
  refine ⟨(scaled_psd a.1 hl).add (scaled_psd b.1 (sub_nonneg.mpr hu)),?_⟩
  rw [prepared,trace_add,trace_smul,trace_smul,a.2,b.2,← add_smul,
    show p+(1-p)=1 by ring,one_smul]

theorem prepared_first (hp : unbiased Q.first R.first) (x r p : ℝ) :
    mean (bornTable Q (prepared Q R x r p)) = x := by
  have e : redA (prepared Q R x r p) =
      p • redA (tagged Q.first R x r 0) + (1-p) • redA (tagged Q.first R x (-r) 1) := by
    ext i j : 1
    simp only [redA,prepared,Matrix.sum_apply,submatrix_apply,Matrix.add_apply,
      smul_apply,Finset.sum_add_distrib,Finset.smul_sum]
  have a := tagged_bias hp x r 0
  have b := tagged_bias hp x (-r) 1
  rw [born_mean,e]
  simp only [bias,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul]
  unfold bias at a b
  rw [a,b]
  ring

theorem prepared_table (hp : unbiased Q.first R.first) (x r p : ℝ) :
    bornTable R (prepared Q R x r p) = Physical.recordTable (pairWeights p) (pairScores r) := by
  funext i j
  have e (M N : Mat AB) : bornTable R (p • M + (1-p) • N) i j =
      p * bornTable R M i j + (1-p) * bornTable R N i j := by
    simp only [bornTable,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,add_apply,smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul]
  rw [prepared,e,tagged_born hp,tagged_born hp]
  have h₀ : (2:Physical.B) ≠ 0 := by decide
  have h₁ : (2:Physical.B) ≠ 1 := by decide
  fin_cases j <;> simp [Physical.recordTable,pairScores,pairWeights,h₀,h₁]

theorem prepared_second (hp : unbiased Q.first R.first) (x r p : ℝ) :
    mean (bornTable R (prepared Q R x r p)) = (2*p-1)*r := by
  rw [prepared_table hp]
  norm_num [mean,Physical.recordTable,pairScores,pairWeights,Fin.sum_univ_three,law,signAt,
    show (2:Physical.B) ≠ 0 by decide,show (2:Physical.B) ≠ 1 by decide]
  ring

theorem prepared_information (hp : unbiased Q.first R.first) (hr : x^2+r^2=1)
    (hl : 0 ≤ p) (hu : p ≤ 1) (hz : (2*p-1)*r = z) :
    Support.measured (bornTable R (prepared Q R x r p)) =
      binary (z^2) - binary (1-x^2) := by
  have hs := prepared_state hp hr hl hu
  have hrow := Bloch.row_form R hs
  rw [← Bloch.mean_form R,prepared_second hp,hz] at hrow
  rw [Support.measured_eq (born_nonnegative R hs.1),mutualBits,information,hrow,
    prepared_table hp,trace_of_record,record_entropy]
  rw [show 1-x^2=r^2 by linarith only [hr],binary_eq,binary_eq]
  have h : entropy (law (-r)) = entropy (law r) := by
    rw [Bloch.law_entropy,Bloch.law_entropy,neg_sq]
  norm_num [pairWeights,pairScores,Fin.sum_univ_three,h,bits,
    show (2:Physical.B) ≠ 0 by decide,show (2:Physical.B) ≠ 1 by decide]
  ring

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.prepared_state
#print axioms CQC.Cover.Readout.prepared_first
#print axioms CQC.Cover.Readout.prepared_table
#print axioms CQC.Cover.Readout.prepared_second
#print axioms CQC.Cover.Readout.prepared_information
