import CQC.OrbitRare
import CQC.OrbitBinary
import CQC.OrbitRelative

/-! Encode a classical bit in orthogonal qubit states and measure by
the two effects of OrbitBinary. Both the entropy and relative entropy
expressions are obtained from matrices by the Born rule. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 2700000

def mixedBit (p : ℝ) := diagonalQ (1-p) p
def letters : Fin 2 → Mat (Fin 2) := ![mixedBit 0,mixedBit 1]

theorem mixed_trace (p : ℝ) : trace (mixedBit p) = 1 := by
  simp [mixedBit,diagonalQ,diagR,trace_diagonal,Fin.sum_univ_two]

theorem mixed_psd {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : (mixedBit p).PosSemidef :=
  diagonal_psd (sub_nonneg.mpr hp') hp

theorem mixed_spectrum (p : ℝ) : Resolves (mixedBit p) 1 (bitsLaw p) := by
  simp [Resolves,mixedBit,bitsLaw,diagonalQ]

theorem mixed_entropy {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    vonNeumann (mixedBit p) = binaryNats p / Real.log 2 :=
  entropy_eq (mixed_psd hp hp').isHermitian (mixed_spectrum p)

theorem letters_valid (i : Fin 2) :
    (letters i).PosSemidef ∧ trace (letters i) = 1 ∧ vonNeumann (letters i) = 0 := by
  fin_cases i
  · refine ⟨mixed_psd le_rfl zero_le_one,mixed_trace 0,?_⟩
    change vonNeumann (mixedBit 0) = 0
    simp [mixed_entropy le_rfl zero_le_one,binary_eq]
  · refine ⟨mixed_psd zero_le_one le_rfl,mixed_trace 1,?_⟩
    change vonNeumann (mixedBit 1) = 0
    simp [mixed_entropy zero_le_one le_rfl,binary_eq]

theorem diagonal_filter (t p : ℝ) :
    (fun i => (trace (filterQ t i * mixedBit p)).re) = bitsLaw (t*p) := by
  funext i
  fin_cases i <;>
    simp [filterQ,mixedBit,diagonalQ,diagR,bitsLaw,Matrix.mul_diagonal,trace,Fin.sum_univ_two]
  ring

theorem letters_average (p : ℝ) : ∑ j, bitsLaw p j • letters j = mixedBit p := by
  rw [Fin.sum_univ_two]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [bitsLaw,letters,mixedBit,diagonalQ,diagR,diagonal_apply,Complex.real_smul]

theorem letters_charge {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    vonNeumann (∑ j, bitsLaw p j • letters j) - ∑ j, bitsLaw p j * vonNeumann (letters j) =
    binaryNats p / Real.log 2 := by
  simp only [letters_average,fun j => (letters_valid j).2.2,mul_zero,sum_const_zero,
    sub_zero,mixed_entropy hp hp']

theorem first_bits (p : ℝ) : ∑ j, bitsLaw p j = 1 := by
  simp [bitsLaw,Fin.sum_univ_two]

theorem valid_bits {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Fin 2) : 0 ≤ bitsLaw p i := by
  fin_cases i
  exact sub_nonneg.mpr hp'
  exact hp

theorem letters_read (t p : ℝ) :
    mutualBits (fun j i => bitsLaw p j * (trace (filterQ t i * letters j)).re) =
    (binaryNats (t*p) - p*binaryNats t) / Real.log 2 := by
  let a := fun j i => bitsLaw p j * (trace (filterQ t i * letters j)).re
  have read : (fun j i => (trace (filterQ t i * letters j)).re) = ![bitsLaw 0,bitsLaw t] := by
    funext j
    fin_cases j
    · simpa [letters] using diagonal_filter t 0
    · simpa [letters] using diagonal_filter t 1
  let f := ![bitsLaw 0,bitsLaw t]
  have eq : a = fun j i => bitsLaw p j * f j i := by
    funext j i
    exact congrArg (fun x : Fin 2 → Fin 2 → ℝ => bitsLaw p j * x j i) read
  have h : firstMarg a = bitsLaw p := by
    funext j
    rw [eq,firstMarg,← Finset.mul_sum]
    fin_cases j <;> simp [f,bitsLaw]
  have v : secondMarg a = bitsLaw (t*p) := by
    funext i
    rw [eq,secondMarg,Fin.sum_univ_two]
    fin_cases i <;> simp [bitsLaw,f] <;> ring
  have e (x : ℝ) (q : Fin 2 → ℝ) (hq : ∑ i, q i = 1) :
      entropy (fun i => x*q i) = -(x*Real.log x)+x*entropy q := by
    simp only [entropy,multiply_log x (q _),sum_add_distrib,← Finset.sum_mul,hq,
      one_mul,← Finset.mul_sum]
    ring
  have u : ∑ j, entropy (a j) = entropy (bitsLaw p) + p*binaryNats t := by
    rw [eq, Fin.sum_univ_two]
    change entropy (fun i => bitsLaw p 0 * bitsLaw 0 i) +
      entropy (fun i => bitsLaw p 1 * bitsLaw t i) = _
    rw [e _ _ (first_bits 0),e _ _ (first_bits t)]
    have z : entropy (bitsLaw 0) = 0 := by
      change binaryNats 0 = 0
      simp [binary_eq]
    rw [z,binaryNats]
    simp [entropy,bitsLaw,Fin.sum_univ_two]
    ring
  change mutualBits a = _
  rw [mutualBits,information,h,v,u]
  unfold binaryNats
  ring

end CQC.Orbit
#print axioms CQC.Orbit.mixed_trace
#print axioms CQC.Orbit.mixed_psd
#print axioms CQC.Orbit.mixed_spectrum
#print axioms CQC.Orbit.mixed_entropy
#print axioms CQC.Orbit.letters_valid
#print axioms CQC.Orbit.diagonal_filter
#print axioms CQC.Orbit.letters_average
#print axioms CQC.Orbit.letters_charge
#print axioms CQC.Orbit.first_bits
#print axioms CQC.Orbit.valid_bits
#print axioms CQC.Orbit.letters_read
