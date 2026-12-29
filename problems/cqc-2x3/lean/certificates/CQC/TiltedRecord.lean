import CQC.ExplicitBits
import CQC.CoverGibbs

/-! An exact rank-two check at every qutrit basis unbiased to the label.
We use the two signal states as the qubit coordinate basis. The tilt then
appears in the first measurement. All four zero eigenvalues are retained.
-/
noncomputable section
namespace CQC.Cover.Support.Tilt
open CQC.Entropy CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 4000000

def weights (v : AB) : ℝ :=
  if v = (0,0) then 2/3 else if v = (1,1) then 1/3 else 0

def state : Mat AB := diagR weights

private theorem third_ne_first : (2 : Fin 3) ≠ 0 := by decide
private theorem third_ne_second : (2 : Fin 3) ≠ 1 := by decide
attribute [local simp] third_ne_first third_ne_second

theorem normalized : State state := by
  constructor
  · apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    apply Complex.le_def.mpr
    exact ⟨by change 0 ≤ weights i; unfold weights; split_ifs <;> norm_num, rfl⟩
  · rw [state,diagR,trace_diagonal]
    norm_num [AB,Physical.A,Physical.B,weights,Fintype.sum_prod_type,
      Fin.sum_univ_two,Fin.sum_univ_three]

theorem support (v : AB) : weights v ≠ 0 ↔ v = (0,0) ∨ v = (1,1) := by
  unfold weights
  split_ifs <;> simp_all

def table (i : Physical.A) (j : Physical.B) : ℝ :=
  if i = 0 then (if j = 0 then 800/1203 else if j = 1 then 1/1203 else 0)
  else (if j = 0 then 2/1203 else if j = 1 then 400/1203 else 0)

theorem quantum_value : quantum state = bits (secondMarg table) := by
  have hr : Resolves state 1 weights := by simp [Resolves,state]
  let a : Physical.A → ℝ := fun i => if i = 0 then 2/3 else 1/3
  have ha : Resolves (redA state) 1 a := by
    simp [Resolves]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [state,redA,Fin.sum_univ_three,diagR,diagonal_apply,weights,a] <;> decide
  have hb : Resolves (redB state) 1 (secondMarg table) := by
    simp [Resolves]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [state,redB,Fin.sum_univ_two,diagR,diagonal_apply,weights,secondMarg,table] <;> decide
  rw [quantum,entropy_eq (redA_psd normalized.1).isHermitian ha,
    entropy_eq (redB_psd normalized.1).isHermitian hb,entropy_eq normalized.1.isHermitian hr]
  have e : bits weights = bits a := by
    norm_num [bits,entropy,weights,a,AB,Physical.A,Physical.B,Fintype.sum_prod_type,
      Fin.sum_univ_two,Fin.sum_univ_three]
  rw [e]
  ring

theorem observed (S : Setting) (i : Physical.A) (j : Physical.B) :
    bornTable S state i j =
      (2/3) * (Complex.normSq ((S.first : Mat Physical.A) 0 i) *
        Complex.normSq ((S.second : Mat Physical.B) 0 j)) +
      (1/3) * (Complex.normSq ((S.first : Mat Physical.A) 1 i) *
        Complex.normSq ((S.second : Mat Physical.B) 1 j)) := by
  have term (z : ℂ) (p : ℝ) :
      (star z * (p : ℂ) * z).re = p * Complex.normSq z := by
    rw [mul_comm (star z), mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [bornTable,Matrix.mul_apply,Complex.re_sum]
  simp only [state,diagR,Matrix.mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,term]
  norm_num [AB,Physical.A,Physical.B,Fintype.sum_prod_type,Fin.sum_univ_two,
    Fin.sum_univ_three,weights,tensor,kronecker_apply,Complex.normSq_mul]

def tilt (U : Frame Physical.A) : Prop :=
  ∀ i j, Complex.normSq ((U : Mat Physical.A) i j) =
    if i = j then 400/401 else 1/401

theorem readout {U : Frame Physical.A} (hu : tilt U) :
    bornTable ⟨U,1⟩ state = table := by
  funext i j
  rw [observed]
  unfold tilt at hu
  fin_cases i <;> fin_cases j <;>
    norm_num [table,hu,Matrix.one_apply]

theorem erased {R : Setting} (h : unbiased 1 R.second) :
    mutualBits (bornTable R state) = 0 := by
  have hw (k j : Physical.B) :
      Complex.normSq ((R.second : Mat Physical.B) k j) = 1/3 := by
    simpa [Physical.B] using h k j
  have tot : ∑ i, ∑ j, bornTable R state i j = 1 := by
    rw [born_total, normalized.2, Complex.one_re]
  have he (i : Physical.A) (j : Physical.B) :
      bornTable R state i j = firstMarg (bornTable R state) i / 3 := by
    simp only [firstMarg,Fin.sum_univ_three,observed,hw]
    ring
  have htot : ∑ i, firstMarg (bornTable R state) i = 1 := tot
  have hb (j : Physical.B) : secondMarg (bornTable R state) j = 1/3 := by
    rw [secondMarg]
    calc
      _ = ∑ i, firstMarg (bornTable R state) i / 3 := sum_congr rfl fun i _ => he i j
      _ = _ := by rw [← sum_div,htot]
  apply (Gibbs.independent_table (born_nonnegative R normalized.1) tot).2.mpr
  intro i j
  rw [hb,he i j]
  ring

private theorem split_loss {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -(a * Real.log a + b * Real.log b) + (a+b) * Real.log (a+b) =
      a * Real.log ((a+b)/a) + b * Real.log ((a+b)/b) := by
  rw [Real.log_div (add_pos ha hb).ne' ha.ne', Real.log_div (add_pos ha hb).ne' hb.ne']
  ring

def loss : ℝ := (800 * Real.log (801/800) + Real.log 801 +
      2 * Real.log 201 + 400 * Real.log (201/200)) / (1203 * Real.log 2)

theorem entropy_balance : bits (secondMarg table) - mutualBits table = loss := by
  have a := split_loss (by norm_num : (0:ℝ) < 800/1203) (by norm_num : (0:ℝ) < 1/1203)
  have b := split_loss (by norm_num : (0:ℝ) < 2/1203) (by norm_num : (0:ℝ) < 400/1203)
  norm_num at a b
  rw [bits,mutualBits,← sub_div,information]
  have e : ∑ i, entropy (table i) - entropy (firstMarg table) =
      (800 * Real.log (801/800) + Real.log 801 + 2 * Real.log 201 +
        400 * Real.log (201/200)) / 1203 := by
    norm_num [firstMarg,entropy,table,Physical.A,Physical.B,Fin.sum_univ_two,
      Fin.sum_univ_three]
    linarith only [a,b]
  rw [show entropy (secondMarg table) -
    (entropy (firstMarg table) + entropy (secondMarg table) - ∑ i, entropy (table i)) =
    ∑ i, entropy (table i) - entropy (firstMarg table) by ring, e, loss, div_div]

theorem strict : 23/1203 < loss := by
  have u : 9 * Real.log 2 < Real.log 801 := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2^9) (by norm_num : (2:ℝ)^9 < 801)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have v : 7 * Real.log 2 < Real.log 201 := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2^7) (by norm_num : (2:ℝ)^7 < 201)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have a := Real.log_pos (by norm_num : (1:ℝ)<801/800)
  have b := Real.log_pos (by norm_num : (1:ℝ)<201/200)
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [loss,lt_div_iff₀ (by positivity)]
  linarith only [u,v,a,b]

theorem strict_bits {U : Frame Physical.A} {R : Setting} (hu : tilt U)
    (hp : paired ⟨U,1⟩ R) :
    23/1203 < spectral (redA_psd normalized.1) + spectral (redB_psd normalized.1) -
      spectral normalized.1 - (measured (bornTable ⟨U,1⟩ state) +
        measured (bornTable R state)) := by
  rw [spectral_eq,spectral_eq,spectral_eq,measured_eq (born_nonnegative _ normalized.1),
    measured_eq (born_nonnegative _ normalized.1),readout hu,erased hp.2,add_zero]
  change 23/1203 < quantum state - mutualBits table
  rw [quantum_value,entropy_balance]
  exact strict

end CQC.Cover.Support.Tilt
#print axioms CQC.Cover.Support.Tilt.normalized
#print axioms CQC.Cover.Support.Tilt.support
#print axioms CQC.Cover.Support.Tilt.quantum_value
#print axioms CQC.Cover.Support.Tilt.observed
#print axioms CQC.Cover.Support.Tilt.readout
#print axioms CQC.Cover.Support.Tilt.erased
#print axioms CQC.Cover.Support.Tilt.entropy_balance
#print axioms CQC.Cover.Support.Tilt.strict
#print axioms CQC.Cover.Support.Tilt.strict_bits
