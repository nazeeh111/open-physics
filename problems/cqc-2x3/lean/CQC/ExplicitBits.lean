import CQC.CoverRelative

/-! Information in bits with sums over positive masses and eigenvalues. -/
noncomputable section
namespace CQC.Cover.Support
open CQC.Entropy CQC.Cover.Boundary CQC.Cover.Physical CQC.Cover.Relative
open Matrix Finset
open scoped Matrix ComplexOrder

def summand (p a b : ℝ) :=
  if 0 < p then p * (Real.log (p / (a*b)) / Real.log 2) else 0

def measured (p : Table) :=
  ∑ i, ∑ j, summand (p i j) (firstMarg p i) (secondMarg p j)

theorem positive_marginals {p : Table} (hp : ∀ i j, 0 ≤ p i j)
    {i : Physical.A} {j : Physical.B} (h : 0 < p i j) :
    0 < firstMarg p i ∧ 0 < secondMarg p j := by
  exact ⟨h.trans_le (single_le_sum (fun k _ => hp i k) (mem_univ j)),
         h.trans_le (single_le_sum (fun k _ => hp k j) (mem_univ i))⟩

theorem summand_eq {p : Table} (hp : ∀ i j, 0 ≤ p i j) (i : Physical.A) (j : Physical.B) :
    summand (p i j) (firstMarg p i) (secondMarg p j) =
      entry (p i j) (firstMarg p i) (secondMarg p j) / Real.log 2 := by
  rcases (hp i j).eq_or_lt with e|h
  · simp [summand,entry,← e]
  obtain ⟨a,b⟩ := positive_marginals hp h
  rw [summand,if_pos h,Real.log_div h.ne' (mul_pos a b).ne',
    Real.log_mul a.ne' b.ne',← sub_sub,entry,mul_div_assoc]

theorem measured_eq {p : Table} (hp : ∀ i j, 0 ≤ p i j) :
    measured p = mutualBits p := by
  rw [measured,mutualBits,table_identity,Finset.sum_comm]
  simp only [summand_eq hp]
  simp only [secondMarg,Fin.sum_univ_two,Finset.sum_div,add_div]

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def spectral {M : Mat ι} (h : M.PosSemidef) :=
  -(∑ i, let t := h.isHermitian.eigenvalues i
         if 0 < t then t * (Real.log t / Real.log 2) else 0)

theorem spectral_eq {M : Mat ι} (h : M.PosSemidef) :
    spectral h = vonNeumann M := by
  rw [spectral,vonNeumann,dif_pos h.isHermitian,bits,entropy,neg_div,Finset.sum_div]
  apply congrArg Neg.neg
  refine sum_congr rfl fun i _ => ?_
  rcases (h.eigenvalues_nonneg i).eq_or_lt with e|a
  · simp [← e]
  · simp only [if_pos a,mul_div_assoc]

theorem paired_frames {QA RA : Frame Physical.A} {QB RB : Frame Physical.B}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3) :
    paired ⟨QA,QB⟩ ⟨RA,RB⟩ := by
  constructor
  · change unbiased QA RA
    simpa [unbiased,Physical.A] using ha
  · change unbiased QB RB
    simpa [unbiased,Physical.B] using hb

theorem support_bound {Q R : Setting} {M : Mat AB} (h : M.PosSemidef)
    (bound : mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M) :
    measured (bornTable Q M) + measured (bornTable R M) ≤
      spectral (redA_psd h) + spectral (redB_psd h) - spectral h := by
  rw [measured_eq (born_nonnegative Q h),measured_eq (born_nonnegative R h),
    spectral_eq,spectral_eq,spectral_eq]
  exact bound

end CQC.Cover.Support
