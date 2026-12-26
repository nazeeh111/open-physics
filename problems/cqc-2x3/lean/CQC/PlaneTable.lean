import CQC.PlaneLaw
import CQC.AxisCross
import CQC.HiddenGain

/-! The two binary readouts and the entropy of their common qubit
ensemble, expressed using the same probabilities. No positive-weight
hypothesis is imposed on the three columns of the Born table. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Entropy
open scoped Matrix ComplexOrder

def weights (Y : Frame B) (M : Mat AB) (j : B) := mass (condA Y M j)
def scores (X : Frame A) (Y : Frame B) (M : Mat AB) (j : B) := u X (condA Y M j)
def other (X Z : Frame A) (Y : Frame B) (M : Mat AB) (j : B) := w X Z (condA Y M j)

theorem weights_readout (Y : Frame B) (M : Mat AB) :
    weights Y M = observed Y (redB M) := by
  rw [← Fair.col_law ⟨1,Y⟩ M]
  funext j
  rw [weights,mass,← observed_total (1 : Frame A)]
  have e := condA_table ⟨1,Y⟩ M j
  dsimp only at e
  rw [e]
  rfl

theorem weights_sum (Y : Frame B) {M : Mat AB} (hs : State M) :
    ∑ j, weights Y M j = 1 := by
  rw [weights_readout,observed_total,redB_trace,hs.2,Complex.one_re]

theorem pol_sum (X : Frame A) (Y : Frame B) {M : Mat AB} (hs : State M) :
    ∑ j, weights Y M j * scores X Y M j = pol X (redA M) := by
  simp only [weights,scores,weighted_pol X (condA_psd Y hs.1 _),pol,
    sum_sub_distrib,← Finset.sum_apply,← observed_sum,condA_total]

theorem side_sum {X Z : Frame A} (hp : unbiased X Z) (Y : Frame B) {M : Mat AB} (hs : State M) :
    ∑ j, weights Y M j * other X Z Y M j = side X Z (redA M) := by
  simp only [weights,other,weighted_side hp (condA_psd Y hs.1 _),side,off,
    ← mul_sum, ← Complex.im_sum, ← sum_mul, ← Matrix.sum_apply,
    ← coordinates_sum,condA_total]

theorem measured_law (X : Frame A) {L : Mat A} (hl : L.PosSemidef) (i : A) :
    observed X L i = mass L * law (u X L) i := by
  have h := weighted_pol X hl
  unfold pol at h
  have e := mass_eq X L
  fin_cases i <;> norm_num [law,signAt] <;> linarith only [e,h]

theorem table_form (Q : Setting) {M : Mat AB} (hs : State M) :
    bornTable Q M = recordTable (weights Q.second M) (scores Q.first Q.second M) := by
  funext i j
  change Function.swap (bornTable Q M) j i = _
  rw [← condA_table]
  exact measured_law _ (condA_psd _ hs.1 j) _

theorem row_form (Q : Setting) {M : Mat AB} (hs : State M) :
    firstMarg (bornTable Q M) = law (pol Q.first (redA M)) := by
  have h : mass (redA M) = 1 := by rw [mass,redA_trace,hs.2,Complex.one_re]
  rw [Fair.row_law]
  funext i
  rw [measured_law _ (redA_psd hs.1),u,h,one_mul,div_one]

theorem mean_form (Q : Setting) (M : Mat AB) :
    Boundary.mean (bornTable Q M) = pol Q.first (redA M) := by rw [born_mean,pol_eq]

theorem variance_form (Q : Setting) (M : Mat AB) :
    Boundary.variance (bornTable Q M) =
    (∑ j, weights Q.second M j * scores Q.first Q.second M j ^ 2) -
      pol Q.first (redA M) ^ 2 := by
  rw [Boundary.variance,mean_form]
  congr 1
  apply sum_congr rfl
  intro j _
  have e := condA_table Q M j
  rw [scores,u,pol,weights,mass_eq Q.first,e,Boundary.column]
  simp only [Function.swap]
  by_cases h : bornTable Q M 0 j + bornTable Q M 1 j = 0
  · simp [h]
  field_simp
  ring

theorem table_info (Q : Setting) {M : Mat AB} (hs : State M) :
    Real.log 2 * Fair.info Q.first Q.second M =
    Hidden.holevo (weights Q.second M) (fun j => (scores Q.first Q.second M j)^2)
      (pol Q.first (redA M)^2) := by
  change Real.log 2 * mutualBits (bornTable Q M) = _
  rw [mutualBits, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    information,row_form Q hs,table_form Q hs,trace_of_record,record_entropy]
  simp only [law_entropy,mul_sub,sum_sub_distrib,← sum_mul,weights_sum _ hs,
    ← mul_div_assoc,← sum_div,Hidden.holevo]
  ring

theorem block_info {X Z : Frame A} (hp : unbiased X Z) (Y : Frame B)
    {M : Mat AB} (hs : State M) :
    Real.log 2 * Fair.ensembleInfo Y M = Hidden.holevo (weights Y M)
      (fun j => scores X Y M j ^ 2 + scores Z Y M j ^ 2 + other X Z Y M j ^ 2)
      (pol X (redA M)^2 + pol Z (redA M)^2 + side X Z (redA M)^2) := by
  have h : mass (redA M) = 1 := by rw [mass,redA_trace,hs.2,Complex.one_re]
  rw [Fair.ensembleInfo,mul_sub,mul_add,block_entropy hp (redA_psd hs.1),
    ← weights_readout, bits,mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_sum]
  simp_rw [fun j => block_entropy hp (condA_psd Y hs.1 j)]
  have ht : ∑ j, mass (condA Y M j) = 1 := weights_sum _ hs
  simp only [weights,scores,other,u,w,h,div_one,Real.log_one,mul_zero,neg_zero,one_mul,
    zero_add,entropy,mul_sub,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← sum_mul,ht,
    ← mul_div_assoc,← sum_div,Hidden.holevo]
  ring

end CQC.Cover.Physical.Bloch
