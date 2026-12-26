import CQC.ClosedSmall

/-! Boundary tests at zero and unit noise, equal readouts and zero rates. -/
noncomputable section
namespace CQC.Cover.Application.Upper.Audit
open CQC.Cover.Physical CQC.Cover.Boundary CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder

theorem full_noise (Q : Setting) (M : Mat AB) :
    mean (bornTable Q (mixPath M 0)) = 0 := by
  rw [mixPath,mean_mix]
  norm_num

theorem no_noise (Q : Setting) (M : Mat AB) :
    mean (bornTable Q (mix M (1/6) 0)) = mean (bornTable Q M) := by
  rw [mean_mix,sub_zero,one_mul]

theorem same_setting (Q : Setting) (M : Mat AB) (n : ℕ) :
    |mean (bornTable Q (mixPath M n))| ≤ |mean (bornTable Q M)| := by
  simpa only [largeMean,max_self] using path_le Q Q M n

theorem zero_rate (Q R : Setting) (M : Mat AB) (k : ℝ)
    (hx : smallMean Q R M = 0) : regionalRate k Q R M = 0 := by
  simp [regionalRate,hx]

theorem recover (Q R : Setting) (M : Mat AB) :
    regionalRate (1/100000000000000) Q R M = rate Q R M := rfl

end CQC.Cover.Application.Upper.Audit

#print axioms CQC.Cover.Relative.regionalRate_eq
#print axioms CQC.Cover.Relative.regional_bound
#print axioms CQC.Cover.Application.Upper.mean_mix
#print axioms CQC.Cover.Application.Upper.path_le
#print axioms CQC.Cover.Application.Upper.quantitative
#print axioms CQC.Cover.Application.Upper.information
#print axioms CQC.Cover.Application.Upper.product_iff
#print axioms CQC.Cover.Application.Upper.classification
#print axioms CQC.Cover.Application.Upper.Audit.full_noise
#print axioms CQC.Cover.Application.Upper.Audit.no_noise
#print axioms CQC.Cover.Application.Upper.Audit.same_setting
#print axioms CQC.Cover.Application.Upper.Audit.zero_rate
#print axioms CQC.Cover.Application.Upper.Audit.recover
