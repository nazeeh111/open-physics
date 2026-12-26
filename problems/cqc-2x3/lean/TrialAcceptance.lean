import CQC.TrialCap

/-! Exact checks of degenerate scalar cases and the signed
specialization of the trial bound. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch.Audit
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

example : d 0 = 1/3 ∧ e 0 = 0 := by simp [d,e]
example : Avg (fun r => r^2/(1+r*0)) (1/3) :=
  avg_rr (z := 0) (by norm_num) |>.replace (fun _ => rfl) (by simp [d])
example : Avg (fun r => r*second r/(1+r*0)) 0 :=
  avg_cross (z := 0) (by norm_num) |>.replace (fun _ => rfl) (by simp [e])
example (U V : Mat B) (x z p : ℝ) :
    chosen U V 0 (p • U) 0 0 (79/100) 1 x z =
      V + (-p-79/100*x*z*d z) • U := by
  simpa only [mul_zero,zero_smul,add_zero,one_smul,zero_div] using
    cap_chosen U V (79/100) x z p 0

example {Q R : Setting} {M : Mat AB} (hp : unbiased Q.first R.first) (hi : Interior M)
    (p k j : ℝ)
    (hv : let x := mean (bornTable Q M)
          let z := mean (bornTable R M)
          ∃ l m : ℝ, ∀ u v : ℝ, u^2+v^2 < 1 →
            corrected (79/100) x z + l*(u-x) + m*(v-z) +
              2*p*(u-x)*(v-z) + k*(u-x)^2 ≤ corrected (79/100) u v) :
    let U := centeredScore Q M
    let V := centeredScore R M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let c : ℝ := 79/100
    (1-c*j^2/3)*variance (bornTable R M) + k*variance (bornTable Q M) -
      (c*j*z/3)*expect (redB M) (U*V+V*U) -
      gamma (redB M) (qroot (redB M))
        ((1+c*x*d z*j) • V + (-p-c*x*z*d z) • U + (c*j/6) • (U*V+V*U))
      ≤ 2*Real.log 2 * defect Q R M :=
  cap_trial hp hi p k j hv

end CQC.Cover.Physical.Bloch.Audit

#print axioms CQC.Testing.Trial.avg_recip
#print axioms CQC.Testing.Trial.avg_cross
#print axioms CQC.Cover.Physical.Bloch.phase_trial
#print axioms CQC.Cover.Physical.Bloch.signal_components
#print axioms CQC.Cover.Physical.Bloch.support_cost
#print axioms CQC.Cover.Physical.Bloch.normal_trial
#print axioms CQC.Cover.Physical.Bloch.label_trial
#print axioms CQC.Cover.Physical.Bloch.weighted_trial
#print axioms CQC.Cover.Physical.Bloch.cap_trial
