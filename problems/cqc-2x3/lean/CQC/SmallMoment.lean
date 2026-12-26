import CQC.SmallEnsemble
import CQC.TrialForm

/-! The lifted scalar moment in the actual qutrit frame, including
the cases in which either mean vanishes. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def momentCost (Q R : Setting) (M : Mat AB) :=
  expect (imbalance R.first M) (centeredScore Q M * centeredScore Q M) +
    2*mean (bornTable Q M) * expect (imbalance R.first M) (centeredScore Q M)

theorem imbalance_mapped (Q R : Setting) {M : Mat AB} (hs : State M) (p : ℝ → ℝ) :
    expect (imbalance R.first M) (mapped Q M p) =
    ∑ j, weights Q.second M j * scores R.first Q.second M j * p (center Q M j) := by
  rw [mapped,likelihood_expectation]
  simp_rw [signal_sample _ _ hs.1]

theorem moment_identify {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) :
    (pair_table hp hi).gap MomentLift.moment = momentCost Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have e := (pol_sum R.first Q.second hs).trans (mean_form R M).symm
  rw [momentCost,← mapped_id,mapped_product,imbalance_mapped _ _ hs,imbalance_mapped _ _ hs,
    mul_sum,← sum_add_distrib]
  simp only [BiasSum.Table.gap,pair_table,MomentLift.moment]
  rw [← e,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [center,id_eq]
  ring

theorem lift_bound {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let g := MomentLift.gamma x z
    x^2/5 ≤ g ∧ g ≤ 87/10000 ∧
      2*g*z*momentCost Q R M ≤ correctedGap 1 Q.first R.first Q.second M := by
  have hx1 : mean (bornTable Q M)^2 ≤ 1/25 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rwa [sq_abs,show (1/5:ℝ)^2 = 1/25 by norm_num] at h
  have hz1 : mean (bornTable R M)^2 ≤ 1/25 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rwa [sq_abs,show (1/5:ℝ)^2 = 1/25 by norm_num] at h
  have h := MomentLift.real_scalar (pair_table hp hi) (open_column hp Q.second hi.1) hx1 hz1
  rwa [moment_identify hp hi,gap_identify hp hi] at h

end CQC.Cover.Physical.Bloch
