import CQC.ScoreLaws
import CQC.TestInformation

/-! Supporting planes for the corrected scalar function, integrated
against the actual ensemble. No sign convention on either bias is
used. Affine terms may be specified by any valid supporting slopes. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open CQC.Testing CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def Supports (c h x z : ℝ) (P p : ℝ → ℝ) : Prop :=
  ∃ l m : ℝ, ∀ u v : ℝ, u^2+v^2 < 1 →
    h*corrected c x z + l*(u-x)+m*(v-z) + P (u-x) + 2*p (u-x)*(v-z) ≤ h*corrected c u v

theorem mean_open {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) :
    mean (bornTable Q M)^2 + mean (bornTable R M)^2 < 1 := by
  obtain ⟨U,q,he,_⟩ := state_spectrum hi.2.2.1.posSemidef
  have h1 := spectral_length hp hi.2.2.1.posSemidef he
  have h2 : q 0 + q 1 = 1 := by
    have a := mass_eq U (redA M)
    rw [observed_spectrum he,mass,redA_trace,hi.2.1,Complex.one_re] at a
    exact a.symm
  have h3 : (q 0+q 1)^2 = 1 := by rw [h2,one_pow]
  rw [mean_form,mean_form]
  linarith only [h1,h3,sq_nonneg (side Q.first R.first (redA M)),
    mul_pos (strict_spectrum hi.2.2.1 he 0) (strict_spectrum hi.2.2.1 he 1)]

theorem support_cost {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) {c h : ℝ} {P p : ℝ → ℝ}
    (hv : Supports c h (mean (bornTable Q M)) (mean (bornTable R M)) P p) :
    expect (redB M) (mapped Q M P) + 2*expect (residual R M) (mapped Q M p) ≤
      h*correctedGap c Q.first R.first Q.second M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  rw [mean_form,mean_form] at hv
  obtain ⟨l,m,hv⟩ := hv
  have ha := coordinate_gap Q hs Q.first
  have hb := coordinate_gap Q hs R.first
  have ht := weights_sum Q.second hs
  have hw := fun j => mass_nonneg (condA_psd Q.second hs.1 j)
  have ht' := congrArg (fun w => w*(h*corrected c (pol Q.first (redA M))
    (pol R.first (redA M)))) ht
  have hl := congrArg (fun w => l*w) ha
  have hm := congrArg (fun w => m*w) hb
  dsimp only at ht' hl hm
  rw [mapped_mean,residual_mapped Q R hs,correctedGap,mul_sub]
  apply le_sub_iff_add_le.mpr
  rw [← one_mul (h*corrected c (pol Q.first (redA M)) (pol R.first (redA M))),← ht']
  have he : l*(∑ j, weights Q.second M j * (scores Q.first Q.second M j -
        pol Q.first (redA M))) +
      m*(∑ j, weights Q.second M j * (scores R.first Q.second M j -
        pol R.first (redA M))) = 0 := by rw [hl,hm,mul_zero,mul_zero,zero_add]
  rw [← zero_add (_ + _ + _),← he]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ weights Q.second M j := hw j
  have h1 := mul_le_mul_of_nonneg_left (hv _ _ (open_column hp Q.second hi.1 j)) h0
  rw [center,mean_form,mean_form]
  linarith only [h1]

end CQC.Cover.Physical.Bloch
