import CQC.ScoreLaws
import CQC.TestInformation

/-! Strict column laws for the small square. All three Bloch
coordinates are retained until the local fourth-order comparison. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem open_ball {X Z : Frame A} (hp : unbiased X Z) {N : Mat A} (hn : N.PosDef) :
    u X N ^ 2 + u Z N ^ 2 + w X Z N ^ 2 < 1 := by
  obtain ⟨U,d,he,_⟩ := state_spectrum hn.posSemidef
  unfold u w
  rw [div_pow,div_pow,div_pow,← add_div,← add_div,div_lt_one (sq_pos_of_pos (mass_pos hn)),
    spectral_length hp hn.posSemidef he,mass_eq U,observed_spectrum he]
  linarith only [mul_pos (strict_spectrum hn he 0) (strict_spectrum hn he 1)]

theorem condA_pd (Y : Frame B) {M : Mat AB} (hm : M.PosDef) (j : B) :
    (condA Y M j).PosDef := slab_pd colsAB (basisPair ⟨1,Y⟩) hm j

def strict_ensemble {X Z : Frame A} (hp : unbiased X Z) (Y : Frame B)
    {M : Mat AB} (hi : Interior M) :
    Hidden.Ensemble B (pol X (redA M)) (pol Z (redA M)) (side X Z (redA M)) where
  p := weights Y M
  u := scores X Y M
  v := scores Z Y M
  w := other X Z Y M
  pos j := mass_nonneg (condA_psd Y hi.1.posSemidef j)
  mass := weights_sum Y ⟨hi.1.posSemidef,hi.2.1⟩
  first := pol_sum X Y ⟨hi.1.posSemidef,hi.2.1⟩
  second := pol_sum Z Y ⟨hi.1.posSemidef,hi.2.1⟩
  third := side_sum hp Y ⟨hi.1.posSemidef,hi.2.1⟩
  ball j := open_ball hp (condA_pd Y hi.1 j)

def pair_table {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) :
    BiasSum.Table B (mean (bornTable Q M)) (mean (bornTable R M)) where
  w := weights Q.second M
  u := scores Q.first Q.second M
  v := scores R.first Q.second M
  pos j := mass_nonneg (condA_psd Q.second hi.1.posSemidef j)
  mass := weights_sum Q.second ⟨hi.1.posSemidef,hi.2.1⟩
  first := (pol_sum _ _ ⟨hi.1.posSemidef,hi.2.1⟩).trans (mean_form Q M).symm
  second := (pol_sum _ _ ⟨hi.1.posSemidef,hi.2.1⟩).trans (mean_form R M).symm
  disk j := (open_column hp Q.second hi.1 j).le

theorem gap_identify {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) :
    (pair_table hp hi).gap MomentLift.B₀ =
      correctedGap 1 Q.first R.first Q.second M := by
  have he : MomentLift.B₀ = corrected 1 := by
    funext a b
    rw [MomentLift.B₀,corrected,Plane.phi,Hidden.energy,slope_abs]
    ring
  simp only [he,BiasSum.Table.gap,pair_table,mean_form,correctedGap]

end CQC.Cover.Physical.Bloch
