import CQC.RadialRelease
import CQC.RadialClosure

/-! Use the exact closed radius of the 599-row release. Equality at
the first omitted radius is allowed. Only the 104 decisions whose
ordered lower corners are strictly inside the disk enter the estimate. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Selected
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 450000000

noncomputable def chosen104 := Radial.Edge.keep ids 1282564733503296

theorem interior_count : chosen104.length = 104 := by decide +kernel
theorem small_count : (Radial.Edge.keep ids 1279999999999999).length = 103 := by decide +kernel

theorem active : ∀ i ∈ chosen104, row i = true :=
  Radial.Edge.retained actual

theorem includes_closed :
    Radial.CoversDisk chosen104 1282564733503297 := by
  have h := Radial.Edge.keep_covers disk (by decide +kernel)
  have eq : ((1282564733503296 : ℕ) : ℝ)+1 = 1282564733503297 := by norm_num
  rw [eq] at h
  exact h

theorem no_larger {u : List Address} (exposed : Radial.PrivateCorner 47)
    (omitted : (47 : Address) ∉ u)
    {r : ℝ} (cover : Radial.CoversDisk u r) : r ≤ 1282564733503297 := by
  by_contra! hr
  apply omitted
  apply Radial.indispensable exposed cover
  unfold Radial.Needed
  rw [limit.1]
  simpa only [Nat.cast_ofNat] using hr

end CQC.Cover.Boxes.Recorded.Concrete.Selected

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

theorem exact_checked_product
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 11282564733503297/20000000000000000) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm := by
  have hp := paired_frames ha hb
  have bound : (Matrix.trace (redA M * redA M)).re ≤
      1/2 + (1282564733503297 : ℝ)/20000000000000000 := by
    linarith only [hq]
  exact measured_product hm (Concrete.Radial.product Concrete.Selected.active hp ⟨hm,ht⟩
    (Concrete.Radial.Edge.state Concrete.Selected.includes_closed hp ⟨hm,ht⟩ bound))

end CQC.Cover.Support

#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.interior_count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.small_count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.active
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.includes_closed
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.no_larger
#print axioms CQC.Cover.Support.exact_checked_product
