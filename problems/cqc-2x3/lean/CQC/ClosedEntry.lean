import CQC.FixedMeans
import CQC.MatrixEntry

/-! Use one verified rectangle independently of every other
rectangle in the archive. The endpoints are closed in both
coordinates, even for a singular density matrix. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Entry
open CQC.Cover.Physical CQC.Cover.Application CQC.Cover.Relative CQC.Entropy Fixed
open scoped Matrix ComplexOrder

variable {r : Entry} {Q R : Setting} {M : Mat AB}

theorem verified_two (hc : corners r = true) (hn : numerical r = true)
    (he : extra r = true) (hw : frame r = true)
    (hm : r.Throughout Matrices) (hd : r.Throughout Supports) : r.Verified :=
  ((both hc hn he hd (matrix_test hc hw hm)).needs hn).verified hc

def Covers (r : Entry) (Q R : Setting) (M : Mat AB) : Prop :=
  smallMean Q R M ∈ Set.Icc (Geometry.coord r.region.left) (Geometry.coord r.region.right) ∧
  largeMean Q R M ∈ Set.Icc (Geometry.coord r.region.low) (Geometry.coord r.region.high)

theorem corner_inside (r : Entry) :
    Geometry.coord r.region.right^2 + Geometry.coord r.region.high^2 < 1 := by
  rw [Geometry.coord,Geometry.coord,div_pow,div_pow,← add_div,
    div_lt_iff₀ (by norm_num : 0 < (100000000:ℝ)^2),one_mul]
  exact_mod_cast r.dimensions.2.2.2

theorem Covers.inside (h : r.Covers Q R M) :
    smallMean Q R M^2 + largeMean Q R M^2 < 1 := by
  have ho := mean_order Q R M
  exact lt_of_le_of_lt (add_le_add (pow_le_pow_left₀ ho.1 h.1.2 2)
    (pow_le_pow_left₀ (ho.1.trans ho.2) h.2.2 2)) (corner_inside r)

theorem regional (atoms : AtomTests) (hv : r.Verified) (h : r.Covers Q R M)
    (hx : 0 < smallMean Q R M) :
    Regional (1/400000000) (smallMean Q R M) (largeMean Q R M) := by
  have hl := hv.tested.holds _ _ h.1.1 h.1.2 h.2.1 h.2.2 hx (mean_order Q R M).2 h.inside
  exact (hl.atPoint (fun i => i.readback.mpr (atoms.bounded i))
    (fun i => i.readback.mpr (atoms.free i)) hx (mean_order Q R M).2 h.inside).regional

theorem quantitative (atoms : AtomTests) (hv : r.Verified) (hp : paired Q R)
    (hs : State M) (h : r.Covers Q R M) (hx : 0 < smallMean Q R M) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M :=
  fixed_means hp hs h.inside (regional atoms hv h hx)

theorem relative (atoms : AtomTests) (hv : r.Verified) (hp : paired Q R)
    (hs : State M) (h : r.Covers Q R M) :
    (regionalRate (1/400000000) Q R M / (1+regionalRate (1/400000000) Q R M)) *
      quantum M ≤ defect Q R M := by
  rcases (mean_order Q R M).1.eq_or_lt with he|hx
  · have hz : regionalRate (1/400000000) Q R M = 0 := by rw [regionalRate,← he]; ring
    rw [hz,zero_div,zero_mul]
    exact sub_nonneg.mpr (fair_information hp.1 hs he.symm)
  exact regional_bound Q R hs (by norm_num) (quantitative atoms hv hp hs h hx)

theorem classified (atoms : AtomTests) (hv : r.Verified) (hp : paired Q R)
    (hs : State M) (h : r.Covers Q R M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  fixed_classification hp hs (by norm_num : (0:ℝ)<1/400000000) h.inside (regional atoms hv h)

end CQC.Cover.Boxes.Recorded.Entry
