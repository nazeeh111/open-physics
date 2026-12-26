import CQC.CoverPlanePhysical
import CQC.CoverFairCases

/-! Discharging the supporting-plane field and isolating the remaining regional estimates. -/

noncomputable section
namespace CQC.Cover.Application
open scoped ComplexOrder
open CQC.Entropy CQC.Cover.Geometry CQC.Cover.Physical CQC.Cover.Boundary
open CQC.Cover.Relative CQC.Cover.Margin

theorem support_region (a b : ℝ) (h : margin a b) (x z : ℝ)
    (hx : a ≤ x) (hz : b ≤ z) (_ : x ≤ z) (_ : x^2+z^2 < 1) : target x z := by
  intro Q R M hp hm h1 h2
  exact plane_quantitative hp.1 ⟨hm.1.posSemidef,hm.2.1⟩ h (hx.trans_eq h1.symm) (hz.trans_eq h2.symm)

/-- The three inputs needed by the original quantitative reduction after
proving the supporting-plane estimate. -/
structure Remaining : Prop where
  small : ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1/5 → Regional (1/4000) x z
  cap : ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → 1999/2000 ≤ z → Regional (1/500) x z
  boxes : ∀ s ∈ strips, ∀ t ∈ s.tiles,
    Holds (fun x z => 0 < x → x ≤ z → x^2+z^2 < 1 → Regional (1/400000000) x z) t

theorem Remaining.inputs (h : Remaining) : Inputs :=
  ⟨h.small,h.cap,h.boxes,support_region⟩

/-- A single pair of MUBs and an arbitrary, possibly singular, state.
No estimates on states outside the indicated region are used. -/
theorem strict_on_plane {a b : ℝ} {Q R : Setting} {M : Mat AB}
    (hp : paired Q R) (hs : State M) (h : margin a b)
    (hx : a ≤ smallMean Q R M) (hz : b ≤ largeMean Q R M) (hn : M ≠ productOfMarginals M) :
    0 < defect Q R M := by
  have hb : 0 < smallMean Q R M := lt_trans (by norm_num : (0:ℝ)<1/200) (h.1.trans_le hx)
  have hpos := pow_pos hb 2
  have h1 : 0 < 1 - largeMean Q R M ^ 2 := by linarith only [hpos,closed_disk hs hp]
  have hr : 0 < rate Q R M := mul_pos (mul_pos (by norm_num) hpos) h1
  have he : 0 < quantum M :=
    (subadditivity hs).1.lt_of_ne (Ne.symm (mt (subadditivity hs).2.mp hn))
  exact lt_of_lt_of_le (mul_pos (div_pos hr (by positivity)) he)
    (relative_bound Q R hs (plane_quantitative hp.1 hs h hx hz))

/-- The sign, strictness off the products when both means are nonzero,
and all equality cases share the same three regional hypotheses. -/
theorem from_remaining (h : Remaining) {Q R : Setting} (hp : paired Q R)
    {M : Mat AB} (hs : State M) :
    (mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
       vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M) ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  ⟨inequality_from_regions h.inputs hp hs,equality_from_regions h.inputs hs hp⟩

end CQC.Cover.Application
