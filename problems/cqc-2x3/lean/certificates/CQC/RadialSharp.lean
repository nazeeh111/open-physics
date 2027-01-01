import CQC.RadialClosedRelease

/-!
The first omitted ordered corner for the 599-address set is number
47. Test its incidence against all 1,753 half-open rectangles. Only
this one corner is needed to prove sharpness for this selection.
The resulting equivalence concerns geometric coverage alone.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Selected
open Radial
set_option maxRecDepth 131072
set_option maxHeartbeats 500000000

noncomputable def sole (j : Address) : Bool :=
  let q := (Index.entry j).region
  decide ((q.left ≤ left 47 ∧ left 47 < q.right ∧
    q.low ≤ bottom 47 ∧ bottom 47 < q.high) → (47 : Address) = j)

theorem checked_corner : (List.finRange 1753).all sole = true := by decide +kernel

theorem exposed : PrivateCorner 47 := by
  refine ⟨by decide +kernel, ?_⟩
  intro j a b c d
  have e := List.all_eq_true.mp checked_corner j (List.mem_finRange j)
  unfold sole at e
  exact (of_decide_eq_true e) ⟨a,b,c,d⟩

theorem sharp (r : ℝ) :
    CoversDisk ids r ↔ r ≤ 1282564733503297 := by
  constructor
  · exact no_larger exposed limit.2
  · intro h
    have cov := Edge.closed_test disk (by decide +kernel)
    have eq : ((1282564733503296 : ℕ) : ℝ)+1 = 1282564733503297 := by norm_num
    rw [eq] at cov
    exact fun x z hx hz hr => cov x z hx hz (hr.trans h)

end CQC.Cover.Boxes.Recorded.Concrete.Selected
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.checked_corner
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.exposed
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.sharp
