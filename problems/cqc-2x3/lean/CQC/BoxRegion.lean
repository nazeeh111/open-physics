import CQC.BoxOrdering
import CQC.BoxReturn

/-! The reduction of a rectangle to a comparison on a qutrit alone.
The physical sign and ordering changes are made within the two
measurement frames. -/
noncomputable section
namespace CQC.Cover.Boxes
open CQC.Cover.Physical CQC.Cover.Physical.Ordering CQC.Cover.Application
open CQC.Cover.Geometry CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem At.ordered {x z : ℝ} (h : At x z) : Ordered (1/400000000) x z := by
  intro Q R M hp hi hx hz
  subst x
  subst z
  exact actual hp hi h

theorem At.regional {x z : ℝ} (h : At x z) : Regional (1/400000000) x z :=
  h.ordered.regional

def Checks : Prop :=
  ∀ s ∈ strips, ∀ t ∈ s.tiles,
    Holds (fun x z => 0 < x → x ≤ z → x^2+z^2 < 1 → At x z) t

end CQC.Cover.Boxes
