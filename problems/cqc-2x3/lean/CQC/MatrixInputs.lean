import CQC.FixedChecks
import CQC.BoxRegion

/-! A common sufficient condition in which no unverified input
mentions a bipartite density operator or the entropy
of a measured table. The three comparisons remain hypotheses. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Geometry CQC.Entropy
open scoped Matrix ComplexOrder

theorem of_box_checks (h : Boxes.Checks) : BoxBounds := by
  intro s hs t ht x z ha hb hc he hx hz hd
  exact (h s hs t ht x z ha hb hc he hx hz hd).regional

theorem all_from_matrices (small : SmallChecks) (cap : CapTests) (boxes : Boxes.Checks)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  all_from_checks small cap (of_box_checks boxes) hp hs

end CQC.Cover.Application
