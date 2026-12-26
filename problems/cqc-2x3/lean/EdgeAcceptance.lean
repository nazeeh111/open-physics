import CQC.EdgeCap

/-! Independent applications. The signed scalar theorem is unconditional.
The reduction to the original physical cap obligation uses precisely the
two fixed qutrit comparisons. -/

noncomputable section
namespace CQC.EdgeAudit
open CQC.Cover CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Edge
open CQC.Cover.Boundary CQC.Cover.Application CQC.Entropy
open Matrix
open scoped Matrix ComplexOrder

theorem scalar_support (x z : ℝ) (hx : 1999/2000 ≤ |x|) (hd : x^2+z^2 < 1) :
    ∃ l m : ℝ, ∀ u v : ℝ, u^2+v^2 ≤ 1 →
      corrected (79/100) x z + l*(u-x) + m*(v-z) +
      2*price x z*(u-x)*(v-z) + 38*(price x z)^2*(u-x)^2 ≤ corrected (79/100) u v := by
  refine ⟨priceU x z,priceV x z,fun u v h => ?_⟩
  rw [cost_agrees,cost_agrees]
  exact closed_minorant hx hd h

theorem physical_reduction (h0 : endpoint 0) (h1 : endpoint (1/20)) :
    ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → 1999/2000 ≤ z → Regional (1/500) x z :=
  (show CapTests from ⟨h1,h0⟩).region

theorem covered (h0 : endpoint 0) (h1 : endpoint (1/20))
    (small : ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1/5 → Regional (1/4000) x z)
    (boxes : ∀ s ∈ Geometry.strips, ∀ t ∈ s.tiles,
      Geometry.Holds (fun x z => 0 < x → x ≤ z → x^2+z^2 < 1 →
        Regional (1/400000000) x z) t)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M :=
  (all_from_three ⟨small,physical_reduction h0 h1,boxes⟩ hp hs).2.1

end CQC.EdgeAudit

#print axioms CQC.Cover.Edge.integrated_piece
#print axioms CQC.Cover.Edge.accel_nonpos
#print axioms CQC.Cover.Edge.tangent
#print axioms CQC.Cover.Edge.Near.slopes
#print axioms CQC.Cover.Edge.signed_support
#print axioms CQC.Cover.Edge.closed_minorant
#print axioms CQC.Cover.Edge.Biased.pay
#print axioms CQC.Cover.Physical.Bloch.CapTests.scaled
#print axioms CQC.Cover.Physical.Bloch.CapTests.region
#print axioms CQC.EdgeAudit.scalar_support
#print axioms CQC.EdgeAudit.physical_reduction
#print axioms CQC.EdgeAudit.covered
