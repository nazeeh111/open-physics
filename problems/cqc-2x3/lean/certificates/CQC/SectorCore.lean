import CQC.RowIntervals
import CQC.ClosedAxis
import CQC.StripWeights
import CQC.ExplicitBits
import CQC.UniformInformation
import CQC.RectProved

/-!
A small interface between the arithmetic of each row and the information
inequality. Keep the two tests, their actual coordinates and the 77 fixed
comparisons in scope. No estimate from a different address is needed.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.FirstSector
open CQC.Cover.Physical CQC.Cover.Rigidity CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

def Band (l r b t : ℕ) : Prop :=
  ∀ x z : ℝ, x ∈ Set.Icc (Geometry.coord l) (Geometry.coord r) →
    z ∈ Set.Icc (Geometry.coord b) (Geometry.coord t) →
    ∃ i : Address, row i = true ∧
      x ∈ Set.Icc (Geometry.coord (Index.entry i).region.left)
        (Geometry.coord (Index.entry i).region.right) ∧
      z ∈ Set.Icc (Geometry.coord (Index.entry i).region.low)
        (Geometry.coord (Index.entry i).region.high)

namespace Band
variable {l r b t cut : ℕ}

theorem of_row (i : Address) (ok : row i = true) :
    Band (Index.entry i).region.left (Index.entry i).region.right
      (Index.entry i).region.low (Index.entry i).region.high :=
  fun _ _ hx hz => ⟨i, ok, hx, hz⟩

theorem across (left : Band l cut b t) (right : Band cut r b t) : Band l r b t := by
  intro x z hx hz
  rcases le_total x (Geometry.coord cut) with h | h
  · exact left x z ⟨hx.1,h⟩ hz
  exact right x z ⟨h,hx.2⟩ hz

theorem above (lower : Band l r b cut) (upper : Band l r cut t) : Band l r b t := by
  intro x z hx hz
  rcases le_total z (Geometry.coord cut) with h | h
  · exact lower x z hx ⟨hz.1,h⟩
  exact upper x z hx ⟨h,hz.2⟩

theorem classified {Q R : Setting} {M : Mat AB}
    (h : Band l r b t) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (Geometry.coord l) (Geometry.coord r))
    (hz : largeMean Q R M ∈ Set.Icc (Geometry.coord b) (Geometry.coord t)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  obtain ⟨i, ok, hit⟩ := h _ _ hx hz
  exact ⟨Entry.quantitative_closed CQC.Cover.Application.verified_atoms (verified i ok) hp hs hit,
    Entry.classified CQC.Cover.Application.verified_atoms (verified i ok) hp hs hit⟩

end Band

theorem weight {x z : ℝ} (hz : z ∈ Set.Icc (1/4) (1/2)) :
    1/16 ≤ crossWeight x z := by
  have h₁ : (1/4:ℝ)^2 ≤ z^2 := pow_le_pow_left₀ (by norm_num) hz.1 2
  have h₂ : z^2 ≤ (1/2:ℝ)^2 :=
    pow_le_pow_left₀ (le_trans (by norm_num : (0:ℝ) ≤ 1/4) hz.1) hz.2 2
  have h₃ := mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*z^2 by linarith only [h₂])
  unfold crossWeight
  linarith only [h₁,h₃]

end CQC.Cover.Boxes.Recorded.Concrete.FirstSector
#print axioms CQC.Cover.Boxes.Recorded.Concrete.FirstSector.Band.of_row
#print axioms CQC.Cover.Boxes.Recorded.Concrete.FirstSector.Band.above
#print axioms CQC.Cover.Boxes.Recorded.Concrete.FirstSector.Band.across
#print axioms CQC.Cover.Boxes.Recorded.Concrete.FirstSector.Band.classified
#print axioms CQC.Cover.Boxes.Recorded.Concrete.FirstSector.weight
