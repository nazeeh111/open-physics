import CQC.SevenRows
import CQC.UniformInformation
import CQC.RowIntervals

/-! Proofs for closed pieces of the recorded cover.

Both coordinates are integers in units of 10⁻⁸. A certified band supplies
an actual successful address at every point. The same address supplies
the two numerical tests and the geometry. Each join includes its seam.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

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
  · exact left x z ⟨hx.1, h⟩ hz
  exact right x z ⟨h, hx.2⟩ hz

theorem above (lower : Band l r b cut) (upper : Band l r cut t) : Band l r b t := by
  intro x z hx hz
  rcases le_total z (Geometry.coord cut) with h | h
  · exact lower x z hx ⟨hz.1, h⟩
  exact upper x z hx ⟨h, hz.2⟩

variable {Q R : Setting} {M : Mat AB}

theorem classified (h : Band l r b t) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (Geometry.coord l) (Geometry.coord r))
    (hz : largeMean Q R M ∈ Set.Icc (Geometry.coord b) (Geometry.coord t)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  obtain ⟨i, ok, hit⟩ := h _ _ hx hz
  exact classified_at_row i ok hp hs hit

/-- A uniform information estimate on a smaller closed portion, with no
division by the information of the state. A zero lower mean is allowed. -/
theorem information (h : Band l r b t) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (Geometry.coord l) (Geometry.coord r))
    (hz : largeMean Q R M ∈ Set.Icc (Geometry.coord b) (Geometry.coord t))
    {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1)
    (ha' : a ≤ smallMean Q R M) (hc' : largeMean Q R M ≤ c) :
    (1/400000000 * a^2 * (1-c^2) / (1 + 1/400000000 * a^2 * (1-c^2))) *
      quantum M ≤ defect Q R M :=
  Relative.uniform hs (by norm_num : (0:ℝ) ≤ 1/400000000) ha hc ha' hc'
    (h.classified hp hs hx hz).1

end Band

/-- Exact residual set. A residual address is an obligation for this
particular table proof. It need not represent a failure of the inequality. -/
def unverified (s : Finset Address) : Finset Address := sᶜ

theorem residual_count (s : Finset Address) :
    (unverified s).card = 1753 - s.card := by
  rw [unverified, Finset.card_compl, Fintype.card_fin]

theorem residual_iff {s : Finset Address} (known : ∀ i ∈ s, row i = true) :
    passed = true ↔ ∀ i ∈ unverified s, row i = true := by
  rw [all_rows]
  refine ⟨fun h i _ => h i, fun h i => ?_⟩
  by_cases hi : i ∈ s
  · exact known i hi
  exact h i (Finset.mem_compl.mpr hi)

end CQC.Cover.Boxes.Recorded.Concrete

#print axioms CQC.Cover.Boxes.Recorded.Concrete.Band.of_row
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Band.across
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Band.above
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Band.classified
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Band.information
#print axioms CQC.Cover.Boxes.Recorded.Concrete.residual_count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.residual_iff
