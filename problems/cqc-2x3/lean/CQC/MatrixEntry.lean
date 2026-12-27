import CQC.MatrixRemainder
import CQC.LastTests

/-! All row restrictions, nonzero scalar pivots and changes
of scale are accounted for here. The only remaining continuous
tests are the two compressed matrices and the disk estimates. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.Boxes.TestMatrix

namespace Entry

def bsData (r : Entry) (u v : ℝ) :=
  (boundedCase (r.atParam u v) (r.boundedAtom u v)).system (r.x u) (r.z v)
def tsData (r : Entry) (u v : ℝ) :=
  (tailCase (r.atParam u v) (r.x u) (r.z v) (r.freeAtom u v)).system (r.z v)
def usData (r : Entry) (u v : ℝ) :=
  (freeCase (r.atParam u v) (r.x u) (r.z v) (r.freeAtom u v)).system (r.x u) (r.z v)

def Matrices (r : Entry) (u v : ℝ) : Prop :=
  match r.kind with
  | .bounded => TestMatrix.positive (bSmall (r.bsData u v)) ∧
      TestMatrix.positive (bLarge (r.bsData u v))
  | .tail => TestMatrix.positive (tSmall (r.tsData u v)) ∧
      TestMatrix.positive (tLarge (r.tsData u v))
  | .unrestricted => TestMatrix.positive (uSmall (r.usData u v) (r.x u)) ∧
      TestMatrix.positive (uLarge (r.usData u v))

theorem matrix_test {r : Entry} (hc : corners r = true) (hw : frame r = true)
    (hs : r.Throughout Matrices) : r.Throughout Forms := by
  intro u hu v hv hx hz hd
  have h := hs u hu v hv hx hz hd
  dsimp only [Forms]
  rw [Matrices] at h
  cases hk : r.kind with
  | bounded =>
    rw [hk] at h
    exact bounded_forms r u v (r.x u) (r.z v) (base_bounded hc hk hu hv) h.1 h.2
  | tail =>
    rw [hk] at h
    rw [frame,hk] at hw
    exact tail_forms hw u v (r.atParam u v) (r.x u) (r.z v) h.1 h.2
  | unrestricted =>
    rw [hk] at h
    rw [frame,hk] at hw
    exact free_forms r u v (r.z v) hx (base_unrestricted hc hk hu hv)
      (pivots hw hu hv) h.1 h.2

end Entry

theorem two_tests {L : List Visit} (shape : L.map Visit.slice = Geometry.strips)
    (hc : ∀ s ∈ L, ∀ r ∈ s.entries, corners r = true)
    (hn : ∀ s ∈ L, ∀ r ∈ s.entries, numerical r = true)
    (he : ∀ s ∈ L, ∀ r ∈ s.entries, extra r = true)
    (hw : ∀ s ∈ L, ∀ r ∈ s.entries, frame r = true)
    (hm : Across L Entry.Matrices) (hs : Across L Entry.Supports) : Application.TileConditions :=
  forms_and_support shape hc hn he
    (fun s ht r hr => Entry.matrix_test (hc s ht r hr) (hw s ht r hr) (hm s ht r hr)) hs

end CQC.Cover.Boxes.Recorded
