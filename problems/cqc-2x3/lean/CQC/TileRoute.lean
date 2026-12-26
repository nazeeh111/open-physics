import CQC.TileEntry
import CQC.TileIndex
import CQC.TileTarget

/-! Four prescribed vertex weights on every rectangle. It suffices
to check the scalar comparison after mixing the atoms with these
very weights. An equality of lists identifies the resulting cover
with the previously checked lists of geometric slices. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open Fixed

structure Visit where
  low : ℕ
  high : ℕ
  edge : ℕ
  entries : List Entry

def Visit.slice (s : Visit) : Geometry.Slice :=
  ⟨s.low,s.high,s.edge,s.entries.map Entry.region⟩

namespace Entry

def boundedMix (r : Entry) (u v : ℝ) (i : BoundedLabel × Bool) :=
  scalar r.bank (2*(indexBounded i.1).val+(if i.2 then 0 else 1)) u v

def freeMix (r : Entry) (u v : ℝ) (i : FreeLabel) :=
  triple r.bank (indexFree i).val u v

def boundedAtom (r : Entry) (u v : ℝ) : Atom :=
  boundedSum BoundedLabel.atom (r.boundedMix u v) (r.x u) (r.z v)

def freeAtom (r : Entry) (u v : ℝ) : Atom :=
  freeSum FreeLabel.atom (r.freeMix u v) (r.z v)

def TestAt (r : Entry) (u v : ℝ) : Prop :=
  match r.kind with
  | .bounded => ∃ p : Bounded, p.Valid (r.x u) (r.z v) ∧
      p.N = (r.boundedAtom u v).N ∧ p.D = (r.boundedAtom u v).D
  | .unrestricted => ∃ p : FreePlan, p.Valid (r.x u) (r.z v) ∧ p.atom = r.freeAtom u v
  | .tail => ∃ p : TailPlan, p.Valid (r.x u) (r.z v) ∧ p.atom = r.freeAtom u v

def Tested (r : Entry) := ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
  0 < r.x u → r.x u ≤ r.z v → (r.x u)^2+(r.z v)^2 < 1 → r.TestAt u v

theorem TestAt.localize {r : Entry} {u v : ℝ} (h : r.TestAt u v)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Local BoundedLabel.atom FreeLabel.atom (r.x u) (r.z v) := by
  rw [TestAt] at h
  cases he : r.kind with
  | bounded =>
    rw [he] at h
    obtain ⟨p,ht,hn,hd⟩ := h
    exact .bounded p (r.boundedMix u v) ht (fun i => scalar_ok _ _ hu hv) hn hd
  | unrestricted =>
    rw [he] at h
    obtain ⟨p,ht,ha⟩ := h
    have hf : r.kind ≠ .bounded := by rw [he]; decide
    exact .unrestricted p (r.freeMix u v) ht (fun i => r.weight hf (indexFree i) hu hv) ha
  | tail =>
    rw [he] at h
    obtain ⟨p,ht,ha⟩ := h
    have hf : r.kind ≠ .bounded := by rw [he]; decide
    exact .tail p (r.freeMix u v) ht (fun i => r.weight hf (indexFree i) hu hv) ha

theorem Tested.holds {r : Entry} (h : r.Tested) :
    Geometry.Holds (fun x z => 0 < x → x ≤ z → x^2+z^2 < 1 →
      Local BoundedLabel.atom FreeLabel.atom x z) r.region :=
  r.transfer _ (fun u hu v hv hx hz hd => (h u hu v hv hx hz hd).localize hu hv)

end Entry

theorem tiles {L : List Visit} (shape : L.map Visit.slice = Geometry.strips)
    (tests : ∀ s ∈ L, ∀ r ∈ s.entries, r.Tested) : Application.TileConditions := by
  unfold Application.TileConditions TileTests
  rw [← shape]
  intro s hs
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact (tests u hu r hr).holds

end CQC.Cover.Boxes.Recorded
