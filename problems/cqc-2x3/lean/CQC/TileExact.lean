import CQC.TileRoute
import CQC.TileChecks

/-! A reduction to named scalar inequalities for the prescribed
trial data of each rectangle. No witness search over trial plans
occurs in this formulation. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.Application

namespace Entry

def AtPoint (r : Entry) (u v : ℝ) : Prop :=
  let p := r.atParam u v
  let x := r.x u
  let z := r.z v
  match r.kind with
  | .bounded => BoundedChecks p x z (r.boundedAtom u v)
  | .unrestricted => FreeChecks p x z (r.freeAtom u v)
  | .tail => TailChecks p x z (r.freeAtom u v)

def Pass (r : Entry) (u v : ℝ) :=
  0 < r.x u → r.x u ≤ r.z v → (r.x u)^2+(r.z v)^2 < 1 → r.AtPoint u v

def Verified (r : Entry) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, r.Pass u v

theorem AtPoint.test {r : Entry} {u v : ℝ} (h : r.AtPoint u v)
    (hx : 0 < r.x u) : r.TestAt u v := by
  dsimp only [AtPoint] at h
  rw [TestAt]
  cases he : r.kind with
  | bounded =>
    rw [he] at h
    exact ⟨_,BoundedChecks.valid h,rfl,rfl⟩
  | unrestricted =>
    rw [he] at h
    exact ⟨_,FreeChecks.valid h hx,rfl⟩
  | tail =>
    rw [he] at h
    exact ⟨_,TailChecks.valid h hx,rfl⟩

theorem Verified.tested {r : Entry} (h : r.Verified) : r.Tested :=
  fun u hu v hv hx hz hd => (h u hu v hv hx hz hd).test hx

end Entry

theorem tile_conditions {L : List Visit} (shape : L.map Visit.slice = Geometry.strips)
    (tests : ∀ s ∈ L, ∀ r ∈ s.entries, r.Verified) : TileConditions :=
  tiles shape (fun s hs r hr => (tests s hs r hr).tested)

end CQC.Cover.Boxes.Recorded
