import CQC.CeilingGrid
import CQC.TailWeightWhole

/-! The two types of continuous inequality still needed after
the discrete moment, cost and coefficient checks. -/
namespace CQC.Cover.Boxes.Recorded

def extra (r : Entry) : Bool :=
  match r.kind with
  | .bounded => true
  | .tail => TailBound.check r
  | .unrestricted => Limit.check r

noncomputable section
namespace Entry

def Supports (r : Entry) (u v : ℝ) : Prop :=
  let p := r.atParam u v
  let x := r.x u
  let z := r.z v
  match r.kind with
  | .bounded => Disk (boundedPlan p (p 0) 6) x z ∧ Disk (boundedPlan p (2-p 0) 30) z x
  | .tail => Disk (tailTrial p x z) z x
  | .unrestricted => Disk (firstTrial p x z (r.freeAtom u v)) x z ∧ Disk (secondTrial p x z) z x

def Forms (r : Entry) (u v : ℝ) : Prop :=
  let p := r.atParam u v
  let x := r.x u
  let z := r.z v
  match r.kind with
  | .bounded => ((boundedCase p (r.boundedAtom u v)).system x z).Valid
  | .tail => ((tailCase p x z (r.freeAtom u v)).system z).Valid
  | .unrestricted => ((freeCase p x z (r.freeAtom u v)).system x z).Valid

def Throughout (r : Entry) (f : Entry → ℝ → ℝ → Prop) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
    0 < r.x u → r.x u ≤ r.z v → (r.x u)^2+(r.z v)^2 < 1 → f r u v

theorem both {r : Entry} (hc : corners r = true) (hn : numerical r = true)
    (he : extra r = true) (hs : r.Throughout Supports) (hf : r.Throughout Forms) :
    r.ContinuousTests := by
  intro u hu v hv hx hxz hd
  have h := hs u hu v hv hx hxz hd
  have f := hf u hu v hv hx hxz hd
  have hz := hx.trans_le hxz
  have ht : r.z v < 1 := by nlinarith only [hd,sq_nonneg (r.x u),sq_nonneg (r.z v-1)]
  dsimp only [Supports] at h
  dsimp only [Forms] at f
  dsimp only [Last]
  cases hk : r.kind with
  | bounded =>
    rw [hk] at h f
    exact ⟨h.1,h.2,f⟩
  | tail =>
    rw [hk] at h f
    rw [extra,hk] at he
    have ha := TailBound.bound he hc hk hu hv hx.le hz.le ht
    exact ⟨h,by linarith only [ha],f⟩
  | unrestricted =>
    rw [hk] at h f
    rw [extra,hk] at he
    rw [numerical,if_pos hk] at hn
    exact ⟨h.1,h.2,Limit.ceiling he hn hu hv hx.le hz.le ht,f⟩

end Entry

def Across (L : List Visit) (P : Entry → ℝ → ℝ → Prop) :=
  ∀ s ∈ L, ∀ r ∈ s.entries, r.Throughout P

theorem forms_and_support {L : List Visit} (shape : L.map Visit.slice = Geometry.strips)
    (hc : ∀ s ∈ L, ∀ r ∈ s.entries, corners r = true)
    (hn : ∀ s ∈ L, ∀ r ∈ s.entries, numerical r = true)
    (he : ∀ s ∈ L, ∀ r ∈ s.entries, extra r = true)
    (hf : Across L Entry.Forms) (hs : Across L Entry.Supports) : Application.TileConditions :=
  after_moments shape hc hn (fun s h r t =>
    Entry.both (hc s h r t) (hn s h r t) (he s h r t) (hs s h r t) (hf s h r t))

end
end CQC.Cover.Boxes.Recorded
