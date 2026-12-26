import CQC.CornerWhole
import CQC.TileExact

/-! Precisely the remaining conditions after the affine corner
tests. The first unrestricted moment matrix still contains the
varying atom entry D(1,5). The disk inequalities are unchanged. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.MomentBlock

structure BRest (p : Params) (x z : ℝ) (m : Atom) : Prop where
  first : Disk (boundedPlan p (p 0) 6) x z
  second : Disk (boundedPlan p (2-p 0) 30) z x
  matrices : ((boundedCase p m).system x z).Valid

structure TRest (p : Params) (x z : ℝ) (m : Atom) : Prop where
  second : Disk (tailTrial p x z) z x
  total : tailWeight x z m.θ (p 2) (p 1) + 1 ≤ 200
  mixed : 0 ≤ m.θ
  matrices : ((tailCase p x z m).system z).Valid

structure URest (p : Params) (x z : ℝ) (m : Atom) : Prop where
  first : Disk (firstTrial p x z m) x z
  second : Disk (secondTrial p x z) z x
  moments : (firstMoment p m).Moments
  mixed : 0 ≤ m.θ
  ceiling : Boxes.ceiling x z (m.D 1 2) (p 2) (m.D 1 5) ^ 2 ≤ p 4*p 3
  matrices : ((freeCase p x z m).system x z).Valid

variable {p : Params} {x z : ℝ} {m : Atom}

theorem BBase.finish (b : BBase p) (h : BRest p x z m) : BoundedChecks p x z m :=
  ⟨valid_plan b.forward.1 b.forward.moments rfl h.first,
    valid_plan b.reverse.1 b.reverse.moments rfl h.second,
    b.a,b.f,b.d,b.e,h.matrices⟩

theorem TBase.finish (b : TBase p) (h : TRest p x z m) (hx : 0 < x) :
    TailChecks p x z m := by
  refine ⟨valid_plan b.reverse.1 b.reverse.moments rfl h.second,?_,h.total,h.mixed,
    b.beta,b.localizing,h.matrices⟩
  have hθ := h.mixed
  have hβ := b.beta
  have hc := b.credit
  unfold tailWeight traceLimit
  positivity

theorem UBase.finish (b : UBase p) (h : URest p x z m) : FreeChecks p x z m :=
  ⟨valid_plan (m := firstMoment p m) b.weight h.moments rfl h.first,
    valid_plan b.reverse.1 b.reverse.moments rfl h.second,
    h.mixed,b.beta,b.localizing,h.ceiling,h.matrices⟩

namespace Entry

def Rest (r : Entry) (u v : ℝ) :=
  let p := r.atParam u v
  let x := r.x u
  let z := r.z v
  match r.kind with
  | .bounded => BRest p x z (r.boundedAtom u v)
  | .unrestricted => URest p x z (r.freeAtom u v)
  | .tail => TRest p x z (r.freeAtom u v)

def Needs (r : Entry) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
    0 < r.x u → r.x u ≤ r.z v → (r.x u)^2+(r.z v)^2 < 1 → r.Rest u v

theorem Needs.verified {r : Entry} (h : r.Needs) (hc : corners r = true) : r.Verified := by
  intro u hu v hv hx hz hd
  have hr := h u hu v hv hx hz hd
  dsimp only [Rest] at hr
  dsimp only [AtPoint]
  cases hk : r.kind with
  | bounded =>
    rw [hk] at hr
    exact (base_bounded hc hk hu hv).finish hr
  | tail =>
    rw [hk] at hr
    exact (base_tail hc hk hu hv).finish hr hx
  | unrestricted =>
    rw [hk] at hr
    exact (base_unrestricted hc hk hu hv).finish hr

end Entry

theorem restricted {L : List Visit} (shape : L.map Visit.slice = Geometry.strips)
    (ok : ∀ s ∈ L, ∀ r ∈ s.entries, corners r = true)
    (rest : ∀ s ∈ L, ∀ r ∈ s.entries, r.Needs) : Application.TileConditions :=
  tile_conditions shape (fun s hs r hr => (rest s hs r hr).verified (ok s hs r hr))

end CQC.Cover.Boxes.Recorded
