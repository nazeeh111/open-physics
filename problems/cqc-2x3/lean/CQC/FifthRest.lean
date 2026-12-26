import CQC.FifthNormalize
import CQC.CornerResidual

/-! With the original interpolation fixed, two rows of six
coefficients suffice for the remaining nonlinear moment tests.
The conditions below retain the disk and main form inequalities. -/
namespace CQC.Cover.Boxes.Recorded
open Fifth

def numerical (r : Entry) : Bool :=
  if r.kind = .unrestricted then twoRows r else true

noncomputable section

structure TailPoint (p : Params) (x z : ℝ) (m : Atom) : Prop where
  second : Disk (tailTrial p x z) z x
  total : tailWeight x z m.θ (p 2) (p 1) + 1 ≤ 200
  matrices : ((tailCase p x z m).system z).Valid

structure FreePoint (p : Params) (x z : ℝ) (m : Atom) : Prop where
  first : Disk (firstTrial p x z m) x z
  second : Disk (secondTrial p x z) z x
  ceiling : Boxes.ceiling x z (m.D 1 2) (p 2) (m.D 1 5) ^ 2 ≤ p 4*p 3
  matrices : ((freeCase p x z m).system x z).Valid

namespace Entry

def Last (r : Entry) (u v : ℝ) : Prop :=
  let p := r.atParam u v
  let x := r.x u
  let z := r.z v
  match r.kind with
  | .bounded => BRest p x z (r.boundedAtom u v)
  | .unrestricted => FreePoint p x z (r.freeAtom u v)
  | .tail => TailPoint p x z (r.freeAtom u v)

def ContinuousTests (r : Entry) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
    0 < r.x u → r.x u ≤ r.z v → (r.x u)^2+(r.z v)^2 < 1 → r.Last u v

theorem ContinuousTests.needs {r : Entry} (h : r.ContinuousTests)
    (hc : numerical r = true) : r.Needs := by
  intro u hu v hv hx hxz hd
  have hr := h u hu v hv hx hxz hd
  dsimp only [Last] at hr
  dsimp only [Rest]
  cases hk : r.kind with
  | bounded =>
    rw [hk] at hr
    exact hr
  | tail =>
    rw [hk] at hr
    have hne : r.kind ≠ .bounded := by rw [hk]; decide
    exact ⟨hr.second,hr.total,Fifth.mixed hne hu hv,hr.matrices⟩
  | unrestricted =>
    rw [hk] at hr
    rw [numerical,if_pos hk] at hc
    have hne : r.kind ≠ .bounded := by rw [hk]; decide
    have hz := hx.trans_le hxz
    have ht : r.z v < 1 := by nlinarith only [hd,sq_nonneg (r.x u),sq_nonneg (r.z v-1)]
    exact ⟨hr.first,hr.second,(first_moment hc hu hv hz.le ht).moments,
      Fifth.mixed hne hu hv,hr.ceiling,hr.matrices⟩

end Entry

theorem after_moments {L : List Visit} (shape : L.map Visit.slice = Geometry.strips)
    (hc : ∀ s ∈ L, ∀ r ∈ s.entries, corners r = true)
    (hn : ∀ s ∈ L, ∀ r ∈ s.entries, numerical r = true)
    (hr : ∀ s ∈ L, ∀ r ∈ s.entries, r.ContinuousTests) : Application.TileConditions :=
  restricted shape hc (fun s hs r ht => (hr s hs r ht).needs (hn s hs r ht))

end
end CQC.Cover.Boxes.Recorded
