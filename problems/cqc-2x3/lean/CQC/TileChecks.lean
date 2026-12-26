import CQC.TileRead

/-! Sufficient tests on the interpolated real coefficients. These
retain the inequalities and remove the cost and scaling identities. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded

structure TailChecks (p : Params) (x z : ℝ) (m : Atom) : Prop where
  reverse : (tailTrial p x z).Valid z x
  weight : 0 ≤ tailWeight x z m.θ (p 2) (p 1)
  total : tailWeight x z m.θ (p 2) (p 1) + 1 ≤ 200
  mixed : 0 ≤ m.θ
  beta : 0 ≤ p 2
  localizing : 0 ≤ p 3
  tests : ((tailCase p x z m).system z).Valid

theorem TailChecks.valid {p : Params} {x z : ℝ} {m : Atom}
    (h : TailChecks p x z m) (hx : 0 < x) : (tailCase p x z m).Valid x z := by
  exact ⟨h.reverse,h.weight,h.total,h.mixed,h.beta,h.localizing,
    tail_budget x z m.θ (p 2) (p 1),unscale (sq_pos_of_pos hx).ne' _,
    reverse_read hx _ z,h.tests⟩

structure FreeChecks (p : Params) (x z : ℝ) (m : Atom) : Prop where
  forward : (firstTrial p x z m).Valid x z
  reverse : (secondTrial p x z).Valid z x
  mixed : 0 ≤ m.θ
  beta : 0 ≤ p 6
  localizing : 0 ≤ p 7
  ceiling : Boxes.ceiling x z (m.D 1 2) (p 2) (m.D 1 5) ^ 2 ≤ p 4*p 3
  tests : ((freeCase p x z m).system x z).Valid

theorem FreeChecks.valid {p : Params} {x z : ℝ} {m : Atom}
    (h : FreeChecks p x z m) (hx : 0 < x) : (freeCase p x z m).Valid x z := by
  refine ⟨h.forward,h.reverse,?_,h.mixed,h.beta,h.localizing,
    free_budget hx z (p 0) m.θ (p 6),h.ceiling,
    unscale_offset (sq_pos_of_pos hx).ne' _ _,first_read hx p z m,reverse_read hx _ z,h.tests⟩
  change p 0 + (2-p 0) = 2
  ring

structure BoundedChecks (p : Params) (x z : ℝ) (m : Atom) : Prop where
  forward : (boundedPlan p (p 0) 6).Valid x z
  reverse : (boundedPlan p (2-p 0) 30).Valid z x
  a : 0 ≤ p 2
  f : 0 ≤ p 3
  d : 0 ≤ p 4
  e : 0 ≤ p 5
  tests : ((boundedCase p m).system x z).Valid

theorem BoundedChecks.valid {p : Params} {x z : ℝ} {m : Atom}
    (h : BoundedChecks p x z m) : (boundedCase p m).Valid x z :=
  bounded_valid p m x z h.forward h.reverse h.a h.f h.d h.e h.tests

end CQC.Cover.Boxes.Recorded
