import CQC.MatrixSpan

/-! In the two rescaled systems, four of the original seven
coordinates remain in the small matrix. For the unrestricted test
the paired cubic terms disappear before the factor x² is removed. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open Layout

variable {i : Fin 7}

theorem omit_feature (hi : i = 2 ∨ i = 5 ∨ i = 6) :
    Absent coord i ∧ coord 3 i = 0 := by
  rcases hi with rfl|rfl|rfl <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩

theorem tail_initial (p : Params) (x z : ℝ) (m : Atom) (hi : i = 2 ∨ i = 5 ∨ i = 6) :
    Silent (tailCase p x z m).A i := by
  obtain ⟨ha,hb⟩ := omit_feature hi
  have hν : (tailTrial p x z).ν = 0 := rfl
  exact ((reverse_quiet _ _ ha hb hν).sub ((Silent.sq ha.first).smul _)).smul _

theorem tail_silent (p : Params) (x z : ℝ) (m : Atom) (hi : i = 2 ∨ i = 5 ∨ i = 6) :
    Silent ((tailCase p x z m).system z).E i := by
  obtain ⟨ha,hb⟩ := omit_feature hi
  exact ((tail_initial _ _ _ _ hi).add (ha.expense hb _ _ _ _)).sub
    ((Silent.reserve ha.first ha.second).smul _)

theorem free_initial (p : Params) (x z : ℝ) (m : Atom) (hi : i = 2 ∨ i = 5 ∨ i = 6) :
    Silent (freeCase p x z m).A i := by
  obtain ⟨ha,hb⟩ := omit_feature hi
  let t := firstTrial p x z m
  let u := secondTrial p x z
  have h₃ : t.P₃ = 2*u.ν := by
    change Vertical.c*p 38 = 2*(Vertical.c*p 38/2)
    ring
  change Silent ((x^2)⁻¹ • (t.initialForm coord x 1 z +
    u.initialForm (Layout.flip coord) 1 x x - t.h • squareForm (coord 1))) i
  rw [cross_match t u x z h₃]
  exact (((forward_quiet t x z ha hb rfl).add
    (reverse_quiet {u with ν := 0} x ha hb rfl)).sub ((Silent.sq ha.second).smul _)).smul _

theorem free_silent (p : Params) (x z : ℝ) (m : Atom) (hi : i = 2 ∨ i = 5 ∨ i = 6) :
    Silent ((freeCase p x z m).system x z).E i := by
  obtain ⟨ha,hb⟩ := omit_feature hi
  exact (((free_initial _ _ _ _ hi).add (ha.expense hb _ _ _ _)).sub
    ((Silent.sq ha.first).smul _)).sub ((Silent.reserve ha.first ha.second).smul _)

theorem free_top (a f g : ℝ) (hi : i = 2 ∨ i = 5 ∨ i = 6) : topRow a f g i = 0 := by
  have h := (omit_feature hi).1
  simp [topRow,h.first,h.second,h.mixed]

theorem inner_refund (z β ξ : ℝ) (hi : i = 2 ∨ i = 5) :
    Silent (refundForm coord z β ξ) i := by
  have h := (omit_feature (i := i) (by rcases hi with hi|hi <;> simp [hi])).1
  exact h.refund (by rcases hi with rfl|rfl <;> rfl) z β ξ

end CQC.Cover.Boxes.Recorded
