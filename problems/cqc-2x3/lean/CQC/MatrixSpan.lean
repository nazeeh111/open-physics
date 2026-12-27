import CQC.MatrixZeros
import CQC.TileRead

/-! Removing the two mixed cubic coordinates from the small
matrix. The possible qubit-square row of the unrestricted trial
is treated by exact cancellation between its two orientations. -/
noncomputable section
namespace CQC.Cover.Boxes
open Recorded

namespace Layout
variable {i : Fin 7} {L : Layout}

structure Missing (L : Layout) (i : Fin 7) : Prop extends Absent L i where
  left : L 2 i = 0
  right : L 3 i = 0

theorem Missing.flip (h : Missing L i) : Missing (Layout.flip L) i :=
  ⟨h.toAbsent.flip,h.right,h.left⟩

theorem Missing.scale (h : Missing L i) (a b : ℝ) : Missing (Layout.scale L a b) i :=
  ⟨h.toAbsent.scale a b,by simp [Layout.scale,h.left],by simp [Layout.scale,h.right]⟩

theorem Missing.initial (h : Missing L i) (t : Plan) (a b z : ℝ) :
    Silent (t.initialForm L a b z) i := by
  have f := h.scale a b
  unfold Plan.initialForm
  apply Silent.sub
  · apply Silent.add
    · exact ((Silent.sq f.second).smul _).sub
        ((((Silent.sq f.second).smul _).add ((Silent.cross f.second f.right).smul _)).smul _)
    exact (((Silent.sq f.first).smul _).add ((Silent.cross f.first f.left).smul _)).add
      ((Silent.sq f.left).smul _)
  exact ((h.toAbsent.lift _).add ((h.toAbsent.odd _ _ _).smul _)).smul _

theorem Missing.cost (h : Missing L i) (x z a : ℝ) :
    Silent (a • spentForm L x z) i :=
  (Silent.spent (L := L) x z h.first h.mixed).smul _

theorem Missing.base (i : Fin 7) (he : i = 5 ∨ i = 6) : Missing coord i := by
  rcases he with rfl|rfl <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩

end Layout

theorem Bounded.inactive (r : Bounded) (x z : ℝ) {i : Fin 7} (he : i = 5 ∨ i = 6) :
    Silent (r.system x z).E i := by
  have h := Layout.Missing.base i he
  have g := h.flip
  exact (((h.initial r.t 1 1 z).add (g.initial r.u 1 1 x)).sub
    ((Silent.reserve h.first h.second).smul _)).sub
    (((((Silent.band (L := coord) x h.first h.left).smul _).add
      ((Silent.band (L := Layout.flip coord) z g.first g.left).smul _)).add
      (h.cost x z r.d)).add (g.cost z x r.e))

namespace Recorded

theorem forward_quiet (t : Plan) (x z : ℝ) {i : Fin 7} (h : Layout.Absent coord i)
    (h₃ : coord 3 i = 0) (h₄ : t.P₄ = 0) :
    Silent (({t with P₃ := 0}).initialForm coord x 1 z) i := by
  have f := h.scale x 1
  have k : Layout.scale coord x 1 3 i = 0 := by simp [Layout.scale,h₃]
  dsimp only [Plan.initialForm]
  rw [h₄,zero_smul,zero_smul,add_zero,add_zero]
  exact (((Silent.sq f.second).smul _).sub
    ((((Silent.sq f.second).smul _).add ((Silent.cross f.second k).smul _)).smul _)).add
    ((Silent.sq f.first).smul _) |>.sub
    (((h.lift _).add ((h.odd _ _ _).smul _)).smul _)

theorem reverse_quiet (t : Plan) (x : ℝ) {i : Fin 7} (h : Layout.Absent coord i)
    (h₃ : coord 3 i = 0) (hν : t.ν = 0) :
    Silent (t.initialForm (Layout.flip coord) 1 x x) i := by
  have g := h.flip
  have f := g.scale 1 x
  have k : Layout.scale (Layout.flip coord) 1 x 2 i = 0 := by
    simp only [Layout.scale,Pi.smul_apply]
    change _ • coord 3 i = 0
    rw [h₃,smul_zero]
  dsimp only [Plan.initialForm]
  rw [hν,zero_smul,add_zero]
  exact ((((Silent.sq f.second).smul _).sub (((Silent.sq f.second).smul _).smul _)).add
    ((((Silent.sq f.first).smul _).add ((Silent.cross f.first k).smul _)).add
      ((Silent.sq k).smul _))).sub
    (((g.lift _).add ((g.odd _ _ _).smul _)).smul _)

theorem cross_match (t u : Plan) (x z : ℝ) (h : t.P₃ = 2*u.ν) :
    t.initialForm coord x 1 z + u.initialForm (Layout.flip coord) 1 x x =
      ({t with P₃ := 0}).initialForm coord x 1 z +
      ({u with ν := 0}).initialForm (Layout.flip coord) 1 x x := by
  have ha : Layout.scale (Layout.flip coord) 1 x 1 = Layout.scale coord x 1 0 := by
    change ((1:ℝ)^0*x^1) • coord 0 = (x^1*(1:ℝ)^0) • coord 0
    simp
  have hb : Layout.scale (Layout.flip coord) 1 x 3 = Layout.scale coord x 1 2 := by
    change ((1:ℝ)^0*x^2) • coord 2 = (x^2*(1:ℝ)^0) • coord 2
    simp
  dsimp only [Plan.initialForm]
  rw [ha,hb,h]
  module

end Recorded
end CQC.Cover.Boxes
