import CQC.GlobalRelease
import CQC.NextRow
import CQC.RowIntervals

/-! Translate the coordinates of three archived records into rational
intervals of the absolute means. No continuity argument is needed here.
The theorem for a verified row already includes its full boundary. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Two rectangles meeting at z = 3/8 and a separate one at z = 1/4.
The two coordinates are nonnegative by definition. -/
def Region (x z : ℝ) : Prop :=
  (x ≤ 1/100 ∧ z ∈ Set.Icc (59/160) (3/8)) ∨
  (x ≤ 1/25 ∧ z ∈ Set.Icc (3/8) (2/5)) ∨
  (x ≤ 1/50 ∧ z ∈ Set.Icc (1/4) (21/80))

theorem select_row (checked : Segment 1272 1274)
    {Q R : Setting} {M : Mat AB}
    (h : Region (smallMean Q R M) (largeMean Q R M)) :
    ∃ i : Address, row i = true ∧ (Index.entry i).Covers Q R M := by
  have hx := (mean_order Q R M).1
  rcases h with ⟨x,z⟩ | ⟨x,z⟩ | ⟨x,z⟩
  · refine ⟨1272, checked 1272 (by decide) (by decide), ?_⟩
    change smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 1000000) ∧
      largeMean Q R M ∈ Set.Icc (Geometry.coord 36875000) (Geometry.coord 37500000)
    rw [show Geometry.coord 0 = 0 by norm_num [Geometry.coord],
        show Geometry.coord 1000000 = 1/100 by norm_num [Geometry.coord],
        show Geometry.coord 36875000 = 59/160 by norm_num [Geometry.coord],
        show Geometry.coord 37500000 = 3/8 by norm_num [Geometry.coord]]
    exact ⟨⟨hx,x⟩,z⟩
  · refine ⟨1282, Next.row_ok, ?_⟩
    change smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 4000000) ∧
      largeMean Q R M ∈ Set.Icc (Geometry.coord 37500000) (Geometry.coord 40000000)
    rw [show Geometry.coord 0 = 0 by norm_num [Geometry.coord],
        show Geometry.coord 4000000 = 1/25 by norm_num [Geometry.coord],
        show Geometry.coord 37500000 = 3/8 by norm_num [Geometry.coord],
        show Geometry.coord 40000000 = 2/5 by norm_num [Geometry.coord]]
    exact ⟨⟨hx,x⟩,z⟩
  · refine ⟨1273, checked 1273 (by decide) (by decide), ?_⟩
    change smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 2000000) ∧
      largeMean Q R M ∈ Set.Icc (Geometry.coord 25000000) (Geometry.coord 26250000)
    rw [show Geometry.coord 0 = 0 by norm_num [Geometry.coord],
        show Geometry.coord 2000000 = 1/50 by norm_num [Geometry.coord],
        show Geometry.coord 25000000 = 1/4 by norm_num [Geometry.coord],
        show Geometry.coord 26250000 = 21/80 by norm_num [Geometry.coord]]
    exact ⟨⟨hx,x⟩,z⟩

theorem outside_three (checked : Segment 1272 1274) :
    passed = true ↔
      ∀ i : Address, i ≠ 1272 → i ≠ 1273 → i ≠ 1282 → row i = true := by
  rw [all_rows]
  refine ⟨fun h i _ _ _ => h i, fun h i => ?_⟩
  by_cases a : i = 1272
  · exact a.symm ▸ checked 1272 (by decide) (by decide)
  by_cases b : i = 1273
  · exact b.symm ▸ checked 1273 (by decide) (by decide)
  by_cases c : i = 1282
  · subst i
    exact Next.row_ok
  exact h i a b c

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.select_row
#print axioms CQC.Cover.Boxes.Recorded.Concrete.outside_three
