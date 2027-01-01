import CQC.ActiveMatrix

/-! The rounded products, including all tie and shortcut cases, commute.
The bounded catalogue and its exchanged copy use only ten upper entries
on the N side and nineteen on the D side. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments.Triangle
open CQC.Cover.Grid Scaling Fixed
set_option maxHeartbeats 80000000
set_option maxRecDepth 131072

theorem raw_comm (p q : Quad) : p.raw q = q.raw p := by
  simp only [Quad.raw,Quad.mk.injEq]
  split_ands <;> ring

theorem error_comm (p q : J) : p.error q = q.error p := by
  unfold J.error J.loss
  ring

theorem mult_comm (p q : J) : p*q = q*p := by
  change J.mk ((p.poly.raw q.poly).map nearest) (I.sym (up (p.error q))) =
    J.mk ((q.poly.raw p.poly).map nearest) (I.sym (up (q.error p)))
  rw [raw_comm, error_comm]

theorem times_comm (p q : J) : p.times q = q.times p := by
  unfold J.times
  by_cases h : p = 0 ∨ q = 0
  · rw [if_pos h, if_pos (Or.symm h)]
  have g : ¬ (q = 0 ∨ p = 0) := fun e => h e.symm
  rw [if_neg h, if_neg g, mult_comm]
  by_cases hp : p = J.integer 1
  · rw [if_pos hp]
    by_cases hq : q = J.integer 1
    · rw [if_pos hq]
      exact hq.trans hp.symm
    · simp only [if_neg hq, if_pos hp]
  · simp only [if_neg hp]

/-- We query the upper triangle only. -/
noncomputable def used (d : Bool) (i j : Fin 7) : Bool :=
  if d then i.val < 2 || j.val < 5
  else (i == j && i.val < 5) ||
    (i.val < 2 && (j.val < 2 || j.val == i.val + 2 || j.val == 4))

theorem tables (t : BoundedLabel) :
    ∀ (d : Bool) (i j : Fin 7),
      matrixB t d i j = matrixB t d j i ∧
      (i ≤ j → used d i j = false → ∀ f : Bool,
        matrixB t d (swap f i) (swap f j) = 0) := by
  cases t <;> decide +kernel

theorem counts :
    (Finset.univ.filter (fun x : Fin 7 × Fin 7 => x.1 ≤ x.2 ∧ used false x.1 x.2)).card = 10 ∧
    (Finset.univ.filter (fun x : Fin 7 × Fin 7 => x.1 ≤ x.2 ∧ used true x.1 x.2)).card = 19 := by
  decide +kernel

end CQC.Cover.Boxes.Recorded.Concrete.Fragments.Triangle
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Triangle.times_comm
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Triangle.tables
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Triangle.counts
