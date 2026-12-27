import CQC.CeilingPivot
import CQC.CornerWhole

/-! The auxiliary pivot and its complement must both be positive.
For tail trials, inactive unrestricted atoms cannot contribute to
either of the two deleted columns. -/
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.MomentBlock.Corner Fifth Fixed

def pivotAt (r : Entry) (n : ℕ) : Bool :=
  decide (0 < sample r.params n 3 ∧ sample r.params n 3 < sample r.params n 0)

def inactive (r : Entry) : Bool :=
  decide (∀ i : FreeLabel, (delta i = 0 ∧ delta12 i = 0) ∨
    (D r 0 i = 0 ∧ D r 1 i = 0 ∧ D r 2 i = 0 ∧ D r 3 i = 0))

def frame (r : Entry) : Bool :=
  match r.kind with
  | .bounded => true
  | .tail => inactive r
  | .unrestricted => Mode.four (pivotAt r)

noncomputable section

variable {r : Entry} {u v : ℝ}

theorem no_active (h : inactive r = true) (u v : ℝ) (i : FreeLabel) :
    (r.freeMix u v i).d = 0 ∨ (delta i = 0 ∧ delta12 i = 0) := by
  rw [inactive,decide_eq_true_eq] at h
  rcases h i with hi | ⟨a,b,c,d⟩
  · exact Or.inr hi
  left
  rw [interpolation,a,b,c,d]
  simp [join]

theorem tail_vanish (h : inactive r = true) (u v : ℝ) {i : Fin 7} (hi : i = 2 ∨ i = 5) :
    (r.freeAtom u v).D 1 i = 0 := by
  rcases hi with rfl|rfl
  · rw [column12]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases no_active h u v j with hz|hs
    · rw [hz,zero_mul,zero_mul]
    rw [hs.2,Int.cast_zero,zero_div,mul_zero,zero_mul]
  rw [column]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases no_active h u v j with hz|hs
  · rw [hz,zero_mul,zero_mul]
  rw [hs.1,Int.cast_zero,zero_div,mul_zero,zero_mul]

theorem join_lt {t a b c d : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : a < c) (hb : b < d) :
    join t a b < join t c d := by
  apply sub_pos.mp
  rw [show join t c d - join t a b = join t (c-a) (d-b) by unfold join; ring]
  exact join_pos ht (sub_pos.mpr ha) (sub_pos.mpr hb)

theorem pivots (h : Mode.four (pivotAt r) = true)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    0 < r.atParam u v 3 ∧ r.atParam u v 3 < r.atParam u v 0 := by
  have hi := Mode.each h
  simp only [pivotAt,decide_eq_true_eq] at hi
  refine ⟨positive hu hv _ (fun n hn => (hi n hn).1),?_⟩
  have he (n : ℕ) (hn : n < 4) : sampleReal r.params n 3 < sampleReal r.params n 0 := by
    unfold sampleReal
    exact div_lt_div_of_pos_right (by exact_mod_cast (hi n hn).2) (by norm_num)
  rw [at_param_eq]
  exact join_lt hu (join_lt hv (he 0 (by decide)) (he 1 (by decide)))
    (join_lt hv (he 2 (by decide)) (he 3 (by decide)))

end
end CQC.Cover.Boxes.Recorded
