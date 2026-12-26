import CQC.CornerInteger

/-! A family of unnormalized moment certificates is closed under
a nonzero, nonnegative linear combination. The output height need
not equal one. A common positive scale is removed separately. -/
noncomputable section
namespace CQC.Cover.MomentBlock.Corner
open CQC.Rotation Finset

variable {ι : Type} [Fintype ι]

def aggregate (w : ι → ℝ) (m : ι → Data ℝ) : Data ℝ where
  h := ∑ k, w k*(m k).h
  j i := ∑ k, w k*(m k).j i
  l i := ∑ k, w k*(m k).l i
  U i j := ∑ k, w k*(m k).U i j
  V i j := ∑ k, w k*(m k).V i j

theorem r_sum (w : ι → ℝ) (f : ι → Triple ℝ) (v : Triple ℝ) :
    row (fun i => ∑ k, w k*f k i) v = ∑ k, w k*row (f k) v := by
  simp only [row,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem q_sum (w : ι → ℝ) (M : ι → Three ℝ) (v : Triple ℝ) :
    quadratic (fun i j => ∑ k, w k*M k i j) v = ∑ k, w k*quadratic (M k) v := by
  simp only [quadratic,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (f := fun k i => ∑ j, w k * (M k i j * (v i * v j)))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Raw.aggregate {m : ι → Data ℝ} {w : ι → ℝ}
    (hm : ∀ i, Raw (m i)) (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, 0 < w i) :
    Raw (Corner.aggregate w m) := by
  refine ⟨?_,?_⟩
  · obtain ⟨k,hk⟩ := hp
    exact sum_pos' (fun i _ => mul_nonneg (hw i) (hm i).1.le)
      ⟨k,mem_univ k,mul_pos hk (hm k).1⟩
  intro s hs v a b
  dsimp only [Corner.aggregate]
  rw [q_sum w (fun k => (m k).U),q_sum w (fun k => (m k).V),
      r_sum w (fun k => (m k).j),r_sum w (fun k => (m k).l)]
  simp only [mul_sum,sum_mul,← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  refine (mul_nonneg (hw i) ((hm i).2 s hs v a b)).trans_eq ?_
  ring

end CQC.Cover.MomentBlock.Corner
