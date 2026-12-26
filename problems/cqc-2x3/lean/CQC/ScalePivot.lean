import CQC.CoverWeights

/-! Rescaling around a rational pivot. The two endpoint budgets
are exactly the integer checks needed for rounded pivots. -/
noncomputable section
namespace CQC.Cover.Boxes

structure Pivot (d e : ℝ) where
  p : ℝ
  cost : ℝ
  lo : 0 ≤ p
  hi : p < 1
  pos : 0 < cost
  left : cost*(1+p) ≤ 1+e+d
  right : cost*(1-p) ≤ 1+e-d

namespace Pivot

variable {d e : ℝ} (q : Pivot d e)

def factor (u : ℝ) :=
  if u ≤ q.p then q.cost*(1-q.p)/(1-u) else q.cost*(1+q.p)/(1+u)

theorem positive {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) : 0 < q.factor u := by
  have hp := q.pos
  have ha := q.lo
  have hb := sub_pos.mpr q.hi
  have hc := sub_pos.mpr hu1
  unfold factor
  split <;> positivity

theorem bounds {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    q.factor u*(1+u) ≤ 1+e+d ∧ q.factor u*(1-u) ≤ 1+e-d := by
  have hn := sub_pos.mpr hu1
  have hp : 0 < 1+u := by positivity
  unfold factor
  split
  next h =>
    refine ⟨le_trans ?_ q.left,?_⟩
    · rw [div_mul_eq_mul_div,div_le_iff₀ hn]
      linarith only [mul_le_mul_of_nonneg_left h q.pos.le]
    rw [div_mul_cancel₀ _ hn.ne']
    exact q.right
  next h =>
    refine ⟨?_,le_trans ?_ q.right⟩
    · rw [div_mul_cancel₀ _ hp.ne']
      exact q.left
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) q.pos.le]

theorem contains {u a : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (ha : |a+u| ≤ 1) :
    -1-d-e ≤ q.factor u*a ∧ q.factor u*a ≤ 1-d+e := by
  obtain ⟨a₀,a₁⟩ := abs_le.mp ha
  obtain ⟨l,r⟩ := q.bounds hu hu1
  have hq := (q.positive hu hu1).le
  constructor
  · linarith only [l,mul_le_mul_of_nonneg_left a₀ hq]
  linarith only [r,mul_le_mul_of_nonneg_left a₁ hq]

def exactPivot (hd : 0 ≤ d) (hd1 : d < 1) : Pivot d 0 :=
  ⟨d,1,hd,hd1,one_pos,by simp,by simp⟩

end Pivot
end CQC.Cover.Boxes
