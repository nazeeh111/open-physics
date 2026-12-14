import Cloning.FaceOptimal

/-! # A largest-root formula with only positivity hypotheses on the weights -/
namespace Cloning.Game.Triangle
noncomputable section

def facePoly (u v w t : ℝ) :=
 (t-u)*(t-v)*(t-w) - (u*v*(t-w) + u*w*(t-v) + v*w*(t-u))/4 - u*v*w/8

variable {u v w : ℝ}

private theorem at_left (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    facePoly u v w (max (max u v) w) < 0 := by
  let m := max (max u v) w
  have a : u ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have b : v ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have c : w ≤ m := le_max_right _ _
  have z : (m-u)*(m-v)*(m-w) = 0 := by
    rcases max_choice (max u v) w with e|e
    · rcases max_choice u v with h|h <;> simp [m,e,h]
    · simp [m,e]
  change facePoly u v w m < 0
  unfold facePoly
  rw [z]
  have k : 0 < u*v*w := by positivity
  linarith only [k,mul_nonneg (mul_pos hu hv).le (sub_nonneg.mpr c),
    mul_nonneg (mul_pos hu hw).le (sub_nonneg.mpr b),
    mul_nonneg (mul_pos hv hw).le (sub_nonneg.mpr a)]

private theorem at_right (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    {t : ℝ} (a : u ≤ t-u) (b : v ≤ t-v) (c : w ≤ t-w) :
    0 ≤ facePoly u v w t := by
  have p := mul_le_mul a b hv.le (hu.le.trans a)
  have q := mul_le_mul a c hw.le (hu.le.trans a)
  have r := mul_le_mul b c hw.le (hv.le.trans b)
  have g := mul_le_mul_of_nonneg_right p (hw.le.trans c)
  unfold facePoly
  linarith only [g, mul_le_mul_of_nonneg_right q (hv.le.trans b),
    mul_le_mul_of_nonneg_right r (hu.le.trans a),
    mul_le_mul_of_nonneg_left c (mul_pos hu hv).le,mul_pos (mul_pos hu hv) hw]

theorem faceRoot (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    ∃ t, max (max u v) w < t ∧ facePoly u v w t = 0 := by
  have cont : Continuous (facePoly u v w) := by
    unfold facePoly
    fun_prop
  have l := at_left hu hv hw
  have h : max (max u v) w ≤ 2*(u+v+w) :=
    max_le (max_le (by linarith) (by linarith)) (by linarith)
  have k : 0 ≤ facePoly u v w (2*(u+v+w)) :=
    at_right hu hv hw (by linarith) (by linarith) (by linarith)
  obtain ⟨x,⟨e,_⟩,j⟩ := intermediate_value_Icc h cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨l.le,k⟩)
  refine ⟨x,lt_of_le_of_ne e ?_,j⟩
  intro f
  rw [f,j] at l
  exact lt_irrefl _ l

theorem rootValue (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    {t : ℝ} (ht : max (max u v) w < t) (h : facePoly u v w t = 0) :
    IsGreatest (weightedPay u v w '' channelVectorScores) t := by
  obtain ⟨ab,c⟩ := max_lt_iff.mp ht
  obtain ⟨a,b⟩ := max_lt_iff.mp ab
  unfold facePoly at h
  refine determinantValue hu hv hw a b c ?_ (by linarith only [h])
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr c).le
  linarith only [h,mul_pos (mul_pos hu hv) hw,
    mul_pos (mul_pos hu hw) (sub_pos.mpr b),mul_pos (mul_pos hv hw) (sub_pos.mpr a)]

/-- For any three positive weights the largest real root exists and is
the attained maximum over the four conditional scores of channel strategies. -/
theorem weightedFace (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    ∃ t, IsGreatest {s : ℝ | facePoly u v w s = 0} t ∧
      IsGreatest (weightedPay u v w '' channelVectorScores) t := by
  obtain ⟨t,ht,h⟩ := faceRoot hu hv hw
  have v1 := rootValue hu hv hw ht h
  refine ⟨t,⟨h,?_⟩,v1⟩
  intro s hs
  by_contra! lt
  exact not_le_of_gt lt (v1.2 (rootValue hu hv hw (ht.trans lt) hs).1)

end
end Cloning.Game.Triangle
