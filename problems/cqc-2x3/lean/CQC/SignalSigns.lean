import CQC.TwoSignals

/-! Signed Bloch coordinates. We compare the two choices of relative
sign on pure qubit signals. The third coordinate can be zero. -/
noncomputable section
namespace CQC.TwoSignals
set_option maxHeartbeats 3600000

def overlap (a b c d y z : ℝ) : ℝ := (1+a*c+b*d+y*z)/2

theorem bounds {a b c d y z : ℝ}
    (hu : a^2+b^2+y^2 = 1) (hv : c^2+d^2+z^2 = 1) :
    0 ≤ overlap a b c d y z ∧ overlap a b c d y z ≤ 1 := by
  unfold overlap
  constructor
  · linarith only [hu,hv,sq_nonneg (a+c),sq_nonneg (b+d),sq_nonneg (y+z)]
  · linarith only [hu,hv,sq_nonneg (a-c),sq_nonneg (b-d),sq_nonneg (y-z)]

theorem contrast {a b c d y z p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : a^2+b^2+y^2 = 1) (hv : c^2+d^2+z^2 = 1) :
    constant*p*(1-p)*(y*z) ≤
      information p (overlap a b c d y (-z)) - information p (overlap a b c d y z) := by
  have hn : c^2+d^2+(-z)^2 = 1 := by simpa only [neg_sq] using hv
  have k : overlap a b c d y z - overlap a b c d y (-z) = y*z := by
    unfold overlap
    ring
  have h := separation hp hp' (bounds hu hn).1
    (sub_nonneg.mp (k.symm ▸ mul_nonneg hy hz)) (bounds hu hv).2
  rw [k] at h
  exact h

theorem sign_order {a b c d y z p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : a^2+b^2+y^2 = 1) (hv : c^2+d^2+z^2 = 1) :
    information p (overlap a b c d y z) ≤ information p (overlap a b c d y (-z)) := by
  have e := contrast hp hp' hy hz hu hv
  apply sub_nonneg.mp
  refine le_trans ?_ e
  have h := sub_pos.mpr hp'
  unfold constant
  positivity

/-- For every small q the two signals with opposite first coordinates
realize the two squared overlaps zero and q. The same visible coordinates
serve in both experiments. -/
theorem realize {q : ℝ} (hq : 0 < q) (hr : q < 1) :
    ∃ a y : ℝ, 0 < y ∧ a^2+0^2+y^2 = 1 ∧ (-a)^2+0^2+y^2 = 1 ∧
      overlap a 0 (-a) 0 y (-y) = 0 ∧ overlap a 0 (-a) 0 y y = q ∧ y*y = q := by
  have h := Real.sq_sqrt hq.le
  have k := Real.sq_sqrt (sub_nonneg.mpr hr.le)
  refine ⟨Real.sqrt (1-q),Real.sqrt q,Real.sqrt_pos.mpr hq,?_⟩
  unfold overlap
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith only [h,k]

theorem best_for_signs {K : ℝ}
    (claim : ∀ a b c d y z p : ℝ, 0 < p → p < 1 → 0 ≤ y → 0 ≤ z →
      a^2+b^2+y^2 = 1 → c^2+d^2+z^2 = 1 →
      K*p*(1-p)*(y*z) ≤ information p (overlap a b c d y (-z)) -
        information p (overlap a b c d y z)) :
    K ≤ constant := by
  by_contra! ht
  have k := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold constant at ht
  rw [div_lt_iff₀ (by positivity)] at ht
  obtain ⟨q,hq,hr,hd⟩ := upper_near_zero
    (show 2/3 < K*Real.log 2/2 by linarith only [ht])
  obtain ⟨a,y,hy,h₁,h₂,h₃,h₄,h₅⟩ := realize hq hr
  have e := claim a 0 (-a) 0 y y (1/2) (by norm_num) (by norm_num) hy.le hy.le h₁ h₂
  rw [h₃,h₄,h₅,difference,le_div_iff₀ (by positivity : (0:ℝ) < 2*Real.log 2)] at e
  norm_num [show change 0 1 0 = 0 by simp [change]] at e
  linarith only [hd,e]

end CQC.TwoSignals
#print axioms CQC.TwoSignals.bounds
#print axioms CQC.TwoSignals.contrast
#print axioms CQC.TwoSignals.sign_order
#print axioms CQC.TwoSignals.realize
#print axioms CQC.TwoSignals.best_for_signs
