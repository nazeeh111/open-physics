import CQC.RigidBudget

/-! The two choices of equality state and the elementary bounds on
their errors. Analytic input includes the trace estimates constructing
those states. No square root is taken at a negative argument. -/
noncomputable section
namespace CQC.Cover.Rigidity
set_option maxHeartbeats 1800000

/-- Parameters used by the trace estimates. The two errors are
upper bounds on the full trace norm, without a factor of one half. -/
structure Approximation (D b w d v j : ℝ) : Prop where
  bounded : D ≤ 2
  product : D ≤ 3*j + 2*(b+d)
  record : ∀ ε : ℝ, 0 < ε → D ≤ 3*j + w + d + 4*Real.sqrt 3*v/ε + ε

theorem root_three : Real.sqrt 3 ≤ 7/4 := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]

variable {D b w d v j t : ℝ}

theorem choose_small (h : Approximation D b w d v j) (ht : 0 < t)
    (hv0 : 0 ≤ v) (hv : v ≤ 3*t^2) (hd : d ≤ 2*t^2)
    (hj : 3*j ≤ 195*t) (hw : w*b ≤ 7*t^2) :
    D ≤ 220*t := by
  by_cases ht1 : 1 ≤ t
  · linarith only [ht1,h.bounded]
  have t2 : t^2 ≤ t := by nlinarith only [ht1,ht]
  by_cases hb : b ≤ t
  · linarith only [hb,h.product,hd,hj,t2,ht]
  have wb : w ≤ 7*t := by
    have e := mul_le_mul_of_nonneg_left ((lt_of_not_ge hb).le) ht.le
    apply le_of_mul_le_mul_right _ (lt_trans ht (lt_of_not_ge hb))
    linarith only [hw,e]
  have hq : 4*Real.sqrt 3*v/(5*t) ≤ 21/5*t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hv,mul_le_mul_of_nonneg_right root_three hv0]
  linarith only [h.record (5*t) (by positivity), wb, hq, hd, t2, hj, ht]

theorem choose_outer (h : Approximation D b w d v j) (ht : 0 < t)
    (hv0 : 0 ≤ v) (hv : v ≤ 18*t^2) (hd : d ≤ 10*t^2)
    (hj : 3*j ≤ 22*t^2) (hw : w*b ≤ 18*t^2) :
    D ≤ 32*t := by
  by_cases ht1 : 1/16 ≤ t
  · linarith only [ht1,h.bounded]
  have t2 : t^2 ≤ t/16 := by nlinarith only [ht1,ht]
  by_cases hb : b ≤ 3*t
  · linarith only [hb,h.product,hd,hj,t2,ht]
  have wb : w ≤ 6*t := by
    have e := mul_le_mul_of_nonneg_left ((lt_of_not_ge hb).le) ht.le
    apply le_of_mul_le_mul_right _ (lt_trans (by positivity : 0 < 3*t) (lt_of_not_ge hb))
    linarith only [hw,e]
  have hq : 4*Real.sqrt 3*v/(11*t) ≤ 12*t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hv,mul_le_mul_of_nonneg_right root_three hv0,sq_nonneg t]
  linarith only [h.record (11*t) (by positivity),wb,hq,hd,t2,hj,ht]

/-- Convert the fourth powers to the global estimate in bits.
Here g₂ is the gap in bits and r the crossed variance sum. -/
theorem convert_outer {g₂ r : ℝ} (hg : 0 ≤ g₂) (hr : r ≤ 10^14*(Real.log 2*g₂))
    (ht : t^4 = Real.log 2*g₂+r)
    (hD : 0 ≤ D) (h : D ≤ 32*t) (hlog : Real.log 2 ≤ 7/10) :
    D^4 ≤ 100000^4*g₂ := by
  have e := pow_le_pow_left₀ hD h 4
  rw [mul_pow,ht] at e
  linarith only [e,hr,mul_le_mul_of_nonneg_right hlog hg,hg]

theorem convert_small {g₂ r : ℝ} (hg : 0 ≤ g₂) (hr : r ≤ 4000*(Real.log 2*g₂))
    (ht : t^4 = Real.log 2*g₂+r) (hD : 0 ≤ D)
    (h : D ≤ 220*t) (hlog : Real.log 2 ≤ 1) :
    D^4 ≤ 2000^4*g₂ := by
  have e := pow_le_pow_left₀ hD h 4
  rw [mul_pow,ht] at e
  linarith only [e,hr,mul_le_mul_of_nonneg_right hlog hg,hg]

theorem sharp_distance {u : ℝ} (hu : u ≤ 1) (h : 2*u/3 ≤ D+D^2)
    (hd : 0 ≤ D) : u/3 ≤ D := by
  by_cases e : D ≤ 1
  · nlinarith only [h, mul_le_mul_of_nonneg_left e hd]
  linarith only [e,hu]

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.root_three
#print axioms CQC.Cover.Rigidity.choose_small
#print axioms CQC.Cover.Rigidity.choose_outer
#print axioms CQC.Cover.Rigidity.convert_outer
#print axioms CQC.Cover.Rigidity.convert_small
#print axioms CQC.Cover.Rigidity.sharp_distance
