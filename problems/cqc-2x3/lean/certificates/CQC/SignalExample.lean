import CQC.SignalResult

/-! One pair of informative tables. The binary signal components are
(11/25,y,3/4) and (-9/25,z,-1/20). No floating point data enter. -/
noncomputable section
namespace CQC.TwoSignals.Example
open CQC.Cover CQC.Cover.Physical CQC.Entropy Set
open scoped Matrix ComplexOrder
set_option maxHeartbeats 5000000

def u := Real.sqrt (2439/10000)
def v := Real.sqrt (8679/10000)
def joint := prepare (11/25) (3/4) (-9/25) (-1/20) (1/2)
def q (i : Physical.A) (j : Physical.B) : ℝ :=
  (if i = 0 then if j = 0 then 124 else 19 else if j = 0 then 36 else 21) / 240
def r (i : Physical.A) (j : Physical.B) : ℝ :=
  (if i = 0 then if j = 0 then 42 else 18 else if j = 0 then 58 else 7) / 150

theorem radii :
    (11/25:ℝ)^2+(3/4:ℝ)^2+u^2 = 1 ∧ (-9/25:ℝ)^2+(-1/20:ℝ)^2+v^2 = 1 := by
  unfold u v
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2439/10000),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8679/10000)]
  norm_num

theorem data (w : ℝ × ℝ) :
    bornTable first (joint w) = q ∧ bornTable second (joint w) = r := by
  unfold joint
  rw [(tables _ _ _ _ _ _).1,(tables _ _ _ _ _ _).2]
  constructor <;> funext i j <;> fin_cases i <;> by_cases h : j = 0 <;>
    norm_num [q,r,qTable,rTable,law,signAt,flag,h]

theorem physical {w : ℝ × ℝ} (hw : w ∈ rectangle u v) : State (joint w) :=
  prepare_state radii.1 radii.2 (by constructor <;> norm_num) hw

theorem informative :
    q 0 0 * q 1 1 ≠ q 1 0 * q 0 1 ∧ r 0 0 * r 1 1 ≠ r 1 0 * r 0 1 ∧
    (∑ j, (q 0 j - q 1 j)) = 7/20 ∧ (∑ j, (r 0 j - r 1 j)) = 1/25 := by
  have two : (2 : Fin 3) ≠ 0 := by decide
  norm_num [q,r,Fin.sum_univ_three,Physical.A,Physical.B,two]

/-- Both signed experiments use physical states. Even the uniform
coefficient gives a separation exceeding one fifth of a bit. -/
theorem distinct :
    State (joint (u,-v)) ∧ State (joint (u,v)) ∧
    1/5 < defect first second (joint (u,-v)) - defect first second (joint (u,v)) := by
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  refine ⟨physical ⟨(abs_of_nonneg hu).le,by simp [abs_of_nonneg hv]⟩,
    physical ⟨(abs_of_nonneg hu).le,(abs_of_nonneg hv).le⟩,?_⟩
  have ku : 49/100 < u := by nlinarith only [hu,radii.1]
  have kv : 93/100 < v := by nlinarith only [hv,radii.2]
  have prod := mul_lt_mul_of_pos_right ku (by norm_num : (0:ℝ) < 93/100)
  have rate := mul_lt_mul_of_pos_left kv (show 0 < u by linarith only [ku])
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have upper (x : ℝ) (h : 0 < x) := Real.log_le_sub_one_of_pos h
  have e : Real.log 2 = Real.log (6/5) + Real.log (7/6) + Real.log (8/7) +
      Real.log (9/8) + Real.log (10/9) := by
    repeat rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have le : Real.log 2 < 3/4 := by
    linarith only [e,upper (6/5) (by norm_num),upper (7/6) (by norm_num),
      upper (8/7) (by norm_num),upper (9/8) (by norm_num),upper (10/9) (by norm_num)]
  have kb := (at_fixed_data (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    hu hv radii.1 radii.2).2
  refine lt_of_lt_of_le ?_ kb
  unfold constant
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith only [prod,rate,le]

end CQC.TwoSignals.Example
#print axioms CQC.TwoSignals.Example.radii
#print axioms CQC.TwoSignals.Example.data
#print axioms CQC.TwoSignals.Example.physical
#print axioms CQC.TwoSignals.Example.informative
#print axioms CQC.TwoSignals.Example.distinct
