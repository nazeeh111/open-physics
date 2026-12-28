import CQC.TrineBound
import CQC.TiltTable

/-! The binary projective measurement in the trine theorem, expressed
as a nonnegative two-by-three table, with Shannon entropy in bits.
The parameters x,y specify the measured axis in the plane used in
the projection step. The three cosines may appear in any order. -/
open CQC.Hidden CQC.Cover CQC.Entropy Finset
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 3300000

structure Signal where
  m : ℝ
  s : ℝ
  x : ℝ
  y : ℝ
  c : Fin 3 → ℝ
  radius : m^2+s^2 ≤ 1
  transverse : 0 ≤ s
  axis : x^2+y^2=1
  angles : Angles (c 0) (c 1) (c 2)

namespace Signal
variable (T : Signal)

def value (j : Fin 3) := readout T.m T.s T.x T.y (T.c j)

def table : Boundary.Table :=
  fun i j => if i=0 then (1+T.value j)/6 else (1-T.value j)/6

theorem range : T.s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨T.transverse,by nlinarith only [T.radius,sq_nonneg T.m,sq_nonneg (T.s-1)]⟩

theorem value_sq (j : Fin 3) : (T.value j)^2 ≤ 1 := by
  have p : T.c j^2 ≤ 1 := by
    fin_cases j
    · exact T.angles.bound
    · exact T.angles.turn.bound
    · exact T.angles.turn.turn.bound
  have h := rotation T.m T.s (T.c j) T.axis
  unfold value
  linarith only [h,T.radius,sq_nonneg (unused T.m T.s T.x T.y (T.c j)),
    mul_le_of_le_one_right (sq_nonneg T.s) p]

theorem nonneg (i : Fin 2) (j : Fin 3) : 0 ≤ T.table i j := by
  unfold table
  split
  · nlinarith only [T.value_sq j,sq_nonneg (T.value j+1)]
  · nlinarith only [T.value_sq j,sq_nonneg (T.value j-1)]

theorem uniform : secondMarg T.table = fun _ => 1/3 := by
  funext j
  norm_num [secondMarg,Fin.sum_univ_two,table]
  ring

theorem total : ∑ i, ∑ j, T.table i j = 1 := by
  rw [sum_comm]
  change ∑ j, secondMarg T.table j = 1
  rw [T.uniform]
  norm_num [Fin.sum_univ_three]

theorem observed : information T.table =
    visible T.m T.s T.x T.y (T.c 0) (T.c 1) (T.c 2) := by
  let b := fun j => (1+T.value j)/2
  have ht : (1:ℝ)/3*b 0+1/3*b 1+1/3*b 2 = (1+T.m*T.x)/2 := by
    unfold b value readout
    linear_combination (T.s*T.y/6)*T.angles.center
  have q := Tilt.info_columns T.table (fun _ => 1/3) b (by norm_num)
    (by intro j; norm_num [table,b]; ring)
    (by intro j; norm_num [table,b]; ring)
  rw [ht] at q
  simp only [b,Tilt.bin_signal,value] at q
  unfold visible
  linarith only [q]

theorem bit_bound :
    mutualBits T.table + T.s^4/(96*Real.log 2) ≤
      (available T.m T.s / Real.log 2)/2 := by
  have h := CQC.Trine.half T.angles T.radius T.axis
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold mutualBits
  rw [T.observed,show T.s^4/(96*Real.log 2)=T.s^4/96/Real.log 2 by ring,
    ← add_div,show (available T.m T.s/Real.log 2)/2=(available T.m T.s/2)/Real.log 2 by ring]
  exact div_le_div_of_nonneg_right h p.le

#print axioms value_sq
#print axioms nonneg
#print axioms uniform
#print axioms total
#print axioms observed
#print axioms bit_bound
end Signal
end CQC.Trine
