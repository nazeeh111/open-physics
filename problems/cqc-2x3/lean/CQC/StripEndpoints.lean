import CQC.EdgeLog
import CQC.PlaneCost

/-! Rational bounds on two entropy increments. All logarithm bounds
are deductions from an explicit finite series with remainder. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.MomentLift CQC.Hidden CQC.Cover.Numerics
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem log_two : 6931/10000 < Real.log 2 := by
  have h := Edge.log_lower (x := ⟨1,3,by decide⟩) (k := 1)
    (y := ⟨6931,20000,by decide⟩) (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at h ⊢
  exact h

theorem at_left : 46239/100000 ≤ energy (851/2000) := by
  have ha := Edge.log_lower (x := ⟨6523,26523,by decide⟩) (k := 0)
    (y := ⟨502167,2000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at ha
  have hb := Edge.log_upper (x := ⟨6523,13477,by decide⟩) (k := 1)
    (y := ⟨1056417,2000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at hb
  have h : 46239/100000 ≤ 2*g (65230/100000) := by
    unfold g
    rw [show (1-65230/100000:ℝ) = (10000/3477)⁻¹ by norm_num,Real.log_inv,
      show (1+65230/100000:ℝ) = 16523/10000 by norm_num]
    linarith only [ha,hb]
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 851/2000)
  have e : 65230/100000 ≤ Real.sqrt (851/2000) := by
    nlinarith only [sq,Real.sqrt_nonneg (851/2000)]
  unfold energy
  exact h.trans (mul_le_mul_of_nonneg_left (Plane.g_increases (by norm_num) e
    (by nlinarith only [sq])) (by norm_num))

theorem at_right : energy (1149/2000) ≤ 64841/100000 := by
  have ha := Edge.log_upper (x := ⟨18949,68949,by decide⟩) (k := 0)
    (y := ⟨141039,500000,by decide⟩) (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at ha
  have hb := Edge.log_lower (x := ⟨18949,31051,by decide⟩) (k := 2)
    (y := ⟨1418651,2000000,by decide⟩) (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at hb
  have h : 2*g (75796/100000) ≤ 64841/100000 := by
    unfold g
    rw [show (1-75796/100000:ℝ) = (25000/6051)⁻¹ by norm_num,Real.log_inv,
      show (1+75796/100000:ℝ) = 43949/25000 by norm_num]
    linarith only [ha,hb]
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1149/2000)
  have e : Real.sqrt (1149/2000) ≤ 75796/100000 := by
    nlinarith only [sq,Real.sqrt_nonneg (1149/2000)]
  unfold energy
  exact (mul_le_mul_of_nonneg_left (Plane.g_increases (Real.sqrt_nonneg _) e
    (by norm_num)) (by norm_num : (0:ℝ) ≤ 2)).trans h

theorem at_axis : 105830/100000 ≤ energy (851/1000) := by
  have ha := Edge.log_lower (x := ⟨92249,292249,by decide⟩) (k := 0)
    (y := ⟨32681,100000,by decide⟩) (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at ha
  have hb := Edge.log_upper (x := ⟨92249,107751,by decide⟩) (k := 3)
    (y := ⟨51147,40000,by decide⟩) (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at hb
  have h : 105830/100000 ≤ 2*g (92249/100000) := by
    unfold g
    rw [show (1-92249/100000:ℝ) = (100000/7751)⁻¹ by norm_num,Real.log_inv,
      show (1+92249/100000:ℝ) = 192249/100000 by norm_num]
    linarith only [ha,hb]
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 851/1000)
  have e : 92249/100000 ≤ Real.sqrt (851/1000) := by
    nlinarith only [sq,Real.sqrt_nonneg (851/1000)]
  unfold energy
  exact h.trans (mul_le_mul_of_nonneg_left (Plane.g_increases (by norm_num) e
    (by nlinarith only [sq])) (by norm_num))

theorem left_jump :
    energy (851/2000+149/1000) - energy (851/2000) ≤
      (100/91*Real.log 2) * (851/2000) * (1149/2000) := by
  rw [show (851/2000:ℝ)+149/1000 = 1149/2000 by norm_num]
  linarith only [log_two,at_left,at_right]

theorem right_jump :
    energy 1 - energy (851/1000) ≤
      (100/91*Real.log 2) * (851/1000) * (1149/2000) := by
  have e : energy 1 = 2*Real.log 2 := by norm_num [energy,g]
  have log_upper : Real.log 2 < 7/10 := by
    have h := Edge.log_upper (x := ⟨1,3,by decide⟩) (k := 1)
      (y := ⟨7,20,by decide⟩) (by decide) (by decide) (by decide +kernel)
    norm_num [Fr.val] at h ⊢
    exact h
  linarith only [e,log_upper,at_axis]

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.log_two
#print axioms CQC.Cover.Readout.at_left
#print axioms CQC.Cover.Readout.at_right
#print axioms CQC.Cover.Readout.at_axis
#print axioms CQC.Cover.Readout.left_jump
#print axioms CQC.Cover.Readout.right_jump
