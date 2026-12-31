import CQC.SignalPinch
import CQC.SignalScale

/-! Dephasing the qutrit in two unbiased bases leaves three copies
of one third of the partial trace. The scale terms cancel, even for
zero input trace. This proves convexity for fixed observed tables and
a fixed qutrit marginal, at arbitrary rank. -/
noncomputable section
namespace CQC.Signals
open Matrix CQC.Entropy CQC.Cover.Physical Finset CQC.Lift
open scoped Matrix ComplexOrder
set_option maxHeartbeats 5200000

theorem scale_binary {ι : Type*} [Fintype ι] [DecidableEq ι] {M T : Mat ι}
    (hm : M.PosSemidef) (ht : T.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    binary (r • M) (r • T) = r*binary M T := by
  rw [binary,← smul_add,scaled_entropy (hm.add ht) hr,scaled_entropy hm hr,
    scaled_entropy ht hr,trace_add,Complex.add_re,binary]
  ring

variable {M T : Mat AB} {Q R : Setting}

theorem erase_loss (hm : M.PosSemidef) (ht : T.PosSemidef) :
    binary (eraseB M) (eraseB T) ≤ binary M T := by
  have h := pinching colsAB 1 hm ht
  rw [gain_blocks] at h
  rw [binary,← eraseB_add,(eraseB_pinch (hm.add ht)).2,(eraseB_pinch hm).2,
      (eraseB_pinch ht).2]
  exact h

theorem discard {U V : Frame B} (h : unbiased U V)
    (hm : M.PosSemidef) (ht : T.PosSemidef) :
    binary (redA M) (redA T) ≤ binary M T := by
  obtain ⟨F,hf⟩ := transition h
  have k := pinching colsAB (basisPair ⟨1,F⟩) (eraseB_pinch hm).1 (eraseB_pinch ht).1
  simp only [flat_slab F hf,scale_binary (redA_psd hm) (redA_psd ht)
    (by norm_num : (0:ℝ) ≤ 1/3),B,Fin.sum_univ_three] at k
  linarith only [k,erase_loss hm ht]

theorem reduce_left (M T : Mat AB) (a b : ℝ) :
    redA (a • M + b • T) = a • redA M + b • redA T := by
  ext i j : 1
  simp only [redA,Matrix.sum_apply,submatrix_apply,add_apply,smul_apply,
    sum_add_distrib,smul_sum]

theorem reduce_right (M T : Mat AB) (a b : ℝ) :
    redB (a • M + b • T) = a • redB M + b • redB T := by
  ext i j : 1
  simp only [redB,Matrix.sum_apply,submatrix_apply,add_apply,smul_apply,
    sum_add_distrib,smul_sum]

theorem conditional {U V : Frame B} (h : unbiased U V)
    (hm : M.PosSemidef) (ht : T.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*(vonNeumann M - vonNeumann (redA M)) + b*(vonNeumann T - vonNeumann (redA T)) ≤
      vonNeumann (a • M + b • T) - vonNeumann (redA (a • M + b • T)) := by
  have e (L : Mat AB) (t : ℝ) : redA (t • L) = t • redA L := by
    simpa only [zero_smul,add_zero] using reduce_left L L t 0
  have k := discard h (positive_scale hm ha) (positive_scale ht hb)
  rw [binary,binary,e,e,scaled_entropy (redA_psd hm) ha,
      scaled_entropy (redA_psd ht) hb,scaled_entropy hm ha,scaled_entropy ht hb,
      redA_trace,redA_trace] at k
  rw [reduce_left]
  linarith only [k]

theorem fixed_quantum {U V : Frame B} (h : unbiased U V)
    (hm : M.PosSemidef) (ht : T.PosSemidef) (hB : redB T = redB M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    quantum (a • M + b • T) ≤ a*quantum M + b*quantum T := by
  have k := conditional h hm ht ha hb
  simp only [quantum,reduce_right,hB,← add_smul,hs,one_smul]
  linarith only [k,congrArg (fun t => t*vonNeumann (redB M)) hs]

theorem fixed_gap (hp : paired Q R) (hm : State M) (ht : State T)
    (hB : redB T = redB M) (hq : bornTable Q T = bornTable Q M)
    (hr : bornTable R T = bornTable R M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    defect Q R (a • M + b • T) ≤ a*defect Q R M + b*defect Q R T := by
  have k := fixed_quantum hp.2 hm.1 ht.1 hB ha hb hs
  have e : a • M + b • T = line M T b := by
    rw [line,show 1-b = a by linarith only [hs]]
  rw [e] at k ⊢
  simp only [defect,line_table Q hq,line_table R hr,hq,hr]
  linarith only [k,congrArg (fun t =>
    t*(mutualBits (bornTable Q M)+mutualBits (bornTable R M))) hs]

end CQC.Signals
#print axioms CQC.Signals.scale_binary
#print axioms CQC.Signals.erase_loss
#print axioms CQC.Signals.discard
#print axioms CQC.Signals.conditional
#print axioms CQC.Signals.fixed_quantum
#print axioms CQC.Signals.fixed_gap
