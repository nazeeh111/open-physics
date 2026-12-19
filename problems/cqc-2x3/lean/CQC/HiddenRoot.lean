import CQC.HiddenEnclosures

/-! Existence, uniqueness, and bounds sufficient for the matrix test. -/

open Set
noncomputable section
namespace CQC.Hidden

def ca : ℝ := 790674/1000000
def cb : ℝ := 790681/1000000

theorem ca_pos : 0 < ca := by norm_num [ca]
theorem cb_lt : cb < 1 := by norm_num [cb]
theorem ca_le_cb : ca ≤ cb := by norm_num [ca,cb]

theorem root_unique {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (he : D s = 3/8)
    (ht : 0 < t) (ht' : t < 1) (hf : D t = 3/8) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · linarith only [he,hf,D_strict hs h ht']
  · exact h
  · linarith only [he,hf,D_strict ht h hs']

theorem optimal_mono {s t : ℝ} (hs : 1/3 ≤ s) (h : s ≤ t) (ht : t < 1) :
    optimal s ≤ optimal t := by
  have hp : 0 < (1-t)*(1+3*t) := mul_pos (sub_pos.mpr ht) (by linarith)
  refine one_div_le_one_div_of_le hp ?_
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3*(t+s)-2 by linarith)]

set_option maxHeartbeats 700000 in
theorem root_exists : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ D s = 3/8 ∧ ca ≤ optimal s ∧ optimal s ≤ cb := by
  let a : ℝ := 48454/100000
  let b : ℝ := 48455/100000
  have ha : 0 < a := by norm_num [a]
  have hb : b < 1 := by norm_num [b]
  have hab : a ≤ b := by norm_num [a,b]
  have hda : D a ≤ 3/8 := le_trans (d_bounds ha (hab.trans_lt hb)).2
    (by norm_num [a,dU,dup,ql,pol])
  have hdb : 3/8 ≤ D b := le_trans (by norm_num [b,dL,dlo,quo,pol])
    (d_bounds (ha.trans_le hab) hb).1
  have hc : ContinuousOn D (Icc a b) :=
    fun _ hi => (deriv_D (ha.trans_le hi.1) (hi.2.trans_lt hb)).continuousAt.continuousWithinAt
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hab hc (show (3:ℝ)/8 ∈ Icc (D a) (D b)
    from ⟨hda,hdb⟩)
  have hu : 1/3 ≤ a := by norm_num [a]
  refine ⟨s,ha.trans_le hs.1,hs.2.trans_lt hb,he,?_,?_⟩
  · exact le_trans (by norm_num [ca,a,optimal]) (optimal_mono hu hs.1 (hs.2.trans_lt hb))
  · exact le_trans (optimal_mono (hu.trans hs.1) hs.2 hb) (by norm_num [b,cb,optimal])

end CQC.Hidden
