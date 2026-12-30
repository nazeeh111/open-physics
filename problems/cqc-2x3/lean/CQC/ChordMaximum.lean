import CQC.ChordPair

/-! The supremum for *physical states* is attained for every fixed
pair of settings. No unbiasedness condition on Bob is needed for
this one-table result. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.Entropy CQC.Cover.Physical CQC.Cover.Boundary
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3300000

variable {Q R : Setting} {x z s b : ℝ}

theorem exists_fixed (hp : unbiased Q.first R.first) (ho : x^2 ≤ z^2)
    (hd : x^2+z^2 ≤ 1) :
    ∃ M : Mat AB, State M ∧ mean (bornTable Q M) = x ∧ mean (bornTable R M) = z ∧
      Support.measured (bornTable R M) = binary (z^2)-binary (1-x^2) := by
  let r := Real.sqrt (1-x^2)
  have hr₀ : 0 < 1-x^2 := by linarith only [ho,hd]
  have hr : 0 < r := Real.sqrt_pos.mpr hr₀
  have hr₂ : r^2 = 1-x^2 := Real.sq_sqrt hr₀.le
  have he : x^2+r^2 = 1 := by linarith only [hr₂]
  have hz : z ≤ r := by nlinarith only [hr,hr₂,hd]
  have hn : -r ≤ z := by nlinarith only [hr,hr₂,hd]
  let p := (1+z/r)/2
  have hl : 0 ≤ p := by
    have h : -1 ≤ z/r := (le_div_iff₀ hr).mpr (by linarith only [hn])
    unfold p
    linarith only [h]
  have hu : p ≤ 1 := by
    unfold p
    linarith only [(div_le_one hr).mpr hz]
  have hm : (2*p-1)*r = z := by
    unfold p
    field_simp
    ring
  exact ⟨prepared Q R x r p,prepared_state hp he hl hu,prepared_first hp x r p,
    (prepared_second hp x r p).trans hm,prepared_information hp he hl hu hm⟩

def attainable (Q R : Setting) (s : ℝ) : Set ℝ := {w | ∃ M : Mat AB, State M ∧
    mean (bornTable Q M)^2 ≤ mean (bornTable R M)^2 ∧
    mean (bornTable Q M)^2 + mean (bornTable R M)^2 = s ∧
    w = Support.measured (bornTable R M) /
      (mean (bornTable R M)^2 * (1 - mean (bornTable Q M)^2))}

theorem attainable_upper (hp : unbiased Q.first R.first) (hs : 0 < s)
    {w : ℝ} (hw : w ∈ attainable Q R s) : w ≤ best s := by
  obtain ⟨M,h,ho,he,rfl⟩ := hw
  rw [← he]
  exact measured_bound hp h ho (by linarith only [he,ho,hs])

theorem attainable_ratio (hp : unbiased Q.first R.first)
    (hs : 0 < s) (hd : s ≤ 1) (hl : s/2 ≤ b) (hu : b ≤ s) :
    ratio s b ∈ attainable Q R s := by
  have hb : 0 < b := by linarith only [hs,hl]
  have hx := Real.sq_sqrt (sub_nonneg.mpr hu)
  have hz := Real.sq_sqrt hb.le
  have ho : Real.sqrt (s-b)^2 ≤ Real.sqrt b^2 := by linarith only [hx,hz,hl]
  have he : Real.sqrt (s-b)^2 + Real.sqrt b^2 = s := by linarith only [hx,hz]
  obtain ⟨M,h,h₁,h₂,t⟩ := exists_fixed hp ho (he.le.trans hd)
  refine ⟨M,h,?_,?_,?_⟩
  · rw [h₁,h₂]
    exact ho
  · rw [h₁,h₂]
    exact he
  rw [t,h₁,h₂,hx,hz,show 1-(s-b)=b+(1-s) by ring]
  unfold ratio incrementRatio binary
  simp only [div_eq_mul_inv]
  ring

theorem sharp_for_frames (hp : unbiased Q.first R.first)
    (hs : 0 < s) (hd : s ≤ 1) : IsGreatest (attainable Q R s) (best s) := by
  refine ⟨?_,fun _ hw => attainable_upper hp hs hw⟩
  have h : s/2 ≤ s := by linarith only [hs]
  unfold best
  rcases le_total (ratio s (s/2)) (ratio s s) with ht|ht
  · rw [max_eq_right ht]
    exact attainable_ratio hp hs hd h le_rfl
  rw [max_eq_left ht]
  exact attainable_ratio hp hs hd le_rfl h

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.exists_fixed
#print axioms CQC.Cover.Readout.attainable_upper
#print axioms CQC.Cover.Readout.attainable_ratio
#print axioms CQC.Cover.Readout.sharp_for_frames
