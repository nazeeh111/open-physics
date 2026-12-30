import CQC.StripMaximum

/-! Exact greatest value, at the level of finite ensembles in
the closed Bloch ball. Two pure posterior states attain each endpoint.
Their two probabilities can include zero. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.Hidden Finset
set_option maxHeartbeats 3400000

def values (s : ℝ) : Set ℝ := {w | ∃ (n : ℕ) (x z y : ℝ)
    (L : ClosedLaw (Fin n) z x y), x^2 ≤ z^2 ∧ x^2+z^2=s ∧
    w = (holevo L.p (fun j => L.u j ^ 2) (z^2)/Real.log 2)/(z^2*(1-x^2))}

theorem values_upper {s w : ℝ} (hs : 0 < s) (hd : s ≤ 1) (hw : w ∈ values s) :
    w ≤ best s := by
  obtain ⟨_,x,z,_,Q,ho,he,rfl⟩ := hw
  have hb : 0 < z^2 := by linarith only [ho,he,hs]
  have ha : x^2 < 1 := by linarith only [he,hb,hd]
  refine le_trans (normalize he hb ha ?_) (ratio_bound hs hd (by linarith only [ho,he])
    (by linarith only [he,sq_nonneg x]))
  have v (i) : Q.u i^2 + Q.v i^2 ≤ 1 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (Q.ball i)
  have h := disk_average Q.pos Q.mass Q.second v
  rw [mul_assoc,mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',holevo]
  linarith only [h]

theorem two_labels {s b : ℝ} (hs : 0 < s) (hd : s ≤ 1)
    (hl : s/2 ≤ b) (hr : b ≤ s) : ratio s b ∈ values s := by
  let x := Real.sqrt (s-b)
  let z := Real.sqrt b
  let r := Real.sqrt (b+(1-s))
  have hb : 0 < b := by linarith only [hl,hs]
  have h₀ := sub_nonneg.mpr hd
  have hx : x^2=s-b := Real.sq_sqrt (sub_nonneg.mpr hr)
  have hz : z^2=b := Real.sq_sqrt hb.le
  have h : r^2=b+(1-s) := Real.sq_sqrt (by positivity)
  have hpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hn : 0 ≤ z := Real.sqrt_nonneg _
  have hzr : z ≤ r := Real.sqrt_le_sqrt (le_add_of_nonneg_right h₀)
  let p := (1+z/r)/2
  have h₁ : 0 ≤ p := by unfold p; positivity
  have h₂ : p ≤ 1 := by
    unfold p
    linarith only [(div_le_one hpos).mpr hzr]
  let P : Fin 2 → ℝ := fun i => if i = 0 then p else 1-p
  let U : Fin 2 → ℝ := fun i => if i = 0 then r else -r
  have hm : ∑ i, P i = 1 := by
    rw [Fin.sum_univ_two]
    change p+(1-p) = 1
    ring
  have hu (i : Fin 2) : U i ^ 2 = b+(1-s) := by
    unfold U
    split
    · exact h
    rw [neg_sq,h]
  have hmean : ∑ i, P i * U i = z := by
    norm_num [P,U,Fin.sum_univ_two]
    unfold p
    field_simp
    ring
  let L : ClosedLaw (Fin 2) z x 0 := {
    p := P
    u := U
    v := fun _ => x
    w := fun _ => 0
    pos := fun i => by unfold P; split; exact h₁; exact sub_nonneg.mpr h₂
    mass := hm
    first := hmean
    second := by rw [← Finset.sum_mul,hm,one_mul]
    third := by simp
    ball := fun i => by rw [hu,hx]; linarith }
  refine ⟨2,x,z,0,L,by linarith only [hx,hz,hl],by linarith only [hx,hz],?_⟩
  change ratio s b = (holevo P (fun j => U j^2) (z^2)/Real.log 2)/(z^2*(1-x^2))
  rw [holevo,hx,hz,show 1-(s-b) = b+(1-s) by ring]
  simp only [hu,← Finset.sum_mul,hm,one_mul]
  unfold ratio incrementRatio
  simp only [div_eq_mul_inv]
  ring

theorem optimal {s : ℝ} (hs : 0 < s) (hd : s ≤ 1) : IsGreatest (values s) (best s) := by
  refine ⟨?_,fun _ hw => values_upper hs hd hw⟩
  have h : s/2 ≤ s := by linarith only [hs]
  unfold best
  rcases le_total (ratio s (s/2)) (ratio s s) with t|t
  · rw [max_eq_right t]
    exact two_labels hs hd h le_rfl
  rw [max_eq_left t]
  exact two_labels hs hd le_rfl h

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.values_upper
#print axioms CQC.Cover.Readout.two_labels
#print axioms CQC.Cover.Readout.optimal
