import CQC.StripUnion

/-! The exact effect of the additional interval. The interval is a
hypothesis here. Its independent proof is supplied in the next file. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Filled
open CQC.Cover.Physical CQC.Cover.Rigidity CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

noncomputable def selected : Finset Address :=
  insert 1292 (insert 1293 (insert 1294 (insert 1295 (insert 1296 Combined.selected))))

theorem count : selected.card = 26 := by decide +kernel

theorem count_remaining : (unverified selected).card = 1727 := by
  rw [residual_count,count]

theorem selected_ok (h : Segment 1292 1297) : ∀ i ∈ selected, row i = true := by
  intro i hi
  simp only [selected,Finset.mem_insert] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | hold
  · exact h 1292 (by decide) (by decide)
  · exact h 1293 (by decide) (by decide)
  · exact h 1294 (by decide) (by decide)
  · exact h 1295 (by decide) (by decide)
  · exact h 1296 (by decide) (by decide)
  exact Combined.complete i hold

theorem wide (h : Segment 1292 1297) : Band 0 8000000 25000000 40000000 := by
  have a : Band 4000000 8000000 26250000 27500000 :=
    Band.of_row 1292 (h 1292 (by decide) (by decide))
  have b : Band 4000000 8000000 27500000 28750000 :=
    Band.of_row 1293 (h 1293 (by decide) (by decide))
  have c : Band 4000000 8000000 28750000 30000000 :=
    Band.of_row 1294 (h 1294 (by decide) (by decide))
  have d : Band 4000000 8000000 30000000 32500000 :=
    Band.of_row 1295 (h 1295 (by decide) (by decide))
  have e : Band 4000000 8000000 32500000 35000000 :=
    Band.of_row 1296 (h 1296 (by decide) (by decide))
  have low := Combined.tile1291 Combined.complete
  have high := (Combined.tile1297 Combined.complete).above (Combined.tile1298 Combined.complete)
  exact (Combined.side Combined.complete).across
    (((low.above a).above (b.above c)).above ((d.above e).above high))

def region (x z : ℝ) : Prop :=
  (x ≤ 4/25 ∧ z ∈ Set.Icc (1/4) (21/80)) ∨
  (x ≤ 2/25 ∧ z ∈ Set.Icc (1/4) (2/5)) ∨
  (x ∈ Set.Icc (26218159/100000000) (26615565/100000000) ∧
    z ∈ Set.Icc (27666666/100000000) (28333333/100000000)) ∨
  (x ≤ 3642342/100000000 ∧ z ∈ Set.Icc (92810368/100000000) (93184229/100000000))

theorem minimum_bias {x z : ℝ} (h : region x z) : 1/4 ≤ z := by
  rcases h with ⟨_,a⟩ | ⟨_,a⟩ | ⟨_,a⟩ | ⟨_,a⟩ <;> linarith only [a.1]

variable {Q R : Setting} {M : Mat AB}

theorem region_bound (rows : Segment 1292 1297) (hp : paired Q R) (hs : State M)
    (h : region (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  have hn := (mean_order Q R M).1
  rcases h with ⟨hx,hz⟩ | ⟨hx,hz⟩ | ⟨hx,hz⟩ | ⟨hx,hz⟩
  · apply (Combined.bottom Combined.complete).classified hp hs
    · norm_num [Geometry.coord] at hx ⊢
      exact ⟨hn,hx⟩
    norm_num [Geometry.coord] at hz ⊢
    exact hz
  · apply (wide rows).classified hp hs
    · norm_num [Geometry.coord] at hx ⊢
      exact ⟨hn,hx⟩
    norm_num [Geometry.coord] at hz ⊢
    exact hz
  · apply (Combined.tile72 Combined.complete).classified hp hs
    · norm_num [Geometry.coord] at hx ⊢
      exact hx
    norm_num [Geometry.coord] at hz ⊢
    exact hz
  · apply (Combined.tile1023 Combined.complete).classified hp hs
    · norm_num [Geometry.coord] at hx ⊢
      exact ⟨hn,hx⟩
    norm_num [Geometry.coord] at hz ⊢
    exact hz

theorem region_product (rows : Segment 1292 1297) (hp : paired Q R) (hs : State M)
    (h : region (smallMean Q R M) (largeMean Q R M)) :
    1/6400000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1:ℝ)/6400000000 = 1/400000000 * (1/16) by norm_num]
  exact product_at hs (by norm_num) (region_bound rows hp hs h).1
    (Combined.weight (Bloch.mean_bound hp.1 hs) (minimum_bias h))

end CQC.Cover.Boxes.Recorded.Concrete.Filled
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.count
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.count_remaining
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.selected_ok
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.wide
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.minimum_bias
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.region_bound
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.region_product
