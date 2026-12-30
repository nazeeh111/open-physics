import CQC.StripAtlas
import CQC.StripRelease

/-! The joined region in the means of actual measurement outcomes.
Read the two absolute means in increasing order, regardless of which
measurement is called Q. Every inequality below includes the edges. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Combined
open CQC.Cover.Physical CQC.Cover.Rigidity CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

def region (x z : ℝ) : Prop :=
  (x ≤ 4/25 ∧ z ∈ Set.Icc (1/4) (21/80)) ∨
  (x ≤ 1/25 ∧ z ∈ Set.Icc (1/4) (2/5)) ∨
  (x ≤ 2/25 ∧ z ∈ Set.Icc (7/20) (2/5)) ∨
  (x ∈ Set.Icc (26218159/100000000) (26615565/100000000) ∧
    z ∈ Set.Icc (27666666/100000000) (28333333/100000000)) ∨
  (x ≤ 3642342/100000000 ∧ z ∈ Set.Icc (92810368/100000000) (93184229/100000000))

theorem minimum_bias {x z : ℝ} (h : region x z) : 1/4 ≤ z := by
  rcases h with ⟨_,a⟩ | ⟨_,a⟩ | ⟨_,a⟩ | ⟨_,a⟩ | ⟨_,a⟩ <;> linarith only [a.1]

theorem weight {x z : ℝ} (hd : x^2+z^2 ≤ 1) (hz : 1/4 ≤ z) :
    1/16 ≤ crossWeight x z := by
  rcases le_total (z^2) (1/2) with h|h
  · unfold crossWeight
    have ez : (1/4:ℝ)^2 ≤ z^2 := pow_le_pow_left₀ (by norm_num) hz 2
    linarith only [ez,mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*z^2 by linarith only [h])]
  exact le_trans (by norm_num : (1:ℝ)/16 ≤ 1/2 * (1 - (1/2)/2))
    (radial_weight hd (by linarith only [h,sq_nonneg x]))

variable {Q R : Setting} {M : Mat AB}

theorem region_bound (rows : AllSelected) (hp : paired Q R) (hs : State M)
    (h : region (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  have hn := (mean_order Q R M).1
  rcases h with ⟨hx,hz⟩ | ⟨hx,hz⟩ | ⟨hx,hz⟩ | ⟨hx,hz⟩ | ⟨hx,hz⟩
  · apply (bottom rows).classified hp hs
    · norm_num [Geometry.coord] at hx ⊢
      exact ⟨hn,hx⟩
    norm_num [Geometry.coord] at hz ⊢
    exact hz
  · apply (side rows).classified hp hs
    · norm_num [Geometry.coord] at hx ⊢
      exact ⟨hn,hx⟩
    norm_num [Geometry.coord] at hz ⊢
    exact hz
  · apply (top rows).classified hp hs
    · norm_num [Geometry.coord] at hx ⊢
      exact ⟨hn,hx⟩
    norm_num [Geometry.coord] at hz ⊢
    exact hz
  · apply (tile72 rows).classified hp hs
    · norm_num [Geometry.coord] at hx ⊢
      exact hx
    norm_num [Geometry.coord] at hz ⊢
    exact hz
  · apply (tile1023 rows).classified hp hs
    · norm_num [Geometry.coord] at hx ⊢
      exact ⟨hn,hx⟩
    norm_num [Geometry.coord] at hz ⊢
    exact hz

theorem region_product (rows : AllSelected) (hp : paired Q R) (hs : State M)
    (h : region (smallMean Q R M) (largeMean Q R M)) :
    1/6400000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1:ℝ)/6400000000 = 1/400000000 * (1/16) by norm_num]
  exact product_at hs (by norm_num) (region_bound rows hp hs h).1
    (weight (Bloch.mean_bound hp.1 hs) (minimum_bias h))

end CQC.Cover.Boxes.Recorded.Concrete.Combined
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.minimum_bias
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.weight
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.region_bound
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.region_product
