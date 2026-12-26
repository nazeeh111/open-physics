import CQC.CoverAxisRecord

/-! The inequality on both axes and the full equality classification there.
Only the final corollary uses the four regional estimates. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Cover.Boundary

theorem axis_necessity {Q R : Setting} {M : Mat AB} (hs : State M) (hp : paired Q R)
    (hf : mean (bornTable Q M) = 0) (he : defect Q R M = 0) :
    M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M := by
  rcases fair_saturation hs (unbiased_reverse hp.1) hf he with h|hd
  · exact .inl h
  have eq : defect R Q M = 0 := by rw [defect,add_comm]; exact he
  obtain ⟨ht,hl,hr⟩ := diagonal_saturation hs hp.1 hf hd eq
  exact .inr (either_record hs hp.2 hp.1 ht hl hr).symm

theorem fair_both_orders {Q R : Setting} {M : Mat AB} (hs : State M)
    (hp : unbiased Q.first R.first)
    (hf : mean (bornTable Q M) = 0 ∨ mean (bornTable R M) = 0) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  rcases hf with h|h
  · exact sub_nonneg.mp (fair_bound hs (unbiased_reverse hp) h)
  · rw [add_comm]
    exact sub_nonneg.mp (fair_bound hs hp h)

theorem axis_equality {Q R : Setting} {M : Mat AB} (hs : State M) (hp : paired Q R)
    (hf : mean (bornTable Q M) = 0 ∨ mean (bornTable R M) = 0) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M := by
  refine ⟨?_,sufficient_equality hs hp⟩
  intro he
  rcases hf with h|h
  · exact axis_necessity hs hp h he
  have h' : paired R Q := ⟨unbiased_reverse hp.1,unbiased_reverse hp.2⟩
  have eq : defect R Q M = 0 := by rw [defect,add_comm]; exact he
  exact (axis_necessity hs h' h eq).imp_right Or.symm

/-- The only hypothesis beyond the state and bases is the strict gap
for nonproducts with two nonzero qubit means. -/
theorem equality_of_biased_strict {Q R : Setting} {M : Mat AB} (hs : State M)
    (hp : paired Q R)
    (h : 0 < smallMean Q R M → M ≠ productOfMarginals M → 0 < defect Q R M) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M := by
  by_cases hf : mean (bornTable Q M) = 0 ∨ mean (bornTable R M) = 0
  · exact axis_equality hs hp hf
  obtain ⟨h1,h2⟩ := not_or.mp hf
  refine ⟨fun he => .inl ?_,sufficient_equality hs hp⟩
  by_contra hn
  exact (h (lt_min (abs_pos.mpr h1) (abs_pos.mpr h2)) hn).ne' he

theorem equality_from_regions (inputs : Application.Inputs)
    {Q R : Setting} {M : Mat AB} (hs : State M) (hp : paired Q R) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M := by
  by_cases hf : mean (bornTable Q M) = 0 ∨ mean (bornTable R M) = 0
  · exact axis_equality hs hp hf
  obtain ⟨h1,h2⟩ := not_or.mp hf
  exact full_biased_equality inputs hs hp (lt_min (abs_pos.mpr h1) (abs_pos.mpr h2))

end CQC.Cover.Physical
