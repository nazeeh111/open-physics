import CQC.SignalPrecision
import CQC.SignalRanks

/-! A single statement about physical states, the two measured tables
and a strict separation between the information gaps in bits. -/
noncomputable section
namespace CQC.TwoSignals.Example
open CQC.Cover CQC.Cover.Physical
open scoped Matrix ComplexOrder
set_option maxHeartbeats 4500000

theorem pair :
    paired first second ∧
    State (joint (u,-v)) ∧ State (joint (u,v)) ∧
    (joint (u,-v)).rank = 2 ∧ (joint (u,v)).rank = 2 ∧
    bornTable first (joint (u,-v)) = q ∧ bornTable second (joint (u,-v)) = r ∧
    bornTable first (joint (u,v)) = q ∧ bornTable second (joint (u,v)) = r ∧
    279225257/1000000000 <
      defect first second (joint (u,-v)) - defect first second (joint (u,v)) ∧
    defect first second (joint (u,-v)) - defect first second (joint (u,v)) <
      279225258/1000000000 := by
  have hn : (-9/25:ℝ)^2+(-1/20:ℝ)^2+(-v)^2 = 1 := by
    rw [neg_sq]
    exact radii.2
  have h₁ : (0:ℝ) < 1/2 := by norm_num
  have h₂ : (1/2:ℝ) < 1 := by norm_num
  exact ⟨unbiased_pair,distinct.1,distinct.2.1,corner_rank h₁ h₂ radii.1 hn,
    corner_rank h₁ h₂ radii.1 radii.2,(data _).1,(data _).2,(data _).1,(data _).2,
    gap_interval⟩

end CQC.TwoSignals.Example
#print axioms CQC.TwoSignals.Example.pair
