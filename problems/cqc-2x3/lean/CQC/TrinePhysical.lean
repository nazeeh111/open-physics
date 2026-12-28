import CQC.TrineReindex
import CQC.TrineExperiment
import CQC.TrineCost

/-! All three quantitative bounds for physical states of the
paired form. Bob's settings are mutually unbiased. The two projective
qubit measurements are arbitrary. Weights may vanish and a block
may be pure. This file has no dependence on the rectangle table. -/
open CQC.Cover.Physical CQC.Entropy Matrix Finset
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 3500000

def magnitude (D : Fin 3 → Sector) := ∑ j, (D j).weight*(D j).s

namespace Displays
variable {F Q R : Setting} {M : Mat AB} {π : Perm} {D : Fin 3 → Sector}
variable (H : Displays M F π D)
include H

theorem measured (T : Read F R) (h : unbiased F.second R.second) :
    bornTable R M =
      mixed (fun j => (D j).weight) (fun j => signal T h (D j) (H.moves j)) := by
  apply row_determines
  · intro k
    rw [H.row_zero R k]
    exact sum_congr rfl (fun j _ => realization T h (D j) (H.moves j) k)
  · exact (H.flat R h).trans (joint_uniform H.unit_weight _).symm

theorem quantitative (hQ : Q.second=F.second) (hR : unbiased Q.second R.second) :
    let L := firstCapacity Q M - mutualBits (bornTable Q M)
    0 ≤ L ∧
    L + (∑ j, (D j).weight*retained (D j).m (D j).s)/Real.log 2 ≤ defect Q R M ∧
    L + ((∑ j, (D j).weight*available (D j).m (D j).s)/2 +
      (∑ j, (D j).weight*(D j).s^4)/96)/Real.log 2 ≤ defect Q R M ∧
    L + floorAt (magnitude D)/Real.log 2 ≤ defect Q R M := by
  obtain ⟨T⟩ := direction (first_column F R)
  rw [hQ] at hR
  exact ⟨first_loss Q H.state, physical
    (fun j => signal T hR (D j) (H.moves j))
    (fun j => (D j).nonneg) H.unit_weight (H.measured T hR) (H.information_split hQ)⟩

theorem coherent_gap (hQ : Q.second=F.second) (hR : unbiased Q.second R.second) :
    floorAt (magnitude D)/Real.log 2 ≤ defect Q R M := by
  have v := H.quantitative hQ hR
  exact (le_add_of_nonneg_left v.1).trans v.2.2.2

theorem sign (hQ : Q.second=F.second) (hR : unbiased Q.second R.second) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M)+vonNeumann (redB M)-vonNeumann M := by
  have h₀ : 0 ≤ magnitude D := sum_nonneg fun j _ =>
    mul_nonneg (D j).nonneg (D j).transverse
  have h₁ : magnitude D ≤ 1 := by
    calc
      _ ≤ ∑ j, (D j).weight := by
        apply sum_le_sum
        intro j _
        apply mul_le_of_le_one_right (D j).nonneg
        nlinarith only [(D j).radius,sq_nonneg (D j).m,sq_nonneg ((D j).s-1)]
      _ = 1 := H.unit_weight
  exact sub_nonneg.mp ((div_nonneg (floor_nonneg ⟨h₀,h₁⟩)
    (Real.log_nonneg (by norm_num : (1:ℝ)≤2))).trans (H.coherent_gap hQ hR))

#print axioms measured
#print axioms quantitative
#print axioms coherent_gap
#print axioms sign
end Displays
end CQC.Trine
