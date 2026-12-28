import CQC.TrinePhysical
import CQC.Phase

/-! The total coherence is measurable from the three matrix elements.
This file replaces all block parameters in a lower bound by their
actual entry magnitudes. The quadratic corollary gives a direct
strictness criterion on complex states. -/
open Matrix Finset CQC.Entropy CQC.Cover.Physical
open scoped Matrix ComplexOrder
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 2900000

def coherenceIn (M : Mat AB) (F : Setting) (π : Perm) :=
  2 * ∑ j, ‖coordinates (basisPair F) M (0,j) (1,π j)‖

theorem quadratic_floor {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    s^2/4 ≤ floorAt s := by
  have h := Phase.radial_quadratic (show 0 ≤ s/2 by linarith)
    (show s/2 ≤ s by linarith) ht
  rw [floor_formula]
  unfold Phase.radial at h
  unfold CQC.MomentLift.g
  linarith only [h]

namespace Displays
variable {F Q R : Setting} {M : Mat AB} {π : Perm} {D : Fin 3 → Sector}
variable (H : Displays M F π D)
include H

theorem actual : coherenceIn M F π = magnitude D := by
  rw [coherenceIn,magnitude,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have eq := H.entries j j 0 1
  rw [if_pos rfl] at eq
  change coordinates (basisPair F) M (0,j) (1,π j) =
    (((D j).weight*(D j).s/2 : ℝ) : ℂ)*(D j).unit at eq
  have n : ‖(D j).unit‖=1 := by
    have p := (D j).modulus
    rw [← Complex.sq_norm] at p
    nlinarith only [p,norm_nonneg (D j).unit]
  have z : 0 ≤ (D j).weight * (D j).s/2 :=
    div_nonneg (mul_nonneg (D j).nonneg (D j).transverse) (by norm_num)
  rw [eq,norm_mul,n,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z]
  ring

theorem matrix_gap (hQ : Q.second=F.second) (hR : unbiased Q.second R.second) :
    floorAt (coherenceIn M F π) / Real.log 2 ≤ defect Q R M := by
  rw [H.actual]
  exact H.coherent_gap hQ hR

theorem quadratic (hQ : Q.second=F.second) (hR : unbiased Q.second R.second) :
    coherenceIn M F π ^ 2 / (4 * Real.log 2) ≤ defect Q R M := by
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
  rw [H.actual,show magnitude D^2/(4*Real.log 2)=magnitude D^2/4/Real.log 2 by ring]
  exact (div_le_div_of_nonneg_right (quadratic_floor h₀ h₁)
    (Real.log_nonneg (by norm_num))).trans (H.coherent_gap hQ hR)

theorem strict (hQ : Q.second=F.second) (hR : unbiased Q.second R.second)
    (hne : coherenceIn M F π ≠ 0) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) <
      vonNeumann (redA M)+vonNeumann (redB M)-vonNeumann M := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact sub_pos.mp ((div_pos (sq_pos_of_ne_zero hne)
    (mul_pos (by norm_num) hl)).trans_le (H.quadratic hQ hR))

#print axioms quadratic_floor
#print axioms actual
#print axioms matrix_gap
#print axioms quadratic
#print axioms strict
end Displays
end CQC.Trine
