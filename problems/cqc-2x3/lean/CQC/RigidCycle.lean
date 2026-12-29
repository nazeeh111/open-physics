import CQC.RigidMoment
import Mathlib.Tactic.FinCases

/-! A six-cycle comparison. The graph connects the two different
binary outcomes and different qutrit labels. The matching of omitted
pairs has half the weight. The proof is an exact sum of squares. -/

noncomputable section
namespace CQC.Cover.Rigidity
open Finset
set_option maxHeartbeats 2000000

def off (a b : Fin 3 → ℝ) :=
  (a 0-b 1)^2+(a 0-b 2)^2+(a 1-b 0)^2+
  (a 1-b 2)^2+(a 2-b 0)^2+(a 2-b 1)^2

def opposite (a b : Fin 3 → ℝ) :=
  (a 0-b 0)^2+(a 1-b 1)^2+(a 2-b 2)^2

theorem cycle_identity (a b : Fin 3 → ℝ) :
    2*off a b - opposite a b =
      (a 0+b 0-(a 1+b 1))^2+(a 0+b 0-(a 2+b 2))^2+
      (a 1+b 1-(a 2+b 2))^2+
      (a 0-b 0+(a 1-b 1)+(a 2-b 2))^2 := by
  unfold off opposite
  ring

theorem cycle (a b : Fin 3 → ℝ) : opposite a b ≤ 2*off a b := by
  rw [← sub_nonneg,cycle_identity]
  positivity

theorem cycle_eq (a b : Fin 3 → ℝ) :
    opposite a b = 2*off a b ↔
      a 0+b 0 = a 1+b 1 ∧ a 0+b 0 = a 2+b 2 ∧
      a 0+a 1+a 2 = b 0+b 1+b 2 := by
  constructor
  · intro h
    have k := cycle_identity a b
    have e0 : 0 ≤ (a 0+b 0-(a 1+b 1))^2 := sq_nonneg _
    have e1 : 0 ≤ (a 0+b 0-(a 2+b 2))^2 := sq_nonneg _
    have e2 : 0 ≤ (a 1+b 1-(a 2+b 2))^2 := sq_nonneg _
    have e3 : 0 ≤ (a 0-b 0+(a 1-b 1)+(a 2-b 2))^2 := sq_nonneg _
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ?_), sub_eq_zero.mp (sq_eq_zero_iff.mp ?_), ?_⟩
    · linarith only [k,h,e0,e1,e2,e3]
    · linarith only [k,h,e0,e1,e2,e3]
    have h3 : (a 0-b 0+(a 1-b 1)+(a 2-b 2))^2 = 0 := by linarith only [k,h,e0,e1,e2,e3]
    linarith only [sq_eq_zero_iff.mp h3]
  rintro ⟨p,q,r⟩
  have k := cycle_identity a b
  rw [sub_eq_zero.mpr p, sub_eq_zero.mpr q, sub_eq_zero.mpr (p.symm.trans q),
    show a 0-b 0+(a 1-b 1)+(a 2-b 2) = 0 by linarith only [r]] at k
  linarith only [k]

/-- Scalar comparison after the Herglotz step. -/
theorem sharp_factor {z a b g d m : ℝ}
    (hd : b^2+z^2 ≤ 2*d) (hm : d/6 ≤ m) (hg : a^2/2*m ≤ g) :
    a^2*(b^2+z^2)/24 ≤ g := by
  linarith only [hg, mul_le_mul_of_nonneg_left hd (sq_nonneg a),
    mul_le_mul_of_nonneg_left hm (sq_nonneg a)]

/-- The field correction minimizes the fourth-order coefficient. -/
theorem quartic (c : ℝ) :
    c^2/6 - c/3 + 8/27 - 1/9 = 1/54 + (1-c)^2/6 := by ring

theorem best_quartic (c : ℝ) :
    (2/3:ℝ)^2/24 ≤ c^2/6 - c/3 + 8/27 - 1/9 := by
  rw [quartic]
  linarith only [sq_nonneg (1-c)]

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.cycle_identity
#print axioms CQC.Cover.Rigidity.cycle
#print axioms CQC.Cover.Rigidity.cycle_eq
#print axioms CQC.Cover.Rigidity.sharp_factor
#print axioms CQC.Cover.Rigidity.quartic
#print axioms CQC.Cover.Rigidity.best_quartic
