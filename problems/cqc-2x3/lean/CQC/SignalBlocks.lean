import CQC.SignalTags
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Reduce the shifted six-dimensional determinant to a polynomial in
the two qubit determinants and their trace overlap. We use only an
invertible shifted block, never an inverse of the two signals. -/
noncomputable section
namespace CQC.TwoSignals.Blocks
open Matrix CQC.Cover.Physical
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 11600000

abbrev Pair := Fin 2 ⊕ Fin 2

noncomputable def input : Matrix AB Pair ℂ := fun i a =>
  Sum.elim (fun k => if i.1 = k then (if i.2 = 0 then 1 else 0) else 0)
    (fun k => if i.1 = k then 1 else 0) a

noncomputable def output (C D : Mat (Fin 2)) : Matrix Pair AB ℂ := fun a j =>
  Sum.elim (fun k => if j.2 = 0 then C k j.1 else 0) (fun k => D k j.1/3) a

theorem on_joint (C D : Mat (Fin 2)) :
    input * output C D = C ⊗ₖ basisLabel + D ⊗ₖ flatLabel := by
  have h (i j : B) : basisLabel i j =
      if i = 0 then (if j = 0 then 1 else 0) else 0 := by
    by_cases e : i = j
    · subst j
      by_cases x : i = 0 <;> simp [basisLabel,selector,x]
    by_cases z : i = 0
    · subst i
      simp [basisLabel,selector,diagonal_apply,e,Ne.symm e]
    simp [basisLabel,selector,diagonal_apply,e,z]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.add_apply,kronecker_apply,h]
  simp [input,output,ite_mul,flatLabel,mul_ite]
  split_ifs <;> ring

theorem on_pair (C D : Mat (Fin 2)) :
    output C D * input = fromBlocks C C ((1/3:ℂ) • D) D := by
  have two : (2 : Fin 3) ≠ 0 := by decide
  ext i j : 1
  cases i <;> cases j <;>
    simp [input,output,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,
      B,Fin.sum_univ_three,two,Matrix.smul_apply] <;> ring

theorem exchange {t : ℂ} (ht : t ≠ 0) (X : Matrix AB Pair ℂ) (Y : Matrix Pair AB ℂ) :
    det (t • (1 : Mat AB) + X*Y) = t^2 * det (t • (1 : Mat Pair) + Y*X) := by
  have scale {ι : Type} [Fintype ι] [DecidableEq ι] (M : Mat ι) :
      det (t • (1 : Mat ι) + M) = t^(Fintype.card ι) * det (1 + t⁻¹ • M) := by
    rw [← Matrix.det_smul,smul_add,smul_smul,mul_inv_cancel₀ ht,one_smul]
  rw [scale,scale,← Matrix.smul_mul,Matrix.det_one_add_mul_comm,Matrix.mul_smul]
  rw [show Fintype.card AB = 6 by decide,show Fintype.card Pair = 4 by decide]
  ring

theorem compress {t : ℂ} (ht : t ≠ 0) (C D : Mat (Fin 2)) :
    det (t • (1 : Mat AB) + (C ⊗ₖ basisLabel + D ⊗ₖ flatLabel)) =
    t^2 * det (fromBlocks (t • (1 : Mat (Fin 2)) + C) C ((1/3:ℂ) • D) (t • (1 : Mat (Fin 2)) + D)) := by
  rw [← on_joint,exchange ht,on_pair]
  congr 2
  ext i j : 1
  cases i <;> cases j <;> simp [Matrix.one_apply,Matrix.smul_apply]

theorem two (C : Mat (Fin 2)) (t : ℂ) :
    det (t • (1 : Mat (Fin 2)) + C) = t^2 + trace C*t + det C := by
  simp [Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,Matrix.smul_apply,Matrix.one_apply]
  ring

theorem pair_det (C D : Mat (Fin 2)) :
    det (C+D) = det C + det D + trace C * trace D - trace (C*D) := by
  simp [Matrix.det_fin_two,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem quartic (C D : Mat (Fin 2)) (t : ℂ) :
    det ((t • (1 : Mat (Fin 2)) + D) * (t • (1 : Mat (Fin 2)) + C) - ((1/3:ℂ) • D)*C) =
    t^4+(trace C + trace D)*t^3 +
    (det C+det D+trace C*trace D-trace (C*D)/3)*t^2 +
    2/3*(trace C*det D+trace D*det C)*t+4/9*det C*det D := by
  simp [Matrix.det_fin_two,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.one_apply,Matrix.smul_apply]
  ring

theorem eliminate (C D : Mat (Fin 2)) (t : ℂ) (ht : det (t • (1 : Mat (Fin 2)) + C) ≠ 0) :
    det (fromBlocks (t • (1 : Mat (Fin 2)) + C) C ((1/3:ℂ) • D) (t • (1 : Mat (Fin 2)) + D)) =
    det ((t • (1 : Mat (Fin 2)) + D) * (t • (1 : Mat (Fin 2)) + C) - ((1/3:ℂ) • D)*C) := by
  let A₀ := t • (1 : Mat (Fin 2)) + C
  haveI : Invertible A₀ := Matrix.invertibleOfIsUnitDet A₀ (isUnit_iff_ne_zero.mpr ht)
  have step (K : Mat (Fin 2)) : K * ⅟A₀ * C * A₀ = K*C := by
    have commute : C*A₀ = A₀*C := by
      simp [A₀,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul]
    rw [Matrix.mul_assoc _ C A₀,commute,← Matrix.mul_assoc,Matrix.mul_assoc K,
      invOf_mul_self,Matrix.mul_one]
  change det (fromBlocks A₀ C _ _) = _
  rw [det_fromBlocks₁₁,mul_comm,← Matrix.det_mul,Matrix.sub_mul,step]

end CQC.TwoSignals.Blocks
#print axioms CQC.TwoSignals.Blocks.on_joint
#print axioms CQC.TwoSignals.Blocks.on_pair
#print axioms CQC.TwoSignals.Blocks.exchange
#print axioms CQC.TwoSignals.Blocks.compress
#print axioms CQC.TwoSignals.Blocks.two
#print axioms CQC.TwoSignals.Blocks.pair_det
#print axioms CQC.TwoSignals.Blocks.quartic
#print axioms CQC.TwoSignals.Blocks.eliminate
