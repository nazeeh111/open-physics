import CQC.OrbitBall
import CQC.PlaneLaw
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Bloch coordinates of complex effects and states. The choice of sign of
the last coordinate is immaterial since both are expressed in this frame. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Entropy CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 2600000

abbrev V := EuclideanSpace ℝ (Fin 3)

def polarization (M : Mat (Fin 2)) : V :=
  !₂[(M 0 0).re - (M 1 1).re, 2*(M 0 1).re, 2*(M 0 1).im]

variable {M N : Mat (Fin 2)}

theorem diagonal_real (hm : M.PosSemidef) (i : (Fin 2)) : (M i i).im = 0 := by
  have h := congrArg Complex.im (show conj (M i i) = M i i from hm.isHermitian.apply i i)
  rw [Complex.conj_im] at h
  linarith only [h]

theorem trace_pair (hm : M.PosSemidef) (hn : N.PosSemidef) :
    2*(trace (M*N)).re = Bloch.mass M * Bloch.mass N + ⟪polarization M,polarization N⟫ := by
  have a : conj (M 0 1) = M 1 0 := hm.isHermitian.apply 1 0
  have b : conj (N 0 1) = N 1 0 := hn.isHermitian.apply 1 0
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [trace,Bloch.mass,Fin.sum_univ_two,Matrix.mul_apply,← a,← b,
    diagonal_real hm,diagonal_real hn,polarization]
  ring

theorem length_sq (hm : M.PosSemidef) {U : Frame (Fin 2)} {vals : (Fin 2) → ℝ}
    (hu : Resolves M U vals) : ‖polarization M‖^2 = (vals 0 - vals 1)^2 := by
  have h := Bloch.purity_coord U hm
  have h0 : coordinates U M 0 1 = 0 := by
    rw [show coordinates U M = _ from hu]
    simp [diagR,diagonal_apply]
  rw [h0,map_zero,mul_zero,add_zero,Bloch.pol,observed_spectrum hu,trace_pair hm hm,
    real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem short (hm : M.PosSemidef) : ‖polarization M‖ ≤ Bloch.mass M := by
  obtain ⟨U,l,hl,hn⟩ := state_spectrum hm
  have h := length_sq hm hl
  rw [Bloch.mass_eq U,observed_spectrum hl]
  nlinarith only [h,hn 0,hn 1,mul_nonneg (hn 0) (hn 1)]

theorem density_entropy (hm : M.PosSemidef) (ht : trace M = 1) :
    vonNeumann M = (Real.log 2 - input (polarization M)) / Real.log 2 := by
  obtain ⟨U,l,hl,hn⟩ := state_spectrum hm
  have h : (1:ℝ) = l 0 + l 1 := by
    rw [← observed_spectrum hl,← Bloch.mass_eq U,Bloch.mass,ht,Complex.one_re]
  rw [entropy_eq hm.isHermitian hl,bits,Bloch.binary h hn,input,length_sq hm hl]
  simp

theorem polarization_sum {J : Type*} [Fintype J] (T : J → Mat (Fin 2)) :
    polarization (∑ j, T j) = ∑ j, polarization (T j) := by
  classical
  induction (univ : Finset J) using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    ext k
    fin_cases k <;> simp [polarization]
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj,← ih]
    ext k
    fin_cases k <;> simp [polarization] <;> ring

theorem polarization_smul (a : ℝ) (T : Mat (Fin 2)) :
    polarization (a • T) = a • polarization T := by
  ext k
  fin_cases k <;> simp [polarization] <;> ring

theorem polarization_one : polarization 1 = 0 := by
  ext k
  fin_cases k <;> simp [polarization]

end CQC.Orbit
#print axioms CQC.Orbit.diagonal_real
#print axioms CQC.Orbit.trace_pair
#print axioms CQC.Orbit.length_sq
#print axioms CQC.Orbit.short
#print axioms CQC.Orbit.density_entropy
#print axioms CQC.Orbit.polarization_sum
#print axioms CQC.Orbit.polarization_smul
#print axioms CQC.Orbit.polarization_one
