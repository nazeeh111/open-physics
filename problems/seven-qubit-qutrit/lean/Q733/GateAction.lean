import Q733.Physical
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-! Projector identities for a detected operator, the logical sector
trace, the square block of a two-dimensional sector, and the phase of
the commutator on a preserved qutrit. -/
namespace Q733.GateAction
noncomputable section
open Matrix Q733.Binary
open scoped Matrix
set_option maxHeartbeats 1200000

variable {V : Frame 3} {E : Op} {z : ℂ}

theorem lift (h : cut V E = z • (1 : Square 3)) :
    proj V * E * proj V = z • proj V := by
  calc
    _ = V * cut V E * Vᴴ := by simp only [proj,cut,Matrix.mul_assoc]
    _ = z • proj V := by rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, proj]

theorem sector (R : Square 3) (h : cut V E = z • (1 : Square 3)) :
    trace (V * R * Vᴴ * E) = z * trace R := by
  calc
    _ = trace (R * cut V E) := by
      simp only [cut, Matrix.mul_assoc]
      rw [trace_mul_comm V]
      simp only [Matrix.mul_assoc]
    _ = z * trace R := by rw [h, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]

theorem scalar_trace (h : cut V E = z • (1 : Square 3)) :
    trace (proj V * E) = z * 3 := by
  simpa [proj] using sector (1 : Square 3) h

theorem main_identity (h : cut V E = z • (1 : Square 3)) :
    (3 : ℂ) • (proj V * E * proj V) = (trace (proj V * E)) • proj V := by
  rw [lift h,scalar_trace h,smul_smul,mul_comm (3 : ℂ)]

theorem sector_identity (R : Square 3) (h : cut V E = z • (1 : Square 3)) :
    3 * trace (V * R * Vᴴ * E) = trace R * trace (proj V * E) := by
  rw [sector R h,scalar_trace h]
  ring

theorem zero_block {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (h : Bᴴ * B = 0) : B = 0 := by
  have e : ∑ i, ∑ j, Complex.normSq (B i j) = 0 := by
    calc
      _ = (trace (B * Bᴴ)).re := by
        simp only [trace,diag_apply,re_sum,Matrix.mul_apply,Matrix.conjTranspose_apply,
          Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
      _ = 0 := by rw [trace_mul_comm,h]; simp
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => Finset.sum_nonneg (fun v _ => Complex.normSq_nonneg (B u v)))).mp
       e i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun v _ => Complex.normSq_nonneg (B i v))).mp hi j (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp hj

theorem singleton_row (B : Matrix (Fin 1) (Fin 2) ℂ)
    (h : Bᴴ * B = z • (1 : Square 2)) : B = 0 := by
  have a : star (B 0 0) * B 0 1 = 0 := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Square 2 => M 0 1) h
  have f (j : Fin 2) : star (B 0 j) * B 0 j = z := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Square 2 => M j j) h
  have hz : z = 0 := by
    rcases mul_eq_zero.mp a with g | g
    · rw [← f 0,g,zero_mul]
    · rw [← f 1,g,mul_zero]
  exact zero_block B (by rw [h,hz,zero_smul])

theorem doublet (B : Square 2) (h : Bᴴ * B = z • (1 : Square 2)) :
    B * Bᴴ = z • (1 : Square 2) := by
  by_cases hz : z = 0
  · rw [hz,zero_smul] at h
    have e := zero_block B h
    simp [e,hz]
  have id : (z⁻¹ • Bᴴ) * B = 1 := by
    rw [Matrix.smul_mul,h,smul_smul,inv_mul_cancel₀ hz,one_smul]
  have a := Matrix.mul_eq_one_comm.mp id
  rw [Matrix.mul_smul] at a
  have b := congrArg (fun M : Square 2 => z • M) a
  simpa only [smul_smul,mul_inv_cancel₀ hz,one_smul] using b

theorem cube_phase (A B : Square 3) (ha : det A ≠ 0) (hb : det B ≠ 0)
    (h : A * B = z • (B * A)) : z^3 = 1 := by
  have e := congrArg Matrix.det h
  rw [det_mul,det_smul,Fintype.card_fin,det_mul,mul_comm (det A)] at e
  exact mul_right_cancel₀ (mul_ne_zero hb ha) (e.symm.trans (one_mul _).symm)

theorem square_phase (A B : Square 3) (ha : A * A = 1) (hb : B * B = 1)
    (h : A * B = z • (B * A)) : z^2 = 1 := by
  have hb' : B = z^2 • B := by
    calc
      _ = A * (A * B) := by rw [← Matrix.mul_assoc,ha,Matrix.one_mul]
      _ = z • ((A * B) * A) := by
        nth_rw 1 [h]
        rw [Matrix.mul_smul, Matrix.mul_assoc A B A]
      _ = z^2 • B := by
        rw [h,Matrix.smul_mul,Matrix.mul_assoc B A A,ha,Matrix.mul_one,smul_smul,pow_two]
  have k : (1 : Square 3) = z^2 • (1 : Square 3) := by
    calc
      _ = B * B := hb.symm
      _ = (z^2 • B) * B := congrArg (fun M : Square 3 => M * B) hb'
      _ = _ := by rw [Matrix.smul_mul,hb]
  simpa using congrArg (fun M : Square 3 => M 0 0) k.symm

theorem commutator (A B : Square 3) (ha : A * A = 1) (hb : B * B = 1)
    (h : A * B = z • (B * A)) : z = 1 := by
  have nz (C : Square 3) (hc : C * C = 1) : det C ≠ 0 := by
    have k := congrArg Matrix.det hc
    rw [det_mul,det_one] at k
    intro f
    simp [f] at k
  have k := cube_phase A B (nz A ha) (nz B hb) h
  rw [pow_succ,square_phase A B ha hb h, one_mul] at k
  exact k

end
end Q733.GateAction
