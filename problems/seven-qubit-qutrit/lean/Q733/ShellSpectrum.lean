import Q733.Physical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra of the two endpoint eigenspaces. The input to the trace
argument is a pair of Hermitian projections of trace two. -/
namespace Q733.ShellSpectrum
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev PairMat := Matrix (Fin 21) (Fin 21) ℂ
abbrev Incidence := Matrix (Fin 7) (Fin 21) ℂ

theorem plus_space (H : Incidence) (K T R : PairMat)
    (identity : K * Kᴴ = 1 + Hᴴ * H - (2:ℂ) • T)
    (kill : Kᴴ * R = 0)
    (range_eq : (Hᴴ * H) * R = (3:ℂ) • R) :
    T * R = (2:ℂ) • R := by
  have e := congrArg (fun X : PairMat => X * R) identity
  dsimp only at e
  rw [Matrix.mul_assoc,kill, Matrix.mul_zero, Matrix.sub_mul, Matrix.add_mul,
      Matrix.one_mul, range_eq, Matrix.smul_mul] at e
  ext i j
  have a := congrArg (fun X : PairMat => X i j) e
  simp only [Matrix.zero_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] at a ⊢
  linear_combination a/2

theorem minus_space (H : Incidence) (D : Fin 7 → PairMat) (T S : PairMat)
    (identity : T + (2:ℂ) • (1 : PairMat) =
      ∑ i, D i * Hᴴ * (H * D i))
    (kill : ∀ i, H * D i * S = 0) :
    T * S = (-2:ℂ) • S := by
  have e := congrArg (fun X : PairMat => X * S) identity
  dsimp only at e
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sum_mul] at e
  have z (i : Fin 7) : D i * Hᴴ * (H * D i) * S = 0 := by
    rw [Matrix.mul_assoc, kill i, Matrix.mul_zero]
  simp only [z, sum_const_zero] at e
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left e

theorem orthogonal (T R S : PairMat)
    (ht : Tᴴ = T) (hr : Rᴴ = R)
    (plus : T * R = (2:ℂ) • R) (minus : T * S = (-2:ℂ) • S) :
    R * S = 0 := by
  have a := congrArg Matrix.conjTranspose plus
  rw [Matrix.conjTranspose_mul,hr,ht,Matrix.conjTranspose_smul,hr] at a
  have b := Matrix.mul_assoc R T S
  rw [a, minus, Matrix.mul_smul, Matrix.smul_mul] at b
  ext i j
  have eq := congrArg (fun X : PairMat => X i j) b
  simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, star_ofNat] at eq ⊢
  linear_combination eq/4

theorem trace_lower (T B : PairMat) (ht : Tᴴ = T)
    (hb : Bᴴ = B) (idem : B * B = B) (tr : (trace B).re = 4)
    (acts : T * T * B = (4:ℂ) • B) :
    64 ≤ (trace ((T*T)*(T*T))).re := by
  have h : (T*T)ᴴ = T*T := by rw [Matrix.conjTranspose_mul, ht]
  have rev := congrArg Matrix.conjTranspose acts
  rw [Matrix.conjTranspose_mul,h,hb,Matrix.conjTranspose_smul,hb] at rev
  have b := Binary.trace_norm (T*T - (4:ℂ) • B)
  rw [Matrix.conjTranspose_sub,h,Matrix.conjTranspose_smul,hb,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, acts,
      Matrix.smul_mul, rev, Matrix.smul_mul, Matrix.mul_smul, idem] at b
  simp only [trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, star_ofNat,
    show (4 : ℂ).re = 4 by norm_num, show (4 : ℂ).im = 0 by norm_num,
    tr] at b
  linarith

theorem obstruction (T R S : PairMat)
    (ht : Tᴴ = T) (hr : Rᴴ = R) (hs : Sᴴ = S)
    (ir : R * R = R) (isq : S * S = S)
    (tr : (trace R).re = 2) (ts : (trace S).re = 2)
    (plus : T * R = (2:ℂ) • R) (minus : T * S = (-2:ℂ) • S)
    (upper : (trace ((T*T)*(T*T))).re < 61) : False := by
  have rs := orthogonal T R S ht hr plus minus
  have sr := congrArg Matrix.conjTranspose rs
  rw [Matrix.conjTranspose_mul,hs,hr,Matrix.conjTranspose_zero] at sr
  have h : (R+S)ᴴ = R+S := by rw [Matrix.conjTranspose_add,hr,hs]
  have i : (R+S)*(R+S) = R+S := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,ir,rs,sr,isq,add_zero,zero_add]
  have t : (trace (R+S)).re = 4 := by rw [trace_add, Complex.add_re,tr,ts]; norm_num
  have b : T*T*(R+S)=(4:ℂ) • (R+S) := by
    rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, plus, minus,
      Matrix.mul_smul, Matrix.mul_smul, plus, minus, smul_smul, smul_smul, smul_add]
    norm_num
  have e := trace_lower T (R+S) ht h i t b
  linarith

end
end Q733.ShellSpectrum
