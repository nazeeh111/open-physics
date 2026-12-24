import Q733.Twirl
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The complement of a conditional 4 by 3 block has rank at most one.
The last result uses the integer totals, with the generation of the
four-copy terms and the twirl interpretation as external steps. -/
namespace Q733.ParityFive
noncomputable section
open Matrix Module Finset
open scoped Matrix
set_option maxHeartbeats 750000

abbrev Block := Matrix (Fin 4) (Fin 3) ℂ
abbrev Residue := Matrix (Fin 4) (Fin 4) ℂ

theorem complementary (A : Block) (p : ℂ)
    (h : Aᴴ * A = p • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :
    Aᴴ * (p • (1 : Residue) - A * Aᴴ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      h, Matrix.smul_mul, Matrix.one_mul, sub_self]

theorem complement_kernel (A : Block) (p : ℂ) (hp : p ≠ 0)
    (h : Aᴴ * A = p • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :
    finrank ℂ (LinearMap.ker Aᴴ.mulVecLin) = 1 := by
  have surj : Function.Surjective Aᴴ.mulVecLin := by
    intro v
    refine ⟨A *ᵥ (p⁻¹ • v), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, smul_inv_smul₀ hp]
  have k := Aᴴ.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj] at k
  simp at k
  omega

theorem vanishing_minors (A : Block) (p : ℂ) (hp : p ≠ 0)
    (h : Aᴴ * A = p • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (R : Residue) (hr : R = p • (1 : Residue) - A * Aᴴ)
    (i j k l : Fin 4) : R i j * R k l = R i l * R k j := by
  have prod : Aᴴ * R = 0 := by rw [hr, complementary A p h]
  let K := LinearMap.ker Aᴴ.mulVecLin
  have hk : finrank ℂ K = 1 := complement_kernel A p hp h
  have mem (a : Fin 4) : (fun r => R r a) ∈ K := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext b
    exact congrArg (fun M : Matrix (Fin 3) (Fin 4) ℂ => M b a) prod
  obtain ⟨v,_,hv⟩ := finrank_eq_one_iff'.mp hk
  have fact (a : Fin 4) : ∃ c : ℂ, ∀ r, R r a = c * v.val r := by
    obtain ⟨c,hc⟩ := hv ⟨_,mem a⟩
    exact ⟨c,fun r => congrArg (fun w : K => w.val r) hc.symm⟩
  obtain ⟨c,hc⟩ := fact j
  obtain ⟨d,hd⟩ := fact l
  rw [hc,hd,hd,hc]
  ring

theorem margin :
    (8104962848948356027894597129282662101594264 : ℝ) / 3397386240 <
      198 * 3473995759706202^2 := by norm_num

theorem exclusion {ι : Type*} (S : Finset ι) (x n a t : ι → ℝ)
    (pos : ∀ i ∈ S, 0 < n i)
    (trace : ∑ i ∈ S, t i * x i = 1)
    (size : ∑ i ∈ S, n i * (x i)^2 ≤ 1/3456)
    (forms : 0 ≤ ∑ i ∈ S, a i * x i)
    (residual : ∑ i ∈ S, (a i + 3473995759706202 * t i)^2 / n i =
      8104962848948356027894597129282662101594264 / 3397386240) : False := by
  apply Q733.FourCopies.twirl_exclusion S x n a t 3473995759706202 pos
    (by norm_num) trace size forms
  rw [residual]
  exact lt_trans margin (by norm_num)

end
end Q733.ParityFive
