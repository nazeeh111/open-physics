import Q733.Harmonic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap

/-! Linear Pauli transfer on the full seven-qubit operator algebra.
The ordered sum counts each two-site Pauli twice. -/

namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 900000

def sand (p : Label) : Op →ₗ[ℂ] Op where
  toFun A := W p * A * (W p)ᴴ
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' z A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

def spinMap : Op →ₗ[ℂ] Op where
  toFun := reflect
  map_add' A B := by
    simp only [reflect, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' z A := by
    simp only [reflect, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply]

def channel : Op →ₗ[ℂ] Op :=
  (6 : ℂ) • LinearMap.id + ∑ i : Site, ∑ j : Site, if i=j then 0 else
    ∑ a, ∑ b, sand (atSite i a + atSite j b)

lemma channel_apply (A : Op) :
    channel A = (6:ℂ) • A + ∑ i : Site, ∑ j : Site, if i=j then 0 else
      ∑ a, ∑ b, W (atSite i a + atSite j b) * A * (W (atSite i a + atSite j b))ᴴ := by
  simp only [channel, LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.sum_apply,ite_apply,LinearMap.zero_apply]
  rfl

lemma channel_W (p : Label) : channel (W p) = (6+aggregate p) • W p := by
  rw [channel_apply, add_smul]
  have pair (i j : Site) :
      (if i=j then (0:Op) else
        ∑ a, ∑ b, W (atSite i a + atSite j b) * W p * (W (atSite i a + atSite j b))ᴴ) =
      (if i=j then (0:ℂ) else ∑ a, ∑ b, comm (atSite i a + atSite j b) p) • W p := by
    by_cases h : i=j
    · rw [if_pos h,if_pos h,zero_smul]
    simp only [if_neg h, conjugate,Finset.sum_smul]
  simp only [pair,aggregate, ← Finset.sum_smul]

def transfer : Op →ₗ[ℂ] Op := channel + channel.comp spinMap

lemma transfer_apply (A : Op) :
    transfer A = channel A + channel (reflect A) := rfl

lemma transfer_W (p : Label) : transfer (W p) = eigen p • W p := by
  rw [transfer_apply, reflect_W, map_smul,channel_W, smul_smul, ← add_smul,
    eigen, add_mul, one_mul]

/-- Fourier identity on arbitrary complex matrices, with no code assumption. -/
theorem spectrum (A : Op) :
    (128:ℂ) • transfer A = ∑ p, (coeff A p * eigen p) • W p := by
  rw [← map_smul, ← inverse A, map_sum]
  simp only [map_smul,transfer_W,smul_smul]

theorem depends_low (A B : Op)
    (h : ∀ p, wt p=0 ∨ wt p=2 → coeff A p = coeff B p) :
    transfer A = transfer B := by
  have e : (128:ℂ) • transfer A = (128:ℂ) • transfer B := by
    rw [spectrum,spectrum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h0 : p=0
    · rw [h p (Or.inl ((wt_zero p).mpr h0))]
    by_cases h2 : wt p=2
    · rw [h p (Or.inr h2)]
    simp only [eigen_eval,if_neg h0,if_neg h2,mul_zero]
  exact (smul_right_injective _ (by norm_num : (128:ℂ)≠0)) e

theorem flat (A : Op) (h : ∀ p, wt p=2 → coeff A p = 0)
    (ht : coeff A 0 = 1) : transfer A = (6:ℂ) • (1:Op) := by
  have e : (128:ℂ) • transfer A = (128:ℂ) • (6:ℂ) • (1:Op) := by
    rw [spectrum, Finset.sum_eq_single (0:Label)]
    · rw [ht, eigen_eval, if_pos rfl,one_mul,W_zero,smul_smul]
      norm_num
    · intro p _ h0
      rw [eigen_eval, if_neg h0]
      by_cases h2 : wt p=2
      · rw [h p h2,zero_mul,zero_smul]
      rw [if_neg h2,mul_zero,zero_smul]
    · simp
  exact (smul_right_injective _ (by norm_num : (128:ℂ)≠0)) e

abbrev Col := Matrix Ket Unit ℂ
def outer (x : Col) : Op := x * xᴴ
def flip (x : Col) : Col := W omega * (xᴴ)ᵀ

lemma coeff_outer (x : Col) (p : Label) :
    coeff (outer x) p = (xᴴ * (W p)ᴴ * x) () () := by
  rw [coeff, adj,Matrix.mul_assoc]
  simp only [outer, Matrix.mul_apply, Matrix.transpose_apply, entry, Fintype.sum_unique,
    ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma conj_back (x : Col) : ((xᴴ)ᵀ)ᴴ = xᵀ := by
  ext i j
  simp

lemma flip_outer (x : Col) : reflect (outer x) = outer (flip x) := by
  simp only [reflect,outer,flip,Matrix.transpose_mul,Matrix.conjTranspose_mul,
    conj_back, Matrix.mul_assoc]

end
end Q733.Binary
