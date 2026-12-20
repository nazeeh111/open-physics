import CQC.RayCost

/-! Extraction from a positive Laurent Gram identity. The finite
identity and positivity are separate certificate obligations. -/

noncomputable section
namespace CQC.Ray
open Finset
open scoped ComplexConjugate

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

def pow2 (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖^2

def dot (u w : ι → ℂ) : ℂ := ∑ i, conj (u i) * w i

def gram (H : δ → δ → ℝ) (v : δ → ℂ) : ℝ :=
  (∑ i, ∑ j, conj (v i) * (H i j : ℂ) * v j).re

def mix (M : ι → ι → ℝ) (u w : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (u i) * (M i j : ℂ) * w j

def sq (M : ι → ι → ℝ) (v : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, v i * (M i j : ℂ) * v j

structure Certificate (δ : Type*) [Fintype δ] (J : κ → ι → ι → ℝ) (L : ℝ) where
  H : δ → δ → ℝ
  V : (κ → ℂ) → (ι → ℂ) → (ι → ℂ) → (δ → ℂ)
  residual : (κ → ℂ) → ℂ
  psd : ∀ x, 0 ≤ gram H x
  identity : ∀ z : κ → ℂ, (∀ i, ‖z i‖ = 1) → ∀ u w : ι → ℂ,
    gram H (V z u w) = L^2 * pow2 u + pow2 w +
      2 * (residual z * dot u w - (∑ i, z i * mix (J i) u w)).re

def align (t : ℂ) := if t = 0 then 1 else (‖t‖ : ℂ)/t

theorem norm_align (t : ℂ) : ‖align t‖ = 1 := by
  by_cases ht : t = 0
  · simp [ht,align]
  simp [align,ht,norm_div,div_self (norm_ne_zero_iff.mpr ht)]

theorem align_mul (t : ℂ) : align t * t = ‖t‖ := by
  by_cases ht : t = 0
  · simp [ht]
  simp [align,ht,div_mul_cancel₀ _ ht]

theorem pow2_scaled (v : ι → ℂ) (L : ℝ) :
    pow2 (fun i => (L:ℂ)*v i) = L^2 * pow2 v := by
  simp [pow2,norm_mul,mul_pow,mul_sum]

theorem pow2_conj (v : ι → ℂ) : pow2 (fun i => conj (v i)) = pow2 v := by
  simp [pow2]

theorem mixed_scaled (M : ι → ι → ℝ) (v : ι → ℂ) (L : ℝ) :
    mix M (fun i => conj (v i)) (fun j => (L:ℂ)*v j) = L * sq M v := by
  simp only [mix,sq,starRingEnd_self_apply,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem dot_scaled (v : ι → ℂ) (L : ℝ) :
    dot (fun i => conj (v i)) (fun j => (L:ℂ)*v j) = L * ∑ i, v i ^ 2 := by
  simp only [dot,starRingEnd_self_apply,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem square_bound {J : κ → ι → ι → ℝ} {L : ℝ}
    (C : Certificate δ J L) (hL : 0 < L)
    (v : ι → ℂ) (h : ∑ i, v i ^ 2 = 0) :
    (∑ i, ‖sq (J i) v‖) ≤ L * pow2 v := by
  let z := fun i => align (sq (J i) v)
  let u := fun i => conj (v i)
  let w := fun i => (L:ℂ)*v i
  have hp := C.psd (C.V z u w)
  rw [C.identity z (fun i => norm_align _) u w] at hp
  have e : (∑ i, z i * mix (J i) u w) = ((L * ∑ i, ‖sq (J i) v‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [u,w,z]
    rw [mixed_scaled, mul_left_comm,align_mul]
  rw [e] at hp
  dsimp only [u,w] at hp
  rw [pow2_conj,pow2_scaled,dot_scaled,h,mul_zero,mul_zero,zero_sub,
    Complex.neg_re,Complex.ofReal_re] at hp
  apply le_of_mul_le_mul_left _ hL
  linarith only [hp]

end CQC.Ray
