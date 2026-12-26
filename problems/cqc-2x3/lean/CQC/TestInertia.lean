import CQC.CoverCoordinates
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Inertia for diagonal real forms under complex congruence. We
restrict the columns to the positive spectral subspace of the pulled
back form. Restricting the rows to the positive subspace of the original
form still gives an injective map. Zero eigenvalues never count. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev Positive (d : ι → ℝ) := {i : ι // 0 < d i}

def count (d : ι → ℝ) := ∑ i, if 0 < d i then (1:ℝ) else 0

omit [DecidableEq ι] in
theorem count_card (d : ι → ℝ) : count d = (Fintype.card (Positive d) : ℝ) := by
  simp [count, Positive, Fintype.card_subtype,← Finset.sum_filter]

theorem diag_nonpos {d : ι → ℝ} {x : ι → ℂ} (h : ∀ i, 0 < d i → x i = 0) :
    (star x ⬝ᵥ diagR d *ᵥ x).re ≤ 0 := by
  rw [dotProduct,Complex.re_sum]
  refine sum_nonpos fun i _ => ?_
  rw [Pi.star_apply,diagR,mulVec_diagonal]
  by_cases hi : 0 < d i
  · simp [h i hi]
  have he : star (x i) * (↑(d i) * x i) = (d i : ℂ) * ↑(Complex.normSq (x i)) := by
    rw [← Complex.mul_conj,Complex.star_def]
    ring
  rw [he,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (Complex.normSq_nonneg _)

omit [Fintype κ] in
theorem positive_slice {d : ι → ℝ} {e : κ → ℝ} (T : Matrix ι κ ℂ)
    (h : Tᴴ * diagR d * T = diagR e) :
    let W := T.submatrix id (fun i : Positive e => i.val)
    Wᴴ * diagR d * W = diagR (fun i : Positive e => e i.val) := by
  intro W
  ext i j : 1
  have a := congrArg (fun M : Mat κ => M i.val j.val) h
  have eq : (diagR e) i.val j.val = diagR (fun k : Positive e => e k.val) i j := by
    by_cases hi : i = j
    · subst j; simp [diagR]
    simp [diagR,diagonal_apply,hi,show i.val ≠ j.val from fun he => hi (Subtype.ext he)]
  rw [← eq,← show (Tᴴ * diagR d * T) i.val j.val = diagR e i.val j.val from a]
  simp only [W,Matrix.mul_apply,conjTranspose_apply,submatrix_apply,id_eq]

theorem inertia_le {d : ι → ℝ} {e : κ → ℝ} (T : Matrix ι κ ℂ)
    (h : Tᴴ * diagR d * T = diagR e) : count e ≤ count d := by
  let W := T.submatrix id (fun i : Positive e => i.val)
  let V := W.submatrix (fun i : Positive d => i.val) id
  have hw : (Wᴴ * diagR d * W).PosDef := by
    rw [show Wᴴ * diagR d * W = diagR (fun i : Positive e => e i.val) from positive_slice T h]
    exact PosDef.diagonal fun i => by exact_mod_cast i.property
  have hi : Function.Injective V.toLin' := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    have hl : 0 < (star x ⬝ᵥ ((Wᴴ * diagR d * W) *ᵥ x)).re := hw.re_dotProduct_pos hn
    have hz : ∀ i, 0 < d i → (W *ᵥ x) i = 0 := by
      intro i hdi
      exact congrFun hx (⟨i,hdi⟩ : Positive d)
    apply (not_le.mpr (show 0 < (star (W *ᵥ x) ⬝ᵥ (diagR d *ᵥ (W *ᵥ x))).re from
      by simpa only [star_mulVec,dotProduct_mulVec,vecMul_vecMul] using hl))
    exact diag_nonpos hz
  have ecard := LinearMap.finrank_le_finrank_of_injective hi
  rw [count_card,count_card]
  simpa using ecard

theorem inertia {d e : ι → ℝ} (T U : Mat ι) (h : Tᴴ * diagR d * T = diagR e)
    (hu : T*U = 1) : count d = count e := by
  refine le_antisymm (inertia_le U ?_) (inertia_le T h)
  rw [← h,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,← conjTranspose_mul,hu,
    conjTranspose_one,one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]

end CQC.Testing
