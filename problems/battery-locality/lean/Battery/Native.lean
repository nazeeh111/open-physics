import Battery.Qubit
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Native interaction norms and the auxiliary identity factor -/

noncomputable section
namespace Battery.Qubit

open Matrix Finset
open scoped Kronecker Matrix.L2OpNorm ComplexConjugate

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

/-- The extension is a unital star algebra homomorphism. -/
def extend (D : Type) [Fintype D] [DecidableEq D] : Native ι →⋆ₐ[ℂ] Op ι D where
  toFun A := A ⊗ₖ (1 : Matrix D D ℂ)
  map_one' := one_kronecker_one
  map_zero' := zero_kronecker _
  map_mul' A B := by rw [← mul_kronecker_mul, one_mul]
  map_add' A B := add_kronecker _ _ _
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_kronecker, one_kronecker_one]
  map_star' A := by
    ext ⟨x,a⟩ ⟨y,b⟩
    by_cases h : a = b <;> simp [Matrix.star_eq_conjTranspose, Matrix.one_apply, h, Ne.symm]

theorem extend_entry (A : Native ι) (x y : Basis ι D) :
    extend D A x y = if x.2 = y.2 then A x.1 y.1 else 0 := by
  change A x.1 y.1 * (1 : Matrix D D ℂ) x.2 y.2 = _
  rw [Matrix.one_apply]
  split <;> simp

/-- Only contractivity is needed. This lets the load in the denominator
use exactly the native matrices supplied before adjoining the auxiliary. -/
theorem extend_norm_le (A : Native ι) : ‖extend D A‖ ≤ ‖A‖ := by
  let e := Matrix.toEuclideanCLM (n := Bits ι) (𝕜 := ℂ)
  let f := Matrix.toEuclideanCLM (n := Basis ι D) (𝕜 := ℂ)
  let h := StarAlgHom.comp (StarAlgHomClass.toStarAlgHom f)
    ((extend D).comp (StarAlgHomClass.toStarAlgHom e.symm))
  have hb := NonUnitalStarAlgHom.norm_apply_le h (e A)
  change ‖f (extend D (e.symm (e A)))‖ ≤ ‖e A‖ at hb
  rw [e.symm_apply_apply] at hb
  exact hb

omit [Fintype D] in
/-- A Hermitian interaction supported on the empty set is a real scalar. -/
theorem scalar_of_empty [Nonempty D] {A : Op ι D} (hA : BatteryOn ∅ A)
    (ha : IsSelfAdjoint A) : ∃ s : ℝ, A = (↑s : ℂ) • (1 : Op ι D) := by
  obtain ⟨m, hm⟩ := hA
  let a : Basis ι D := (fun _ => false, Classical.arbitrary D)
  have hz : conj (A a a) = A a a := by
    have hh := congrArg (fun M : Op ι D => M a a) ha.star_eq
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def] using hh
  obtain ⟨s, hs⟩ := Complex.conj_eq_iff_real.mp hz
  have he (x y : Basis ι D) : (agreeOff ∅ x.1 y.1 ∧ x.2 = y.2) ↔ x = y := by
    constructor
    · rintro ⟨h, hu⟩
      exact Prod.ext (funext fun i => h i (by simp)) hu
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
  have hk (x : Basis ι D) : cut ∅ x.1 = cut ∅ a.1 := by
    funext i
    have hempty (j : ι) : j ∉ (∅ : Finset ι) := by simp
    exact (hempty i.val i.property).elim
  refine ⟨s, ?_⟩
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← hs]
  by_cases h : x = y
  · subst y
    rw [if_pos rfl, mul_one, hm, hm, if_pos ((he x x).mpr rfl),
      if_pos ((he a a).mpr rfl), hk x]
  · rw [hm, if_neg (mt (he x y).mp h), if_neg h, mul_zero]

end Battery.Qubit
