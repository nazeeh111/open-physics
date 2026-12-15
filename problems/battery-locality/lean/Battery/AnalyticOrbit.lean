import Battery.AnalyticStrip
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The analytic orbit of a self-adjoint generator

The conjugation curve is entire in a complex unital C*-algebra, has the commutator as its
derivative at zero, and vertical translations are isometries. These facts supply the strip
hypotheses for the operator norm.
-/

open Complex
open scoped ComplexConjugate

namespace Battery

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Conjugation by the exponential of a complex multiple of the generator. -/
noncomputable def expConj (H C : A) (z : ℂ) : A :=
  NormedSpace.exp ℂ (z • H) * C * NormedSpace.exp ℂ (z • (-H))

theorem expConj_entire (H C : A) : Differentiable ℂ (expConj H C) :=
  fun z => (((hasDerivAt_exp_smul_const H z).mul_const C).mul
    (hasDerivAt_exp_smul_const (-H) z)).differentiableAt

theorem expConj_deriv (H C : A) : deriv (expConj H C) 0 = H * C - C * H := by
  have hd := (((hasDerivAt_exp_smul_const H (0 : ℂ)).mul_const C).mul
    (hasDerivAt_exp_smul_const (-H) (0 : ℂ))).deriv
  simpa only [expConj, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg,
    sub_eq_add_neg] using hd

theorem expConj_add (H C : A) (x u : ℂ) :
    expConj H C (x + u) = expConj H (expConj H C x) u := by
  have hleft : NormedSpace.exp ℂ ((x + u) • H) =
      NormedSpace.exp ℂ (u • H) * NormedSpace.exp ℂ (x • H) := by
    rw [add_comm x u, add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left u).smul_right x)
  have hright : NormedSpace.exp ℂ ((x + u) • (-H)) =
      NormedSpace.exp ℂ (x • (-H)) * NormedSpace.exp ℂ (u • (-H)) := by
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl (-H)).smul_left x).smul_right u)
  unfold expConj
  rw [hleft, hright]
  simp only [mul_assoc]

variable [StarRing A] [StarModule ℂ A] [CStarRing A]
variable {H C : A}

theorem expConj_isometry (hH : IsSelfAdjoint H) (C : A) {u : ℂ} (hu : u.re = 0) :
    ‖expConj H C u‖ = ‖C‖ := by
  have hskew : u ∈ skewAdjoint ℂ := by
    rw [skewAdjoint.mem_iff, Complex.star_def]
    exact Complex.ext (by simp [hu]) (by simp)
  have hp := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ℂ
    (hH.smul_mem_skewAdjoint hskew)
  have hm := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ℂ
    (hH.neg.smul_mem_skewAdjoint hskew)
  unfold expConj
  rw [CStarRing.norm_mul_mem_unitary _ hm, CStarRing.norm_mem_unitary_mul _ hp]

omit [CompleteSpace A] in
theorem expConj_star (hH : IsSelfAdjoint H) (hC : IsSelfAdjoint C) (r : ℝ) :
    star (expConj H C (r : ℂ)) = expConj H C (-(r : ℂ)) := by
  simp only [expConj, star_mul, NormedSpace.star_exp, star_smul, star_neg, hH.star_eq,
    hC.star_eq, Complex.star_def, conj_ofReal, neg_smul, smul_neg, neg_neg, mul_assoc]

/-- For paired arguments `z` and `-conj z` the same imaginary translation occurs on both
sides. The operator norm is invariant under the corresponding unitary conjugation. -/
theorem expConj_orbit (hH : IsSelfAdjoint H) (hC : ‖C‖ ≤ 1) : OrbitBounds (expConj H C) where
  entire := expConj_entire H C
  base := by simpa only [expConj, zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using hC
  vertical z := by
    let u := z - (z.re : ℂ)
    have hu : u.re = 0 := by simp [u]
    have hz : z = (z.re : ℂ) + u := by unfold u; abel
    calc
      ‖expConj H C z‖ = ‖expConj H C ((z.re : ℂ) + u)‖ := congrArg (fun w => ‖expConj H C w‖) hz
      _ = _ := by rw [expConj_add, expConj_isometry hH _ hu]
  paired z := by
    let u := z - (z.re : ℂ)
    have hu : u.re = 0 := by simp [u]
    have hp : z = (z.re : ℂ) + u := by unfold u; abel
    have hm : -conj z = -(z.re : ℂ) + u :=
      Complex.ext (by simp [u]) (by simp [u])
    calc
      ‖expConj H C z - expConj H C (-conj z)‖ =
          ‖expConj H C ((z.re : ℂ) + u) - expConj H C (-(z.re : ℂ) + u)‖ := by
        rw [← hp, ← hm]
      _ = ‖expConj H (expConj H C (z.re : ℂ) - expConj H C (-(z.re : ℂ))) u‖ := by
        rw [expConj_add, expConj_add]
        simp only [expConj, mul_sub, sub_mul]
      _ = _ := expConj_isometry hH _ hu

end Battery
