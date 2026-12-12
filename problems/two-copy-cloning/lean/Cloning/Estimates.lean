import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Bounds on real inner products. Complex spaces enter by restriction of scalars.
The Pauli decomposition and the Bell contractions supplying the input identities
are described in the paper. -/
namespace Cloning

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complete the squares for the two Pauli tests. -/
theorem squareEstimate (X Y u v l : E) :
    0 ≤ 7/16 * ‖X‖^2 + ⟪X,u⟫/2 + ‖u‖^2/2 +
      5/48 * ‖Y‖^2 - ⟪Y,v⟫/6 + ‖v‖^2/6 + 2 * ⟪Y,l⟫ + 19 * ‖l‖^2 := by
  have a := sq_nonneg ‖X + (2:ℝ) • u‖
  have b := sq_nonneg ‖Y - (2:ℝ) • v‖
  have c := sq_nonneg ‖Y + (19:ℝ) • l‖
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at a c
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at b
  linarith only [a,b,c,sq_nonneg ‖X‖,sq_nonneg ‖Y‖]

/-- The anticommutator and two reflection identities give this scalar reduction.
Here Z is the sum of three squared norms from the Pauli coefficient differences. -/
theorem pauliReduction (X Y u v : E) (mX mu Z : ℝ)
    (href : 4 * mu = ‖u‖^2 + ‖v‖^2)
    (hexp : -4 * mu - 4 * mX + ‖u+X‖^2 =
        -2 * mX + ⟪X,u⟫ + ⟪Y,v⟫ - Z)
    (hcoeff : ‖Y+v‖^2 ≤ 3*Z) :
    -mX ≤ -‖X‖^2/2 - ⟪X,u⟫/2 - ‖Y‖^2/6 + ⟪Y,v⟫/6 + ‖v‖^2/3 := by
  rw [norm_add_sq_real, real_inner_comm X u] at hexp
  rw [norm_add_sq_real] at hcoeff
  linarith only [href,hexp,hcoeff]

theorem threeAxes (a b c : E) :
    ‖a+b+c‖^2 ≤ 3*(‖a‖^2 + ‖b‖^2 + ‖c‖^2) := by
  have ab := sq_nonneg ‖a-b‖
  have ac := sq_nonneg ‖a-c‖
  have bc := sq_nonneg ‖b-c‖
  rw [norm_sub_sq_real] at ab ac bc
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
  linarith only [ab,ac,bc]

theorem twoContractions (p q u v l : E) (hu : ‖u‖ ≤ ‖l‖) (hv : ‖v‖ ≤ ‖l‖) :
    (‖p+u‖^2 + ‖q-v‖^2)/10 ≤ (‖p+q‖^2 + ‖p-q‖^2)/16 + ‖l‖^2 := by
  have a := sq_nonneg ‖p - (4:ℝ) • u‖
  have b := sq_nonneg ‖q + (4:ℝ) • v‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at a
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at b
  simp only [norm_add_sq_real, norm_sub_sq_real]
  linarith only [a,b,pow_le_pow_left₀ (norm_nonneg u) hu 2, pow_le_pow_left₀ (norm_nonneg v) hv 2]

theorem pauliEstimate (X Y u v l : E) (mX mu Z mass loss : ℝ)
    (href : 4 * mu = ‖u‖^2 + ‖v‖^2)
    (hexp : -4 * mu - 4 * mX + ‖u+X‖^2 =
        -2 * mX + ⟪X,u⟫ + ⟪Y,v⟫ - Z)
    (hcoeff : ‖Y+v‖^2 ≤ 3*Z)
    (hmass : mass/10 ≤ (‖X‖^2 + ‖Y‖^2)/16 + ‖l‖^2)
    (hloss : loss ≤ -mX - 2*⟪Y,l⟫ + 2*‖l‖^2) :
    loss + mass/10 ≤ (‖u‖^2+‖v‖^2)/2 + 22*‖l‖^2 := by
  linarith only [pauliReduction X Y u v mX mu Z href hexp hcoeff,
    squareEstimate X Y u v l, hmass, hloss]

/-- Projection loss in one of the four trace terms. -/
theorem transferLoss (H f p : E) (t : ℝ)
    (hproj : ⟪H,f⟫ = ‖f‖^2)
    (hpos : ‖H‖^2 + ⟪H,p⟫ - 2*⟪H,f⟫ - 2*⟪f,p⟫ ≤ t) :
    ‖H‖^2 + ⟪H,p⟫ - 12*‖f‖^2 - ‖p‖^2/10 ≤ t := by
  have h := sq_nonneg ‖(10:ℝ) • f - p‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  linarith only [h,hpos,hproj]

/-- The endpoint defects cover the four single-test defects. -/
theorem totalTrace (n e d T δ loss mass g : ℝ)
    (cover : δ ≤ e + d - g)
    (pauli : loss + mass/10 ≤ 4*δ + 11*g)
    (transfer : 2*n - loss - 12*e - mass/10 ≤ T) :
    2*n - T ≤ 16*e + 4*d + 7*g := by
  linarith only [cover,pauli,transfer]

end Cloning
