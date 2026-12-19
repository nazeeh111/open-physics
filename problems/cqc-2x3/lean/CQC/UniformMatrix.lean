import CQC.CentralMatrix
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

/-!
Matrix algebra for the moment estimate and the positive perturbations.
All entries are complex. The factors are supported on the first two
coordinates, so they leave any zero third probability untouched.
-/

noncomputable section
namespace CQC.UniformMatrix
open Matrix
open scoped Matrix ComplexOrder
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ

def symmProd (U V : Mat) := U*V + V*U

theorem associator (T V U : Mat) :
    symmProd (symmProd T V) U - symmProd T (symmProd U V) =
    V*(T*U-U*T) - (T*U-U*T)*V := by
  unfold symmProd
  noncomm_ring

def cyc (T : Mat) := T 0 1+T 1 2+T 2 0

def correction (u v : ℝ) (z : ℂ) : Mat :=
  !![(u:ℂ), -z, 0; -star z, (v:ℂ), 0; 0, 0, 0]

def factor (a b c : ℝ) (w : ℂ) : Mat :=
  !![(a:ℂ), 0, 0; -((b:ℂ)*star w), (c:ℂ), 0; 0, 0, 0]

theorem cancellation (T : Mat) (u v : ℝ) :
    cyc (T + correction u v (cyc T)) = 0 := by
  simp [cyc, correction]
  ring

theorem support (T : Mat) (u v : ℝ) :
    (T + correction u v (cyc T)) 2 2 = T 2 2 := by
  simp [correction]

theorem gram (a b c : ℝ) (w : ℂ) (hw : w * star w = 1) :
    correction (a^2) (b^2+c^2) ((↑(a*b):ℂ)*w) =
      factor a b c w * (factor a b c w)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [correction, factor, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    try ring1
  all_goals
    simp only [Complex.star_def] at hw
    linear_combination - (b:ℂ)^2 * hw

/-- Polar form without division at zero. -/
theorem phase (z : ℂ) : ∃ w : ℂ, w * star w = 1 ∧ (↑‖z‖:ℂ)*w = z := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  have h : (↑‖z‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  refine ⟨z / (↑‖z‖:ℂ), ?_, mul_div_cancel₀ _ h⟩
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  field_simp
  ring

theorem small (z : ℂ) {d : ℝ} (hd : 0 < d) (hz : ‖z‖ ≤ d) :
    (correction d d z).PosSemidef := by
  obtain ⟨w,hw,eq⟩ := phase z
  let a := Real.sqrt d
  let b := ‖z‖/a
  have ha : 0 < a := Real.sqrt_pos.mpr hd
  have ha₂ : a^2 = d := Real.sq_sqrt hd.le
  have hab : a*b = ‖z‖ := mul_div_cancel₀ _ ha.ne'
  have hb : 0 ≤ d-b^2 := by
    have hi : ‖z‖^2 ≤ d^2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    apply le_of_mul_le_mul_left _ hd
    rw [← hab,mul_pow,ha₂] at hi
    linarith only [hi]
  let c := Real.sqrt (d-b^2)
  have hc : b^2+c^2 = d := by
    unfold c
    rw [Real.sq_sqrt hb]
    ring
  have h := gram a b c w hw
  rw [ha₂,hc,hab,eq] at h
  exact h.symm ▸ posSemidef_self_mul_conjTranspose (factor a b c w)

theorem large (z : ℂ) :
    (correction (2*‖z‖) (‖z‖/2) z).PosSemidef := by
  obtain ⟨w,hw,eq⟩ := phase z
  let a := Real.sqrt (2*‖z‖)
  have ha : a^2 = 2*‖z‖ := Real.sq_sqrt (by positivity)
  have hb : (a/2)^2 + 0^2 = ‖z‖/2 := by linarith only [ha]
  have hab : a*(a/2) = ‖z‖ := by linarith only [ha]
  have h := gram a (a/2) 0 w hw
  rw [ha,hb,hab,eq] at h
  exact h.symm ▸ posSemidef_self_mul_conjTranspose (factor a (a/2) 0 w)

theorem path (a b c : ℝ) :
    (a-(a+b+c)/3)^2+(b-(a+b+c)/3)^2+(c-(a+b+c)/3)^2 ≤
    (a-b)^2+(b-c)^2 := by
  linarith only [sq_nonneg (a-2*b+c)]

/-- Variational estimates add for a split input pair, even for
singular quadratic forms. This implication does not assume an optimizer. -/
theorem add_cost {α : Type*} (f g u v : α → ℝ) (s t : ℝ)
    (hf : ∀ x, 2*f x-u x ≤ s) (hg : ∀ x, 2*g x-v x ≤ t) :
    ∀ x, 2*(f x+g x)-(u x+v x) ≤ s+t := by
  intro x
  linarith only [hf x,hg x]

end CQC.UniformMatrix
