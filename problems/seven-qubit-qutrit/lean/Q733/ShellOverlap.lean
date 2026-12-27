import Q733.AxisCertificate
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact implications of the displayed coefficient bounds. The finitely
many integer coefficient expansions are performed by the standalone
verifiers. These lemmas do not assume positivity of the signed residual. -/
namespace Q733.ShellOverlap
noncomputable section
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1600000

theorem application {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (r x : ι → ℝ) (w probe : κ → ℝ) (f u lim : ℝ)
    (id : 2^89 * f - u + ∑ j ∈ T, w j * probe j = ∑ i ∈ S, r i * x i)
    (hx : ∀ i ∈ S, |x i| ≤ 1)
    (hw : ∀ j ∈ T, 0 ≤ w j) (hp : ∀ j ∈ T, 0 ≤ probe j)
    (hb : u + ∑ i ∈ S, |r i| < lim * 2^89) :
    f < lim := by
  have nn : 0 ≤ ∑ j ∈ T, w j * probe j :=
    sum_nonneg fun j hj => mul_nonneg (hw j hj) (hp j hj)
  apply AxisCertificate.triangle S x r lim u (2^89) f (by norm_num) hx _ hb
  linarith only [id,nn]

theorem margins :
    (103818605268477685299937280:ℝ) + 2854422462226753443 < (167729/10^6)*2^89 ∧
    (74036331714916542389944320:ℝ) + 10661982348794485139 < (119613/10^6)*2^89 := by
  norm_num

theorem closest_component (p a b : ℝ) (hp : 0 < p)
    (unit : a^2 = p) (limit : a^2+b^2 ≤ p) :
    a ≠ 0 ∧ b = 0 := by
  constructor
  · intro h
    rw [h] at unit
    linarith
  · by_contra h
    linarith [sq_pos_of_ne_zero h]

theorem first_layer (p n q r s : ℝ) (hn : 0 ≤ n)
    (test : ∀ t : ℝ, 0 < t → t ≤ 1 → p+t*q+t^2*r ≤ p*(1+t*n)+t^2*s) :
    q ≤ p*n := by
  by_contra! bad
  let d := q-p*n
  have hd : 0 < d := sub_pos.mpr bad
  let h := |s-r|+d
  have hh : 0 < h := add_pos_of_nonneg_of_pos (abs_nonneg _) hd
  have lt : s-r < h := lt_add_of_le_of_pos (le_abs_self _) hd
  have one : d/h ≤ 1 := (div_le_one hh).mpr (le_add_of_nonneg_left (abs_nonneg _))
  have pos := div_pos hd hh
  have u : (d/h)*(s-r) < d := by
    calc
      _ < (d/h)*h := mul_lt_mul_of_pos_left lt pos
      _ = _ := div_mul_cancel₀ _ hh.ne'
  have v := mul_lt_mul_of_pos_left u pos
  have eq : d = q-p*n := rfl
  have r₀ := mul_nonneg pos.le hn
  nlinarith only [test (d/h) pos one,v,congrArg ((d/h)*·) eq,r₀]

theorem two_eigenvalues (p x y : ℝ) (hx : x ≤ p) (hy : y ≤ p) :
    x+y ≤ 2*p := by linarith

theorem equality_across_inputs (p q v : ℝ) (hv : 0 ≤ v) (frame : p+v ≤ q)
    (sat : p=q) : v=0 := by linarith

end
end Q733.ShellOverlap
