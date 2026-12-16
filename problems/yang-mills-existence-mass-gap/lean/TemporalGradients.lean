import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Algebraic checks for the angular, conditional prediction and
two-link estimates. The finite angular lemma accepts arbitrary
quadrature data with the three moments used in the manuscript.
The measure, gauge, group and continuum arguments remain analytic.
-/

namespace TemporalGradients

theorem horizontal (u L Y : ℝ) :
    (1+u)/2*(L+Y) - (1+3*u)/2*(L+u*Y) =
    -u*L + (1-3*u^2)/2*Y := by
  ring

theorem endpoints (m d : ℝ) :
    2*((m-d)/2)^2 + 2*((m+d)/2)^2 = m^2 + d^2 := by
  ring

theorem angularDual {ι : Type*} (s : Finset ι) (w u c a : ι → ℝ)
    (d b L Y : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : ∑ i ∈ s, w i * (u i)^2 = 1/3)
    (hc : ∑ i ∈ s, w i * (c i)^2 = 1/5)
    (huc : ∑ i ∈ s, w i * u i * c i = 0)
    (hd : ∑ i ∈ s, w i * u i * a i = d)
    (hb : ∑ i ∈ s, w i * c i * a i = b) :
    2*(-L*d+Y*b) - (L^2/2 + Y^2/5) ≤
       (∑ i ∈ s, w i * (a i)^2) - d^2 := by
  have hpoly (i : ι) :
      w i * (a i - 3*d*u i - Y*c i)^2 =
        w i*(a i)^2 - (6*d)*(w i*u i*a i) -
        (2*Y)*(w i*c i*a i) + (9*d^2)*(w i*(u i)^2) +
        (6*d*Y)*(w i*u i*c i) + Y^2*(w i*(c i)^2) := by ring
  have hsum : 0 ≤ ∑ i ∈ s, w i * (a i - 3*d*u i - Y*c i)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  simp only [hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hu, hc, huc, hd, hb] at hsum
  nlinarith [sq_nonneg (2*d+L)]

theorem angularIncidence (L D x y h : ℝ)
    (hp : L+D=(x+y)/2) (hx : x≤12*h) (hy : y≤12*h) (hD : 0≤D) :
    L/2+D/5 ≤ 6*h := by
  linarith

theorem casimirGain (c σ m v : ℝ)
    (hc : 2*c*m*σ ≤ 7*(v-m)) :
    (1+2*c*σ/7)*m ≤ v := by
  linarith

theorem primitive (r β : ℝ) (hr : 0 < r) :
    β*(1/(r+r^2)-1/(r+1))=β*(1-r)/(r*(1+r)) := by
  have hrs : 0 < r + r^2 := by nlinarith [sq_nonneg r]
  field_simp
  ring

theorem contraction (A r β κ : ℝ) (hr : 0 < r) (hβ : 0 < β)
    (hκ : 0 ≤ κ)
    (h : κ*A^2/(2*(1+r)) ≤ β*(1-r)/(r*(1+r))) :
    r ≤ (1+A^2*κ/(2*β))⁻¹ := by
  have ht : 0 < 1 + A^2*κ/(2*β) :=
    add_pos_of_pos_of_nonneg (by norm_num)
      (div_nonneg (mul_nonneg (sq_nonneg _) hκ) (by linarith))
  have hp : 0 < 1+r := by linarith
  rw [← one_div, le_div_iff₀ ht]
  have h' := (div_le_div_iff₀ (mul_pos (show 0 < (2:ℝ) by norm_num) hp)
    (mul_pos hr hp)).mp h
  have ha : κ*A^2*r ≤ 2*β*(1-r) := by
    apply le_of_not_gt
    intro hf
    have hcross := mul_pos hp (sub_pos.mpr hf)
    linarith
  field_simp
  rw [div_le_iff₀ (show 0 < 2*β by linarith)]
  linarith

theorem gaussianCalibration (r : ℝ) (hr : 0 < r) (hu : r < 1) :
    1 + (2/(1+r))/(2*(r/(1-r^2))) = 1/r := by
  have h1 : 0 < 1+r := by linarith
  have h2 : 0 < 1-r^2 := by nlinarith
  field_simp
  ring

theorem gaussianBridge (r t : ℝ) (hr : 0 < r) (hu : r < 1)
    (ht : t ≤ 1) :
    (r/(1-(1-r)*t))/(r+r*(r+(1-r)*t)/(1-(1-r)*t)) = 1/(1+r) := by
  have h1 : 0 < 1+r := by linarith
  have h2 : 0 < 1-(1-r)*t := by nlinarith
  have h3 : r+r*(r+(1-r)*t)/(1-(1-r)*t) =
      r*(1+r)/(1-(1-r)*t) := by
    field_simp
    ring
  rw [h3]
  field_simp

theorem innovation (m a b p : ℝ) (hp : 0 < 1-p^2) :
    2*m*a ≤ m^2 - (b+p*m)^2 + b^2 + (a+p*b)^2/(1-p^2) := by
  field_simp
  rw [le_div_iff₀ hp]
  nlinarith [sq_nonneg (a+p*b-(1-p^2)*m)]

theorem skew (x y : ℝ) :
    (x-y)^2 + (y-x)^2 ≤ 4*(x^2+y^2) := by
  nlinarith [sq_nonneg (x+y)]

theorem twoLinks (S T W c β : ℝ) (hc : 0 < c) (hb : 0 ≤ β)
    (hW : W ≤ 12*S) (hT : c*(2*T-W) ≤ 24*β*W) :
    T ≤ 6*(1+24*β/c)*S := by
  field_simp
  rw [le_div_iff₀ hc]
  nlinarith [mul_nonneg (show 0 ≤ c+24*β by linarith)
    (sub_nonneg.mpr hW)]

theorem seam (a b z : ℝ) (hq : a^2+z = 1) (hb : b^2 ≤ z) :
    1-2*z ≤ a^2-b^2 := by
  linarith

end TemporalGradients

#print axioms TemporalGradients.horizontal
#print axioms TemporalGradients.endpoints
#print axioms TemporalGradients.angularDual
#print axioms TemporalGradients.angularIncidence
#print axioms TemporalGradients.casimirGain
#print axioms TemporalGradients.primitive
#print axioms TemporalGradients.contraction
#print axioms TemporalGradients.gaussianCalibration
#print axioms TemporalGradients.gaussianBridge
#print axioms TemporalGradients.innovation
#print axioms TemporalGradients.skew
#print axioms TemporalGradients.twoLinks
#print axioms TemporalGradients.seam
