import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite Hilbert and scalar steps in "Recovering vacuum spectral data
from mixed thermal correlations". Real Hilbert pairings model the real
parts of complex ones. The word domains, analytic extension and lattice
estimates remain in the paper.
-/

namespace PhaseWords
open Finset
open scoped RealInnerProductSpace
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A zero sum of column vectors is preserved by equality of all pairings.
The diagonal pairings alone would be insufficient. -/
theorem gram_null {ι : Type*} (s : Finset ι) (x : ι → E) (y : ι → F)
    (h : ∀ i j, ⟪x i,x j⟫ = ⟪y i,y j⟫)
    (hx : ∑ i ∈ s, x i = 0) : ∑ i ∈ s, y i = 0 := by
  have he : ⟪∑ i ∈ s, x i,∑ i ∈ s, x i⟫ = ⟪∑ i ∈ s, y i,∑ i ∈ s, y i⟫ := by
    simp only [sum_inner, inner_sum, h]
  rw [hx, inner_zero_left, real_inner_self_eq_norm_sq] at he
  have hz : ‖∑ i ∈ s, y i‖ = 0 := by nlinarith
  exact norm_eq_zero.mp hz

/-- The graph estimate uses the Hilbert error and the uniform bound
on D*D of the error. The inputs represent vectors in the common domain. -/
theorem graph_accuracy (error image squared : E) (C ε : ℝ)
    (hadj : ⟪image,image⟫ = ⟪squared,error⟫)
    (hb : ‖squared‖ ≤ C) (hε : 0 < ε)
    (htol : C * ‖error‖ < ε^2) : ‖image‖ < ε := by
  have hi : ‖image‖^2 < ε^2 := calc
    _ = ⟪image,image⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪squared,error⟫ := hadj
    _ ≤ ‖squared‖ * ‖error‖ := real_inner_le_norm _ _
    _ ≤ C * ‖error‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ < _ := htol
  nlinarith

/-- After commuting the remote test past the local positive square
on the common domain, the two mixed vectors separate. -/
theorem remote_bound (X W Wdag : E → E) (v : E)
    (hX : ∀ x y, ⟪X x,y⟫ = ⟪x,X y⟫)
    (hW : ∀ x y, ⟪W x,y⟫ = ⟪x,Wdag y⟫)
    (hcomm : Function.Commute X W) :
    ‖X (W v)‖^2 ≤ ‖X (X v)‖ * ‖Wdag (W v)‖ := by
  have hid : ‖X (W v)‖^2 = ⟪X (X v),Wdag (W v)⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← hX, hcomm v, hcomm (X v), hW]
  rw [hid]
  exact real_inner_le_norm _ _

/-- The rational form uses x=exp(rapidity). Even on a null ray
one of the two coefficients stays strictly positive. -/
theorem boost_strict (E p x y : ℝ) (he : 0 < E)
    (hl : -E ≤ p) (hr : p ≤ E) (hx : 0 < x) (hy : x < y) :
    ((E+p)*x - (E-p)/x)/2 < ((E+p)*y - (E-p)/y)/2 := by
  have hy' : 0 < y := hx.trans hy
  have hd : 0 < y-x := by linarith
  have hs : 0 < (E+p)*x*y + (E-p) := by
    rcases eq_or_lt_of_le hr with h|h
    · subst p
      have hpos : 0 < (E+E)*x*y := by positivity
      linarith
    · have hge : 0 ≤ E+p := by linarith
      have hpos : 0 ≤ (E+p)*x*y := by positivity
      linarith
  field_simp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_pos hd hs]

/-- Passing from any positive point of a length-four cell to the
left endpoint loses at most eight in the dimensionless cubic estimate. -/
theorem density_cell (t x a b c : ℝ)
    (ht : 4 ≤ t) (hx : t ≤ x) (hspan : x ≤ t+4)
    (ha : 0 ≤ a) (hmono : a ≤ b) (hgood : c ≤ x^3*a) :
    c/8 ≤ t^3*b := by
  have hnon : 0 ≤ t := by linarith
  have hpow : x^3 ≤ (2*t)^3 := pow_le_pow_left₀ (hnon.trans hx) (by linarith) _
  nlinarith only [hgood, mul_le_mul_of_nonneg_right hpow ha,
    mul_le_mul_of_nonneg_left hmono (pow_nonneg hnon 3)]

#print axioms gram_null
#print axioms graph_accuracy
#print axioms remote_bound
#print axioms boost_strict
#print axioms density_cell
end PhaseWords
