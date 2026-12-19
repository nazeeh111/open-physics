import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar and finite Hilbert-space steps for "Momentum differences
outside a slab and shifted Wilson heat traces".  The analytic
continuations, the transfer estimates and the physical input on
exterior matrix elements are outside the scope of this file.
-/

open scoped BigOperators
namespace RelativeThermal

/-- A contraction on a complementary tensor factor has the
fidelity scale.  This is the scalar implication needed to kill
a Gram entry once the overlap estimate is available. -/
theorem no_entry (c d f : ℝ) (h : |c| ≤ d*f) (hf : f=0) :
    c=0 := by
  rw [hf,mul_zero] at h
  exact abs_nonpos_iff.mp h

/-- The frequency in the relative test is charged against both
energies.  The common scalar phase in the upper half-plane
cancels the remaining error. -/
theorem cancel_defect (x y p e₁ e₂ b : ℝ)
    (hy : 0 ≤ y) (hp : p ≤ e₁+e₂+b) :
    -x*(e₁+e₂)+y*p-b*y ≤ -(x-y)*(e₁+e₂) := by
  linarith only [mul_le_mul_of_nonneg_left hp hy]

theorem surface_cost (d L z m c : ℝ)
    (hL : 0<L) (h : m ≤ c*L^2+(1-d/L)*z) :
    m/L^3 ≤ c/L+(1-d/L)*(z/L^3) := by
  calc
    _ ≤ (c*L^2+(1-d/L)*z)/L^3 :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp; ring

theorem cap_cost (t E a V : ℝ)
    (ht : 1 ≤ t) (hE : a*V ≤ E) :
    -t*E ≤ -(t-1)*a*V-E := by
  linarith only [mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr ht)]

/-- Controlling a column by its projections on a maximal-volume
basis and the uniform output error. -/
theorem column_cost (value d m c : ℝ)
    (h : value^2 ≤ m*d + (1+m)*d*c)
    (hd : 0 ≤ d) (hm : 0 ≤ m) (hc : 1 ≤ c) :
    value^2 ≤ (1+2*m)*d*c := by
  linarith only [h,mul_le_mul_of_nonneg_left hc (mul_nonneg hm hd)]

theorem rank_cost (A r E c : ℝ)
    (hE : 0 ≤ E) (hc : 16*r ≤ c) :
    2*(A+r*E)-c*E ≤ 2*A-7*c*E/8 := by
  linarith only [mul_le_mul_of_nonneg_right hc hE]

theorem dimension_cost (r m V A L δ : ℝ)
    (hV : 0 ≤ V) (h : 4*r*m ≤ δ/2) (hA : A*L^2 ≤ δ*V/2) :
    4*r*(m*V)+A*L^2 ≤ δ*V := by
  linarith only [hA,mul_le_mul_of_nonneg_right h hV]

theorem error_budget (x y z : ℝ) (hz : 0 ≤ z)
    (hx : x ≤ z/4) (hy : y ≤ z/4) : x+y ≤ z := by
  linarith

/-- The common unit vector tests every weighted column with value one. -/
theorem gram_lower {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (z : ι → ℝ) (u : κ → ℝ) (A : ι → κ → ℝ)
    (hu : ∑ k ∈ t, (u k)^2 = 1)
    (hA : ∀ i ∈ s, ∑ k ∈ t, u k * A i k = 1) :
    (∑ i ∈ s, z i)^2 ≤ ∑ k ∈ t, (∑ i ∈ s, z i*A i k)^2 := by
  have hfirst : (∑ k ∈ t, u k * ∑ i ∈ s, z i*A i k) = ∑ i ∈ s, z i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i hi
    calc
      _ = z i * ∑ k ∈ t, u k*A i k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        ring
      _ = z i := by rw [hA i hi, mul_one]
  have h := Finset.sum_mul_sq_le_sq_mul_sq t u (fun k => ∑ i ∈ s, z i * A i k)
  rw [hfirst,hu,one_mul] at h
  exact h

theorem sector_loss {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∑ i ∈ s, p i=1) :
    (1 : ℝ) ≤ (s.card : ℝ) * ∑ i ∈ s, (p i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) p
  simpa [hp] using h

theorem curve_height (r y : ℝ) (hr : 0 ≤ r)
    (hy : r^2+y^2=1) :
    1-r ≤ y^2 := by
  have hu : r ≤ 1 := by nlinarith [sq_nonneg y]
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hu)]

theorem curve_radius (h r c y : ℝ)
    (hy : r^2+y^2=1) :
    (h+c*r)^2+(c*y)^2 = h^2+2*c*r*h+c^2 := by
  have h1 := congrArg (fun a : ℝ => c^2*a) hy
  dsimp only at h1
  linarith only [h1]

theorem origin_split (C V : ℝ) (hV : 0 < V) :
    (C*V^2*(1/V^2)+2*(1/V^4)*V^2)/(2*V) =
    C/(2*V)+1/V^3 := by
  field_simp
  ring

theorem exchange_parameters :
    (1 - 9/32 + (71/256)/2:ℝ) = 439/512 ∧
       (9/32 - 71/256:ℝ) = 1/256 := by norm_num

theorem exchange_radius (x r : ℝ)
    (hr : (1+x^2)*r=1-x^2) :
    (1+x^2)*(9/32 - (71/256)*(1+x^2)/2 + 439/512*r) =
     (1+x^2)*(1-x^2*(71/512)) - (439/256)*x^2 := by
  linarith only [hr]

theorem exchange_gain :
    ((-23539659575275578:ℝ)+23272235979864735) /
        (1024*2^48) < -1/2000 := by norm_num

theorem radial_gain :
    ((-1157081092719007453748022:ℝ)+1136224682868781891266965) /
        (256*2^74) < -1/250 := by norm_num

#print axioms no_entry
#print axioms cancel_defect
#print axioms surface_cost
#print axioms cap_cost
#print axioms column_cost
#print axioms rank_cost
#print axioms dimension_cost
#print axioms error_budget
#print axioms gram_lower
#print axioms sector_loss
#print axioms curve_height
#print axioms curve_radius
#print axioms origin_split
#print axioms exchange_parameters
#print axioms exchange_radius
#print axioms exchange_gain
#print axioms radial_gain

end RelativeThermal
