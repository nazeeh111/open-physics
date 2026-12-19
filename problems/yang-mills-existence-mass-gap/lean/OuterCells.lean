import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Noncommutative identities and finite probability bounds in the
local spectral factor argument. Time differentiation, continuation,
operator estimates, phase matching and physical limits are on paper.
-/
namespace OuterCells

section Algebra

variable {R : Type*} [Ring R] [StarRing R]

/-- A left unitary changes the factor but leaves the right symbol unchanged. -/
theorem normalize (V Y : R) (h : star V * V = 1) :
    star (V*Y) * (V*Y) = star Y * Y := by
  rw [star_mul, mul_assoc, ← mul_assoc (star V), h, one_mul]

/-- Recovery of the prescribed derivative of Y* Y, using the left inverse. -/
theorem symbol_derivative (Y J P A : R)
    (hinv : J*Y = 1) (hp : star P+P = star J*A*J) :
    star (P*Y)*Y + star Y*(P*Y) = A := by
  calc
    _ = star Y * (star P+P) * Y := by rw [star_mul]; noncomm_ring
    _ = star (J*Y)*A*(J*Y) := by rw [hp, star_mul]; noncomm_ring
    _ = A := by rw [hinv, star_one, one_mul, mul_one]

/-- The logarithmic derivative uses the right inverse. -/
theorem real_part (Y J B : R) (hinv : Y*J = 1) :
    star J*(star B*Y + star Y*B)*J = star (B*J)+B*J := by
  calc
    _ = star (B*J)*(Y*J) + star (Y*J)*(B*J) := by
      rw [star_mul, star_mul]
      noncomm_ring
    _ = _ := by rw [hinv, star_one, one_mul, mul_one]

omit [StarRing R] in
theorem inverse_identity (Y J Z K : R) (hl : J*Y = 1) (hr : Z*K=1) :
    J-K = J*(Z-Y)*K := by
  rw [mul_sub, hl, sub_mul, one_mul, mul_assoc, hr, mul_one]

omit [StarRing R] in
theorem transition_error (Y Yv D Dv Uv : R) (hv : Uv*Yv = Dv) :
    Uv*Y-D = Uv*(Y-Yv)+(Dv-D) := by
  rw [mul_sub, hv]
  noncomm_ring

theorem one_site_loss (X Y : R) (h : star Y * Y = X) (Z : R) :
    star (Y*Z)*(Y*Z) = star Z*X*Z := by
  rw [star_mul, ← h]
  noncomm_ring

theorem product_weight (A B : R) (h : star B * (star A*A) = (star A*A)*star B) :
    star (A*B)*(A*B)=star A*A*(star B*B) := by
  rw [star_mul, mul_assoc, ← mul_assoc (star A), ← mul_assoc (star B), h, mul_assoc]

theorem reverse_cancellation (D U E : R) (hD : star D = D)
    (a : R) (ha : star a = a) (hc : a * (U*star U) = U*star U*a)
    (hu : D*U-U*D = a*U+E) :
    D*(U*star U)-(U*star U)*D = E*star U - U*star E := by
  have hd := congrArg star hu
  simp only [star_sub, star_add, star_mul, hD, ha] at hd
  calc
    _ = (D*U-U*D)*star U-U*(star U*D-D*star U) := by noncomm_ring
    _ = a*(U*star U) - U*star U*a + (E*star U-U*star E) := by
      rw [hu, hd]; noncomm_ring
    _ = _ := by rw [hc, sub_self, zero_add]

end Algebra

open Finset

theorem floor_bound (z δ f ℓ d : ℝ) (hz : 0 < z) (hd : 0 < d)
    (hf : 0 ≤ f) (hℓ : 0 ≤ ℓ) (hδ : δ ≤ z)
    (hs : δ ≤ f*z ∨ d ≤ 2*ℓ) :
    δ / z ≤ f + 2*ℓ/d := by
  rcases hs with h | h
  · exact le_trans ((div_le_iff₀ hz).mpr h) (le_add_of_nonneg_right (by positivity))
  · have a : δ/z ≤ 1 := (div_le_iff₀ hz).mpr (by simpa using hδ)
    have b : 1 ≤ 2*ℓ/d := (le_div_iff₀ hd).mpr (by simpa using h)
    exact a.trans (b.trans (le_add_of_nonneg_left hf))

theorem floor_aggregate {ι : Type*} (s : Finset ι) (x ℓ : ι → ℝ)
    (f d B : ℝ) (hd : 0 < d)
    (h : ∀ i ∈ s, x i ≤ f + 2*ℓ i/d)
    (hs : ∑ i ∈ s, ℓ i ≤ 2*B*(s.card : ℝ)) :
    ∑ i ∈ s, x i ≤ (s.card : ℝ)*(f + 4*B/d) := by
  apply (sum_le_sum h).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← mul_sum]
  apply (le_of_mul_le_mul_right _ hd)
  field_simp
  linarith

theorem retain (u v ε : ℝ) (hv : 0 ≤ v) (hu : 0 ≤ u) (hU : u ≤ 1)
    (hV : v ≤ 1) (he : 0 ≤ ε) (h : v-u ≤ ε) :
    v^2 - 2*ε ≤ u^2 := by
  have h1 := mul_le_mul_of_nonneg_right h (add_nonneg hv hu)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hV hU) he
  linarith only [h1,h2]

theorem floor_cost (n loss a ε : ℝ) (hn : 0 ≤ n) (he : ε ≤ 1/16)
    (hl : loss ≤ n*(1/64+4/256)) (h : a ≥ n-loss-2*n*ε) :
    n/2 ≤ a := by
  linarith only [mul_le_mul_of_nonneg_left he hn,h,hl,hn]

theorem reverse_cost (n ε c u v : ℝ) (hn : 0 ≤ n) (he : ε ≤ 1/192)
    (hc : c ≤ n/64) (hu : n/2 ≤ u) (hv : v/8 ≤ 3*n*ε+c) :
    n/4 ≤ u-v := by
  linarith only [mul_le_mul_of_nonneg_left he hn,hc,hu,hv,hn]

theorem sign_margin : (1:ℝ)/2+2*(1/2048) ≤ 1/2+(1/32)/16-(1/32)^2 := by
  norm_num

theorem cell_volume (s A D V : ℝ) (ha : 0 < A)
    (hd : 0 < D) :
    (A/D)^3 * V / (A/s)^3 = V * s^3 / D^3 := by
  field_simp
  ring

theorem cap_pressure (t s c b x y : ℝ) (hb : 0 < b)
    (hs : 0 < s) (hx : 0 ≤ x) (ht : t ≤ c/(2*b*s))
    (h : c*x - t*(b*s*x) ≤ y) : c*x/2 ≤ y := by
  have a := (le_div_iff₀ (by positivity : 0 < 2*b*s)).mp ht
  linarith only [mul_le_mul_of_nonneg_right a hx,h]

theorem band_margin (E s freq : ℝ) (hs : 0 < s) (hlo : 1/2 ≤ freq) (hhi : freq ≤ 1)
    (h : E < s/4 ∨ 5*s/4 < E) : s/4 ≤ |E-freq*s| := by
  rcases h with h | h
  · apply le_trans _ (neg_le_abs (E-freq*s))
    linarith only [h,mul_le_mul_of_nonneg_right hlo hs.le]
  · apply le_trans _ (le_abs_self (E-freq*s))
    linarith only [h,mul_le_mul_of_nonneg_right hhi hs.le]

theorem band_weight (x ε y z : ℝ) (he : ε ≤ 1/32) (hx : 7/8 ≤ x)
    (hy : x-ε ≤ y) (hz : y ≤ z+8*ε) : 1/2 ≤ z := by
  linarith only [he,hx,hy,hz]

#print axioms normalize
#print axioms symbol_derivative
#print axioms real_part
#print axioms inverse_identity
#print axioms transition_error
#print axioms one_site_loss
#print axioms product_weight
#print axioms reverse_cancellation
#print axioms floor_bound
#print axioms floor_aggregate
#print axioms retain
#print axioms floor_cost
#print axioms reverse_cost
#print axioms sign_margin
#print axioms cell_volume
#print axioms cap_pressure
#print axioms band_margin
#print axioms band_weight

end OuterCells
