import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite steps of "Local curvature and the low-energy Wilson transfer".
The conditional laws, differential identities, Green function estimates,
and infinite-dimensional transfer analysis are not formalized here.
-/
namespace PlaquetteScreening

/-- Algebra behind contracting both first-order bracket derivatives
against the same generator. The three-dimensional form uses the cross
product model with an arbitrary common normalization. -/
theorem bracket_contraction (a b c x y z u v w r t : ℝ) :
    a*(r*(b*z-c*y)+t*(v*c-w*b)) +
    b*(r*(c*x-a*z)+t*(w*a-u*c)) +
    c*(r*(a*y-b*x)+t*(u*b-v*a)) = 0 := by
  ring

/-- The diagonal of a coordinate curl takes two of the four equal
directional contributions to the scalar Green source. -/
theorem curl_diagonal (a b c d : ℝ) (hab : a = b)
    (hac : a = c) (had : a = d) (hs : a+b+c+d = 1) :
    a+b = 1/2 := by
  linarith only [hab,hac,had,hs]

/-- A pointwise bound keeping the deterministic weight degree at two.
The two alternatives for y avoid introducing y squared as a weight. -/
theorem clipped_sum (x y : ℝ) (hy : 0 ≤ y) :
    min (x+y) ((x+y)^2) ≤ 2*(x^2+y) := by
  rcases le_total y 1 with h|h
  · apply le_trans (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_right h hy
    linarith only [sq_nonneg (x-y),h1]
  · apply le_trans (min_le_left _ _)
    linarith only [sq_nonneg x,sq_nonneg (x-1),h]

theorem clipped_product (h u : ℝ)
    (hh : 0 ≤ h) (h1 : u ≤ 1) (hu : u ≤ h) :
    h*u ≤ min h (h^2) := by
  apply le_min
  · simpa using mul_le_mul_of_nonneg_left h1 hh
  · simpa [pow_two] using mul_le_mul_of_nonneg_left hu hh

/-- Contracting a centered residual twice by the Stein identity. -/
theorem second_stein (a b c e : ℝ)
    (h₁ : -e ≤ a-b ∧ a-b ≤ e)
    (h₂ : -e ≤ b-c ∧ b-c ≤ e)
    (h₃ : -e ≤ c ∧ c ≤ e) :
    -3*e ≤ a ∧ a ≤ 3*e := by
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

/-- Pointwise product estimate for the two conditional means. -/
theorem paired_error (x y : ℝ) :
    -(x^2+y^2)/2 ≤ x*y ∧ x*y ≤ (x^2+y^2)/2 := by
  constructor
  · linarith only [sq_nonneg (x+y)]
  · linarith only [sq_nonneg (x-y)]

/-- Powers in the conditional square argument for R = β^(1/4).
d, u and l denote exponents of δ, Rδ and R^(−3/2). -/
theorem bracket_powers (r d u l : ℝ) (hr : r = 1/4)
    (hd : d = (r-1)/2) (hu : u = r+d) (hl : l = -3*r/2) :
    6*u = 2*l ∧ 2*r+2*d-1/2 = 2*l ∧ r-1 = 2*l ∧
    2*d = 2*l ∧ d+u = -1/2 ∧ -3/2+l = -15/8 := by
  exact ⟨by linarith only [hr,hd,hu,hl], by linarith only [hr,hd,hl],
         by linarith only [hr,hl], by linarith only [hr,hd,hl],
         by linarith only [hr,hd,hu], by linarith only [hr,hl]⟩

/-- Large-coefficient contribution using only the 32nd moment. -/
theorem rare_tail (z a : ℝ) (ha : 0 < a) (hz : a ≤ z) :
    z^8 ≤ z^32 / a^24 := by
  apply (le_div_iff₀ (show 0 < a^24 by positivity)).mpr
  have h := pow_le_pow_left₀ ha.le hz 24
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ z^8 by positivity)
  linarith only [h']

/-- Downward induction in the conditional square estimate. -/
theorem nested_step (x y A c : ℝ) (ha : 1 ≤ A) (hy : y ≤ A)
    (hc : 2*c ≤ A^2) (h : x^2 ≤ (1+y)*x/4+c) : x ≤ A := by
  by_contra hbad
  have hA : A < x := lt_of_not_ge hbad
  have hx : 0 < x := by linarith only [ha,hA]
  have h1 := mul_lt_mul_of_pos_right
    (show 1+y < 2*x by linarith only [ha,hy,hA]) hx
  have h2 := mul_pos (sub_pos.mpr hA)
    (show 0 < x+A by linarith only [ha,hx])
  linarith only [h,hc,h1,h2]

theorem transfer_powers (r : ℝ) (hr : r = 1/6) :
    -3*r = -1/2 ∧ 3*r-1 = -1/2 := by
  constructor <;> linarith only [hr]

theorem optimal_transfer (r : ℝ) :
    -1/2 ≤ max (-3*r) (3*r-1) := by
  rcases le_total r (1/6) with h|h
  · exact le_trans (by linarith only [h] : (-1:ℝ)/2 ≤ -3*r) (le_max_left _ _)
  · exact le_trans (by linarith only [h] : (-1:ℝ)/2 ≤ 3*r-1) (le_max_right _ _)

/-- Keeping fourth powers of individual templates after multiplication. -/
theorem fourth_template (a b : ℝ) :
    2*a^2*b^2 ≤ a^4+b^4 ∧ 4*a*b^3 ≤ a^4+3*b^4 := by
  constructor
  · linarith only [sq_nonneg (a^2-b^2)]
  · have h := mul_nonneg (sq_nonneg (a-b))
      (show 0 ≤ (a+b)^2+2*b^2 by positivity)
    linarith only [h]

/-- The square of the first error controls both perturbative terms. -/
theorem squared_scale (x y : ℝ) :
    4*x*y ≤ (x+y)^2 ∧ (x+y)^2 ≤ 2*(x^2+y^2) := by
  constructor <;> linarith only [sq_nonneg (x-y)]

/-- The two costs in the second integration, after summing the
weights against the Green kernel of the original patch. -/
theorem derivative_cost (t u q : ℝ) (hu : 0 ≤ u) (ht : t ≤ u)
    (hq : q ≤ u^2) : t*u+q ≤ 2*u^2 := by
  linarith only [mul_le_mul_of_nonneg_right ht hu,hq]

theorem precision_fraction (s h t b : ℝ) (hh : 0 < h) (hb : 0 < b) :
    t/h^4 * (s^4/b^7) = t*s^4/(h^4*b^7) := by
  field_simp

theorem precision_powers :
    (4:ℝ)*(7/8)-7/2=0 ∧
    (4:ℝ)*(5/6)-7/2= -1/6 ∧
    (5:ℝ)/6-1/2=1/3 := by
  exact ⟨by ring, by ring, by ring⟩

#print axioms bracket_contraction
#print axioms curl_diagonal
#print axioms clipped_sum
#print axioms clipped_product
#print axioms second_stein
#print axioms paired_error
#print axioms bracket_powers
#print axioms rare_tail
#print axioms nested_step
#print axioms transfer_powers
#print axioms optimal_transfer
#print axioms fourth_template
#print axioms squared_scale
#print axioms derivative_cost
#print axioms precision_fraction
#print axioms precision_powers
end PlaquetteScreening
