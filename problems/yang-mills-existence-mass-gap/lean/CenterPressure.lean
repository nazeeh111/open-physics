import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite components of the Wilson pressure comparisons.
Matrix identities here are algebraic. The thermodynamic limits, analytic
integration by parts and identification of the field laws are separate. -/

namespace CenterPressure

/-- Algebra of the differentiated regularized inverse for a rectangular
plaquette matrix. M is the inverse regularized Gram, K is the adjoint
of J, and E and F represent the two derivatives. -/
theorem inverse_variation {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (M : Matrix n n ℝ) (J E : Matrix m n ℝ) (K F T : Matrix n m ℝ)
    (ht : M*K = T) :
    M*(F-(F*J+K*E)*T) = M*F*(1-J*T) - T*E*T := by
  subst T
  simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_assoc]
  exact sub_add_eq_sub_sub _ _ _

/-- The resolvent difference factors through the original perturbation. -/
theorem resolvent {n : Type*} [Fintype n] [DecidableEq n]
    (A B U V : Matrix n n ℝ) (hu : A*U = 1) (hv : V*B = 1) :
    V-U = V*(A-B)*U := by
  rw [Matrix.mul_sub, Matrix.sub_mul, hv, Matrix.one_mul, Matrix.mul_assoc,
      hu, Matrix.mul_one]

/-- The regularized projection eigenvalue is a contraction. -/
theorem projection_ratio (s δ : ℝ) (hs : 0 ≤ s) (hd : 0 < δ) :
    0 ≤ s/(s+δ) ∧ s/(s+δ) ≤ 1 := by
  have hh := add_pos_of_nonneg_of_pos hs hd
  exact ⟨div_nonneg hs hh.le, (div_le_iff₀ hh).mpr (by linarith)⟩

/-- Equality of a total lower bound forces all individual equalities. -/
theorem trace_saturation {I : Type*} (s : Finset I) (v p : I → ℝ)
    (h : ∀ i ∈ s, p i ≤ v i)
    (ht : (∑ i ∈ s, v i) ≤ ∑ i ∈ s, p i) :
    ∀ i ∈ s, p i = v i := by
  intro i hi
  apply le_antisymm (h i hi)
  apply le_of_not_gt
  intro hl
  exact (not_lt_of_ge ht) (Finset.sum_lt_sum h ⟨i, hi, hl⟩)

/-- Summing the six diagonal curl multipliers at nonzero momentum. -/
theorem curl_symbol (a b c d : ℝ) (h : a+b+c+d ≠ 0) :
    (a+b)/(a+b+c+d)+(a+c)/(a+b+c+d)+(a+d)/(a+b+c+d)+
    (b+c)/(a+b+c+d)+(b+d)/(a+b+c+d)+(c+d)/(a+b+c+d) = 3 := by
  field_simp
  ring

/-- The two direction classes deviate by equal and opposite amounts. -/
theorem orientation (t : ℝ) :
    2*(1-t)/3 = 1/2+(2/3)*(1/4-t) ∧
    (1+2*t)/3 = 1/2-(2/3)*(1/4-t) := by
  constructor <;> ring

/-- Sharpened singular-value bound for the link vector field. -/
theorem inverse_singular (s δ : ℝ) (hs : 0 ≤ s) (hd : 0 < δ) :
    s/(s+δ)^2 ≤ 1/(4*δ) := by
  have hh := pow_pos (add_pos_of_nonneg_of_pos hs hd) 2
  rw [div_le_div_iff₀ hh (by linarith : 0 < 4*δ)]
  nlinarith [sq_nonneg (s-δ)]

/-- The coefficient difference is strictly positive at every order m≥2. -/
theorem response_pos (a d : ℝ) (hd : 0 < d) (ha : d ≤ a) (m : ℕ) :
    0 < 3*((a+d)^(m+2)+(a-d)^(m+2)-2*a^(m+2)) := by
  have hp : 0 < a := lt_of_lt_of_le hd ha
  induction m with
  | zero =>
    change 0 < 3*((a+d)^2+(a-d)^2-2*a^2)
    nlinarith [sq_pos_of_pos hd]
  | succ m ih =>
    have hpow : (a-d)^(m+2) ≤ (a+d)^(m+2) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hrest := mul_le_mul_of_nonneg_left hpow hd.le
    have hstep := mul_pos hp ih
    rw [show m.succ+2=m+2+1 by omega, pow_succ, pow_succ (a-d), pow_succ a]
    nlinarith

/-- Quadratic coefficient of the two scalar variances after bulk subtraction. -/
theorem response_two (a d : ℝ) :
    3*((a+d)^2+(a-d)^2-2*a^2) = 6*d^2 := by ring

/-- The adjoint-Casimir contribution cancels when metrics agree. -/
theorem casimir_response (b c A q₁ q₂ d : ℝ) (hb : 0 < b) (hc : 0 < c) :
    6*d^2*((3*q₂-A*(c*b)/2)/c - (3*q₁-A*b/2))/24 =
      (3*b/4)*d^2*(q₂/(c*b)-q₁/b) := by
  field_simp
  ring

/-- The two adjacent and the one crossed contraction. -/
theorem contractions (C A : ℝ) :
    C^2+C^2+C*(C-A/2) = 3*C^2-A*C/2 := by ring

/-- Relative response of a cylinder with central holonomy in the power mixture. -/
theorem tensor_central (b d γ : ℝ) :
    γ/4*(3*((b*d)^2+2*b*d^2) + 3*((b*(-d))^2+2*b*(-d)^2)) =
       (3/2)*γ*b*(b+2)*d^2 := by ring

/-- The lower-degree terms disappear under the interpolation weights. -/
theorem interpolation_cancel {I : Type*} (s : Finset I) (a l f : I → ℝ)
    (δ v : ℝ) (hv : (∑ i ∈ s, l i * f i) = v) :
    (∑ i ∈ s, (a i - δ*l i)*f i) + δ*v = ∑ i ∈ s, a i * f i := by
  simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hv]
  ring

/-- The product rule forces the derivative exponent at most j/2. -/
theorem chain_power (r l j : ℕ) (h : 2*r ≤ j+l) :
    2*r-l ≤ j := by omega

/-- A small positive perturbation at the two comparison scales
dominates both errors when the coefficients are separated. -/
theorem strict_decrease (f g base c C δ ε : ℝ)
    (hp : 0 < ε) (hl : base + c*ε - δ ≤ f)
    (hu : g ≤ base + C*ε + δ)
    (hc : C < c) (he : δ ≤ (c-C)*ε/4) :
    g < f := by
  nlinarith [mul_pos (sub_pos.mpr hc) hp]

end CenterPressure

#print axioms CenterPressure.inverse_variation
#print axioms CenterPressure.resolvent
#print axioms CenterPressure.projection_ratio
#print axioms CenterPressure.trace_saturation
#print axioms CenterPressure.curl_symbol
#print axioms CenterPressure.orientation
#print axioms CenterPressure.inverse_singular
#print axioms CenterPressure.response_pos
#print axioms CenterPressure.response_two
#print axioms CenterPressure.casimir_response
#print axioms CenterPressure.contractions
#print axioms CenterPressure.tensor_central
#print axioms CenterPressure.interpolation_cancel
#print axioms CenterPressure.chain_power
#print axioms CenterPressure.strict_decrease
