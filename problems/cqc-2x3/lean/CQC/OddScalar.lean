import CQC.OddTrial

/-!
Scalar lower bounds after division by the squared qubit means.
All formulas after the monomial inequality are polynomial identities
or inequalities in the original coordinates, including zero columns.
-/

noncomputable section
namespace CQC.Odd

theorem inverse_log_support {x : ℝ} (hx : 0 < x) :
    1 - x⁻¹ ≤ Real.log x := by
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at a
  linarith

theorem mixed_power {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (a b : ℕ) :
    ((a:ℝ)+b+1)*s*t ≤
      s^(a+1)*t^(b+1)+(b:ℝ)*s+(a:ℝ)*t := by
  rcases hs.eq_or_lt with h|h
  · rw [← h]
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, zero_add]
    positivity
  rcases ht.eq_or_lt with g|g
  · rw [← g]
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, zero_add, add_zero]
    positivity
  have m := mul_le_mul_of_nonneg_left (inverse_log_support h)
    (show (0:ℝ) ≤ a by positivity)
  have n := mul_le_mul_of_nonneg_left (inverse_log_support g)
    (show (0:ℝ) ≤ b by positivity)
  have l := Real.log_le_sub_one_of_pos (show 0 < s^a*t^b by positivity)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at l
  have e : (a:ℝ)*(1-s⁻¹)+(b:ℝ)*(1-t⁻¹) ≤ s^a*t^b-1 := by linarith
  have q := mul_le_mul_of_nonneg_right e (mul_nonneg hs ht)
  have k : ((a:ℝ)*(1-s⁻¹)+(b:ℝ)*(1-t⁻¹))*(s*t) =
      (a:ℝ)*(s*t-t)+(b:ℝ)*(s*t-s) := by
    field_simp
    ring
  rw [k] at q
  rw [pow_succ, pow_succ]
  linarith

def minor (F J H D z u v : ℝ) : ℝ :=
  z^2*u^2*(F+J*u^2)+u^2*(H+D*u^2)*(v^2-z^2)

def tangentMinor (F J H D x z u v : ℝ) : ℝ :=
  minor F J H D z x z +
    z^2*(2*x*F+4*J*x^3)*(u-x)+2*z*x^2*(H+D*x^2)*(v-z)

def mixedTest (H D x z r a : ℝ) : ℝ :=
  x*z*(r+H+D*x^2)*a+z*r*a^2

theorem minor_expansion (F J H D x z r u v : ℝ) :
    minor F J H D z u v - tangentMinor F J H D x z u v -
    2*mixedTest H D x z r (u-x)*(v-z) =
    (F+J*(u^2+2*u*x+3*x^2))*(z*(u-x))^2 +
    2*(H+D*(u^2+u*x+x^2)-r)*u*(z*(u-x))*(v-z)+
    (H+D*u^2)*u^2*(v-z)^2 := by
  unfold tangentMinor minor mixedTest
  ring

theorem minor_lift {F J H D x z r u v p : ℝ}
    (hd : 0 < H+D*u^2)
    (h : (H+D*(u^2+u*x+x^2)-r)^2 ≤
      (F+J*(u^2+2*u*x+3*x^2)-p)*(H+D*u^2)) :
    p*z^2*(u-x)^2 + 2*mixedTest H D x z r (u-x)*(v-z) ≤
      minor F J H D z u v - tangentMinor F J H D x z u v := by
  rw [← le_sub_iff_add_le, minor_expansion]
  rw [mul_comm _ (H+D*u^2)] at h
  have g := cancelled_loss hd h u (z*(u-x)) (v-z)
  linarith

/-- The loss of the reciprocal tangent at the right endpoint. -/
theorem reciprocal_at {s m : ℝ} (h : 0 < s) (g : 0 < m) :
    (2-s/m)/m ≤ 1/s := by
  rw [div_le_div_iff₀ g h]
  field_simp
  rw [div_le_iff₀ g]
  nlinarith [sq_nonneg (s-m)]

theorem control_shift {g approximate interpolant scale errors : ℝ}
    (hi : 0 ≤ interpolant) (he : errors ≤ scale/20000)
    (ha : approximate - errors ≤ g)
    (hc : scale/4000 ≤ approximate - interpolant) :
    scale/5000 ≤ g := by linarith

theorem small_bits {x z a b n g : ℝ}
    (hn : z^2*a+x^2*b ≤ x^2*z^2*n)
    (h : x^2*z^2*(n/5000) ≤ 4*(Real.log 2*g)) :
    (z^2*a+x^2*b)/(20000*Real.log 2) ≤ g := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem reciprocal_minor {k p u v : ℝ} (hk : 0 < k) :
    2*p*u*v-p^2*k ≤ u^2*v^2/k := by
  rw [le_div_iff₀ hk]
  linarith [sq_nonneg (u*v-p*k)]

theorem reciprocal_remainder (p x z u v L N k : ℝ) :
    (2*p*u*v-p^2*(k-2*z*L*(u-z)-2*x*N*(v-x)-38*(u-z)^2))-
       ((2*p*z*x-p^2*k)+(2*p*x+2*p^2*z*L)*(u-z)+
          (2*p*z+2*p^2*x*N)*(v-x)) =
       2*p*(u-z)*(v-x)+38*p^2*(u-z)^2 := by ring

theorem cap_cost {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) (hu : q ≤ 11/10*p) :
    p^2 ≤ 38*p^2-30*q^2 := by
  have r : q^2 ≤ (11/10*p)^2 := by nlinarith
  linarith [sq_nonneg p]

theorem cap_bits {m x p a b g : ℝ}
    (hm : 93/100 ≤ m) (hu : m ≤ 1) (hx : 0 ≤ x)
    (hp : x ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 6/1000*m^2*a+p^2*b ≤ 2*(1+m^2/40)*(Real.log 2*g)) :
    (a+x^2*b)/(500*Real.log 2) ≤ g := by
  have m1 : (93/100:ℝ)^2 ≤ m^2 := by nlinarith
  have m2 : m^2 ≤ 1 := by nlinarith
  have h1 : 2*(1+m^2/40) ≤ 500*(6/1000)*m^2 := by linarith
  have h2 : 2*(1+m^2/40)*x^2 ≤ 500*p^2 := by
    have h3 : x^2 ≤ p^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right m2 (sq_nonneg x), sq_nonneg p]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1+m^2/40) by positivity)
  linarith [mul_le_mul_of_nonneg_right h1 ha, mul_le_mul_of_nonneg_right h2 hb]

end CQC.Odd
