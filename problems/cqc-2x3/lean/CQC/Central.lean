import CQC.Radial

/-!
Algebra in the qubit readout argument. The scalar lemmas are independent
of the trace-polynomial certificate. The final theorem takes the
information estimate and the certified inequality as explicit inputs.
-/

noncomputable section
namespace CQC.Central

/-- Tangent remainder of a product from the two one-variable tangents. -/
theorem product_tangent (a b u v h k : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ph : a+h ≤ u) (qk : b+k ≤ v) :
    a*b + h*b + k*a - |h*k| ≤ u*v := by
  by_cases ah : 0 ≤ a+h
  · have h₁ := mul_le_mul_of_nonneg_left qk ah
    have h₂ := mul_le_mul_of_nonneg_right ph hv
    linarith only [h₁,h₂, neg_le_abs (h*k)]
  by_cases bk : 0 ≤ b+k
  · have h₁ := mul_le_mul_of_nonneg_right ph bk
    have h₂ := mul_le_mul_of_nonneg_left qk hu
    linarith only [h₁,h₂,neg_le_abs (h*k)]
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ah) hb
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge bk) ha
  linarith only [h₁,h₂, mul_nonneg hu hv,mul_nonneg ha hb,abs_nonneg (h*k)]

/-- Curvature estimate used in the reciprocal tangent comparison. -/
theorem retain_quadratic (u v : ℝ) :
    3/10*(u^2+2/25*v^2) ≤
      (u^2+2/25*v^2)/3 - 171/10000*|u*v| := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (40*|u|-11*|v|), sq_abs u, sq_abs v,
    sq_nonneg v,mul_nonneg (abs_nonneg u) (abs_nonneg v)]

/-- Upper support for the reciprocal of a positive coefficient. -/
theorem reciprocal (m m₀ t q : ℝ)
    (hm : 0 < m) (h₀ : 0 < m₀) (ht : t < m₀)
    (h : m₀+t+q ≤ m) (hq : t^2 ≤ (m₀-t)*q) :
    1/m ≤ 1/m₀ - t/m₀^2 := by
  have hb : m₀^2 ≤ m*(m₀-t) := by
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.le), hq]
  have hpos : 0 < m₀^2 := sq_pos_of_pos h₀
  rw [show 1/m₀ - t/m₀^2 = (m₀-t)/m₀^2 by field_simp; ring]
  apply (div_le_div_iff₀ hm hpos).2
  linarith

/-- Perspective estimate controlling the unmeasured coordinate. -/
theorem perspective (m m₀ t y w : ℝ)
    (hm : 0 < m) (h₀ : 0 < m₀) (h : 1/m ≤ 1/m₀ - t/m₀^2) :
    2*y*m₀*w-y^2*m₀+y^2*t ≤ w^2*m := by
  have h₁ : y^2*m₀^2/m ≤ y^2*m₀-y^2*t := by
    calc
      _ = y^2*m₀^2 * (1/m) := by ring
      _ ≤ y^2*m₀^2 * (1/m₀ - t/m₀^2) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg y) (sq_nonneg m₀))
      _ = y^2*m₀-y^2*t := by field_simp; ring
  have h₂ := (div_le_iff₀ hm).mp h₁
  apply le_of_mul_le_mul_right _ hm
  linarith only [h₂,sq_nonneg (w*m-y*m₀)]

theorem quartic (s : ℝ) : 0 ≤ 2*s^4 - 4*s^3 - s^2 + 2*s + 9 := by
  by_cases hs : s ≤ 0
  · linarith only [sq_nonneg (s^2-1), sq_nonneg s, sq_nonneg (s+1),
      mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg s)]
  by_cases hu : s ≤ 2
  · linarith only [sq_nonneg (s*(s-1)), mul_nonneg (le_of_not_ge hs) (sub_nonneg.mpr hu),
      hu]
  have h : 0 ≤ s-2 := by linarith
  have id : 2*s^4 - 4*s^3 - s^2 + 2*s + 9 =
      2*(s-2)^4+12*(s-2)^3+23*(s-2)^2+14*(s-2)+9 := by ring
  rw [id]
  positivity

/-- The unbounded pair of normalized variables in the sixth-degree term. -/
theorem sixth (s t : ℝ) :
    0 ≤ s^4*t^2-1-4*(s-1)-2*(t-1)+2*(s-1)^2+2*(t-1)^2 := by
  have h : 0 < s^4+2 := by positivity
  apply le_of_mul_le_mul_right _ h
  linarith only [sq_nonneg ((s^4+2)*t-3),
    mul_nonneg (sq_nonneg (s-1)) (quartic s)]

/-- The extraction functional on the first three coefficients. -/
def extract (z a b c : ℝ) :=
  -(9:ℝ)/4*z*a + (3*b + 15/4*z*a - 9/4*z*c)/3 + (15/4*z*c)/5

theorem extraction (z a b c : ℝ) : extract z a b c = b-z*a := by
  unfold extract
  ring

/-- The positive-coefficient polynomial after evaluating the integral. -/
theorem cost (z : ℝ) (hz : 0 ≤ z) (hm : z ≤ 1/10) :
    3 + 18/5*z + 81/20*z^2 + 81/70*z^3 + 9/28*z^4 ≤ 3402/1000 := by
  linarith only [hm, pow_le_pow_left₀ hz hm 2, pow_le_pow_left₀ hz hm 3,
    pow_le_pow_left₀ hz hm 4]


/-- The cost from probing the resolvent and taking the mean norm. -/
def jordanCost : ℝ := (3402/1000)/(23/25)+(1+1/8)/(1-1/500)

/-- Available coefficient on the sum of skew informations. -/
def skewBudget : ℝ :=
  (1-1/500)/3-(3*(1/5)^2*(1+1/8)*(101/100)^2)/(4*(1-1/500))

theorem jordan_cost : jordanCost ≤ 483/100 := by
  norm_num [jordanCost]

theorem skew_budget :
    5/100 + 9/40*(1+1/15+1/100) ≤ skewBudget := by
  norm_num [skewBudget]

theorem real_tail :
    (2:ℝ)*(2/100)^2/(1-2/100)+2/(100*5*(1-1/100)) ≤ 49/10000 := by
  norm_num

theorem reserve (w s : ℝ) :
    245/1000000*w*s ≤ 16/1000000*w^2 + 98/100000*s^2 := by
  linarith only [sq_nonneg (w-8*s),sq_nonneg w,sq_nonneg s]

/-- The variance budget after pairing both measurement directions. -/
theorem combined_loss (w s : ℝ) :
    (1+8)*w^2/(18*100*(1-1/500)) +
      4/1000*w^2 + 2/100000*s^2 + 245/100000*w^2 +
      245/1000000*w*s ≤ 12/1000*w^2 + s^2/1000 := by
  have e : (1+8)*w^2/(18*100*(1-1/500)) = 5/998*w^2 := by ring
  rw [e]
  linarith only [reserve w s, sq_nonneg w]

/-- Finish the estimate given the paired entropy estimate and the
qutrit polynomial inequality. The weighted variance is w squared, the
loss reserve is s squared, k is the square of the Jordan term and r
is the sum of the two skew informations. -/
theorem gap_of_estimates (g w s b k r i₁ i₂ : ℝ)
    (hk : 0 ≤ k) (hr : 0 ≤ r)
    (h₁ : i₁ ≤ r/100) (h₂ : i₂ ≤ (1+1/15+1/100)*r)
    (hgram : 13/1000*w^2 ≤ b - 483/100*(1/5)^2*k + 5*i₁ + 9/40*i₂)
    (hent : b - jordanCost*(1/5)^2*k + skewBudget*r + s^2/1000 -
      ((1+8)*w^2/(18*100*(1-1/500)) +
      4/1000*w^2 + 2/100000*s^2 + 245/100000*w^2 +
      245/1000000*w*s) ≤ 2*g) :
    w^2/2000 ≤ g := by
  have hkc := mul_le_mul_of_nonneg_right jordan_cost hk
  have hrc := mul_le_mul_of_nonneg_right skew_budget hr
  linarith only [hkc, hrc, h₁, h₂, hgram, hent, combined_loss w s]

theorem bits (g w : ℝ) (h : w^2/2000 ≤ g) :
    w^2 / (2000 * Real.log 2) ≤ g / Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_div_iff₀ (by positivity) hlog).2
  have ht := mul_le_mul_of_nonneg_right h hlog.le
  linarith

end CQC.Central
