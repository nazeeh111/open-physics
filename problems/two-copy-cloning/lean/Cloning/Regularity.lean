import Cloning.Extended

/-!
# Smooth matrix comparisons

The polynomial identities here are independent of dimension. The four
test inputs give two complementary projections, selected according to
whether their indices agree. The price calculation itself is external.
-/

namespace Cloning.Regularity
noncomputable section

def quad (s x : ℝ) : ℝ := s^2 - 2*s*x + 2*(x^2-1)

theorem quadPositive {s : ℝ} (hs : 2 < s) (x : ℝ) : 0 < quad s x := by
  unfold quad
  nlinarith only [sq_nonneg (s-2*x), mul_pos (sub_pos.mpr hs)
    (show 0 < s+2 by linarith only [hs])]

theorem product (s x : ℝ) :
    quad s x * quad s (-x) = s^2*(s^2-4) + 4*(x^2-1)^2 := by
  unfold quad
  ring

theorem reciprocal {s : ℝ} (hs : 2 < s) (x : ℝ) :
    s / quad s x ≤ (quad s (-x) / s) / (s^2-4) := by
  have hp : 0 < s := by linarith only [hs]
  have hd : 0 < s^2-4 := by nlinarith only [hs]
  rw [div_le_div_iff₀ (quadPositive hs x) hd, div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith only [product s x, sq_nonneg (x^2-1)]

def a (s : ℝ) : ℝ := 12/((s-1)*(s-2))
def b (s : ℝ) : ℝ := 4/((s-1)*(s+2))
def chi (s : ℝ) : ℝ := a s + b s

theorem threshold {s : ℝ} (hs : 2 < s) :
    chi s ≤ 1 ↔ 0 ≤ s^3-s^2-20*s-12 := by
  unfold chi a b
  have h : 0 < (s-1)*(s-2)*(s+2) :=
    mul_pos (mul_pos (by linarith only [hs]) (by linarith only [hs])) (by linarith only [hs])
  have u : (1-(12/((s-1)*(s-2)) + 4/((s-1)*(s+2)))) * ((s-1)*(s-2)*(s+2))
      = s^3-s^2-20*s-12 := by
    have h₁ : 0 < s-1 := by linarith only [hs]
    have h₂ : 0 < s-2 := by linarith only [hs]
    have h₃ : 0 < s+2 := by linarith only [hs]
    field_simp
    ring
  rw [← u, mul_nonneg_iff_of_pos_right h, sub_nonneg]

theorem pointwise {s : ℝ} (hs : 2 < s) :
    a s + b s / 2 ≤ 1 ↔ 0 ≤ s^2-2*s-16 := by
  unfold a b
  have h₁ : 0 < s-1 := by linarith only [hs]
  have h₂ : 0 < s-2 := by linarith only [hs]
  have h₃ : 0 < s+2 := by linarith only [hs]
  have h₄ : 0 < s+1 := by linarith only [hs]
  have h : 0 < (s-1)*(s-2)*(s+2) := by positivity
  have u : (1-(12/((s-1)*(s-2)) + 4/((s-1)*(s+2))/2)) * ((s-1)*(s-2)*(s+2))
      = (s^2-2*s-16)*(s+1) := by
    field_simp
    ring
  rw [← mul_nonneg_iff_of_pos_right h₄, ← u, mul_nonneg_iff_of_pos_right h, sub_nonneg]

theorem originalContact :
    a (1+Real.sqrt 17) + b (1+Real.sqrt 17) / 2 = 1 := by
  have h : (Real.sqrt 17)^2 = 17 := Real.sq_sqrt (by norm_num)
  have h₀ : 1 < Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17]
  have hp : 0 < 1+Real.sqrt 17 - 2 := by linarith
  unfold a b
  field_simp
  linear_combination (-2 * Real.sqrt 17 * (Real.sqrt 17 + 2)) * h

theorem twoComponents {p q x y : ℝ} (hq : 0 ≤ q) (hp : q ≤ p) (hx : x ≤ 1)
    (hs : x+y ≤ 1) : p*((1+x)/2)+q*((1+y)/2) ≤ p+q/2 := by
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_left hs hq]

theorem signedProbes (a b z : ℝ) (trace_cap : a+b ≤ 2*z)
    (hit : z^2 ≤ a) : 2*z*(z-1) ≤ a-b := by
  linarith only [trace_cap,hit]

/-- A quadratic form on the two input matrices becomes additive
after averaging the signs on one input. -/
theorem separate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) :
    (Q (x+y) (x+y)+Q (x-y) (x-y))/2 = Q x x+Q y y := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

theorem fourTests (p q r t z : ℝ) (hz : 0 < z)
    (h₀ : 2*z*(z-1) ≤ p+r) (h₁ : 2*z*(z-1) ≤ -(p+t))
    (h₂ : 2*z*(z-1) ≤ -(q+r)) (h₃ : 2*z*(z-1) ≤ q+t) :
    z ≤ 1 := by
  apply le_of_sub_nonpos
  apply nonpos_of_mul_nonpos_right _ hz
  linarith only [h₀,h₁,h₂,h₃]

theorem normalizedBound {q k δ : ℝ} {ι : Type*} [Fintype ι]
    (v c : ι → ℝ) (hδ : δ ≤ ∑ i, c i * v i)
    (hb : ∀ i, |c i| ≤ 2) (hl : (∑ i, |v i|) ≤ 8*q^3/k) :
    δ ≤ 16*q^3/k := by
  have h : (∑ i, c i * v i) ≤ 2*∑ i, |v i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
  refine hδ.trans (h.trans ?_)
  calc
    _ ≤ 2*(8*q^3/k) := mul_le_mul_of_nonneg_left hl (by norm_num)
    _ = _ := by ring

theorem pairedAngle (u v d c k : ℝ) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hm : d^2 ≤ c*k) :
    0 ≤ c*u^2+2*d*u*v+k*v^2 := by
  rcases eq_or_lt_of_le hc with h|h
  · rw [← h,zero_mul] at hm
    have hd : d = 0 := by nlinarith only [hm]
    rw [← h,hd]
    simpa using mul_nonneg hk (sq_nonneg v)
  · apply nonneg_of_mul_nonneg_right _ h
    linarith only [sq_nonneg (c*u+d*v), mul_le_mul_of_nonneg_right hm (sq_nonneg v)]

theorem polyPos (a b c x : ℝ) (hc : 0 < c) (hd : 0 < 4*a*c-b^2) :
    0 < a+b*x+c*x^2 := by
  apply pos_of_mul_pos_right _ hc.le
  linarith only [hd,sq_nonneg (b+2*c*x)]

def smallF (x : ℝ) : ℝ :=
  (15/16*x+1/48)*(1-(1197/8000)*(1-x))-(179/200)*x
def smallG (x : ℝ) : ℝ :=
  (2/3*x+1/9)*(1-(1074/1175)*(1-x))-(133/1000)*x
def smallW (x : ℝ) : ℝ :=
  (15/16*x+2/48)*(2/3*(1-x)+2/9) -
    179/200*x*(2/3*(1-x)+2/9) - 133/1000*(1-x)*(15/16*x+2/48)
def smallD (x : ℝ) : ℝ :=
  smallG x*smallG (1-x) - x*(1-x)*(287421/376000)^2*(2/3*x+1/9)*(2/3*(1-x)+1/9)

set_option maxHeartbeats 900000 in
theorem threeDimensions (x : ℝ) :
    0 < smallF x ∧ 0 < smallG x ∧ 0 < smallW x ∧ 0 < smallD x := by
  constructor
  · unfold smallF
    linarith only [polyPos 6803 (-36348) 53865 x (by norm_num) (by norm_num)]
  refine ⟨?_,?_,?_⟩
  · unfold smallG
    linarith only [polyPos 4040 10941 257760 x (by norm_num) (by norm_num)]
  · unfold smallW
    linarith only [polyPos 13606 (-47151) 41625 x (by norm_num) (by norm_num)]
  · unfold smallD smallG
    linarith only [polyPos 1500423680 (-11136548529) 27195404292 (x*(1-x))
      (by norm_num) (by norm_num)]

/-- The discriminant of the two-coordinate form after splitting
the real and skew parts of the signed change of basis. -/
theorem phaseDiscriminant (t z : ℝ) :
    (2+t*z)^2-3*(1-t^2*z) = 1+(4*t+3*t^2)*z+t^2*z^2 := by
  ring

theorem phaseMonotone {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) (hu : z ≤ 1) :
    Real.sqrt ((2+t*z)^2-3*(1-t^2*z)) ≤ 1+2*t := by
  have h : (2+t*z)^2-3*(1-t^2*z) ≤ (1+2*t)^2 := by
    rw [phaseDiscriminant]
    linarith only [mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 4*t+3*t^2 by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hu 2) (sq_nonneg t)]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))

theorem transferLoss (s : ℝ) :
    (s^3-s^2-20*s-12) + (s-1)*(4-s^2) = -16*(s+1) := by ring

end
end Cloning.Regularity
