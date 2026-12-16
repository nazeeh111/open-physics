import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar consequences used in "Amplification of local measurements at positive
energy". Analytic continuation, the field and spectral domains, the local
gradient estimate, and the integral and tensor rules for Araki relative
entropy enter the paper separately. These are not formalized here.
-/

noncomputable section
namespace DetectorBounds

/-- The lower bound on the relative Poisson density across the interval. -/
theorem poisson_ratio {a u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    (a+2*u)^2+v^2 ≤ 9*(a^2+v^2) := by
  nlinarith only [sq_nonneg (a-u), sq_nonneg a,
    mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ v+u by linarith)]

/-- Section 2. After projecting the damped vector, z is its norm,
b the damping at energy s, and f the remaining failure norm. -/
theorem amplification {b p z f : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hp : 0 < p) (hz : b*p ≤ z) (hf : f ≤ b^3+b^2) :
    f/z ≤ 2*b/p := by
  have hz' := lt_of_lt_of_le (mul_pos hb hp) hz
  apply (div_le_div_iff₀ hz' hp).mpr
  have hs : f ≤ 2*b*b := by
    nlinarith only [hf, mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb')]
  calc
    f*p ≤ 2*b*b*p := mul_le_mul_of_nonneg_right hs hp.le
    _ = 2*b*(b*p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by linarith)

/-- Section 4. The spectral threshold gives this lower bound for the
probability u² when the second moment bound is M. -/
theorem signal {M u : ℝ} (hM : 0 < M)
    (hs : (1:ℝ)/4 ≤ 1/16 + M*u) :
    ((3:ℝ)/16/M)^2 ≤ u^2 := by
  have hu : (3:ℝ)/16/M ≤ u := (div_le_iff₀ hM).mpr (by linarith)
  have hn : 0 ≤ (3:ℝ)/16/M :=
    div_nonneg (by norm_num) hM.le
  exact pow_le_pow_left₀ hn hu _

/-- Section 7. The uniform high probability and the gradient bound are
incompatible once the averaging scale is large enough. -/
theorem spatial_contradiction {b p h err q z r : ℝ} (hp : 0 < p)
    (hl : 8*b < p) (he : 0 ≤ err) (ha : err ≤ 2*b/p)
    (hq : q ≤ 1/4) (hz : 1-err^2 ≤ z)
    (hh : 0 < h) (hr : 2*r ≤ h) (hg : z-q ≤ r/h) : False := by
  have hf : err ≤ 1/4 := ha.trans ((div_le_iff₀ hp).mpr (by linarith))
  have hs : z-q ≤ 1/2 := hg.trans ((div_le_iff₀ hh).mpr (by linarith))
  nlinarith only [hz, hq, hs, mul_nonneg he (sub_nonneg.mpr hf)]

/-- Pointwise first, second and third moment inequality. -/
theorem second_moment {x : ℝ} (hx : 0 ≤ x) :
    2*x^2 ≤ x+x^3 := by
  nlinarith only [mul_nonneg hx (sq_nonneg (x-1))]

/-- Section 7. In the application n is the ceiling of the reciprocal
of the first moment for means below one, and is one otherwise. -/
theorem tensor_budget {n a b c : ℝ} (hn : 1 ≤ n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₂ : 2*b ≤ a+c) (h₁ : 1 ≤ n*a) (h₀ : (n-1)*a ≤ 1) :
    1/n + c + 3*(n-1)*b*a + (n-1)*(n-2)*a^3 ≤ 4*(a+c) := by
  have hn' : 0 < n := by linarith
  have hi : 1/n ≤ a := (div_le_iff₀ hn').mpr (by linarith)
  have hs : 0 ≤ (n-1)*a := mul_nonneg (sub_nonneg.mpr hn) ha
  have hm : 3*(n-1)*b*a ≤ 3*b := by
    nlinarith only [mul_le_mul_of_nonneg_right h₀ hb]
  have hk : (n-1)*(n-2)*a^3 ≤ a := by
    have hj := pow_le_pow_left₀ hs h₀ 2
    nlinarith only [mul_le_mul_of_nonneg_right hj ha,
      mul_nonneg hs (sq_nonneg a)]
  linarith only [hi, hm, hk, h₂, ha, hc]

/-- A moving spectral tail integrated in the entropy modulus.
Here t is the integrated crossing time for a fixed energy. -/
theorem truncated_tail {t U : ℝ} (hU : 0 ≤ U) :
    max (t-U) 0 ≤ if U ≤ t then t else 0 := by
  by_cases h : U ≤ t
  · rw [if_pos h, max_eq_left (sub_nonneg.mpr h)]
    linarith
  · rw [if_neg h, max_eq_right (by linarith : t-U ≤ 0)]

#print axioms poisson_ratio
#print axioms amplification
#print axioms signal
#print axioms spatial_contradiction
#print axioms second_moment
#print axioms tensor_budget
#print axioms truncated_tail

end DetectorBounds
