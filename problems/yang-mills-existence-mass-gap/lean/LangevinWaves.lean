import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Selected algebra for Langevin waves. These results check the coefficient
and comparison calculations, not the differential operators, physical
hypotheses or limit passages.
-/

namespace LangevinWaves

/-- Squaring the midpoint displacement of each mixed pair costs one quarter.
The two compressed row bounds are one and three. -/
theorem spatial_temporal_bound (x y s : ℝ) (hs : s ^ 2 = 3) :
    2*x^2 + 2*s*x*y ≤ 3*(x^2+y^2) := by
  have h : s^2*y^2 = 3*y^2 := by rw [hs]
  nlinarith [sq_nonneg (x - s*y)]

/-- A general midpoint distance has six opposite links, twelve mixed ones. -/
theorem full_midpoint_bound (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1/4) :
    6*a + 12*b ≤ 9 := by linarith

/-- For a link along the first axis the six opposite and twelve mixed
neighbor displacements have second-moment matrix three times identity. -/
theorem euclidean_midpoint (a b c d : ℝ) :
    2 * (b^2+c^2+d^2) +
      2 * (((a+b)/2)^2 + ((a-b)/2)^2 +
           ((a+c)/2)^2 + ((a-c)/2)^2 +
           ((a+d)/2)^2 + ((a-d)/2)^2) = 3 * (a^2+b^2+c^2+d^2) := by
  ring

/-- The linear term in the twisted operator vanishes. -/
theorem linear_cancellation (s c q : ℝ) (hq : (1-c)*q = s)
    (a d : ℝ) :
    (1-c)*(-a*q*d)+s*(a*d)=0 := by
  calc
    _ = (s-(1-c)*q)*(a*d) := by ring
    _ = 0 := by rw [hq]; ring

/-- Half-angle identity after multiplication by the vanishing factor. -/
theorem half_angle (s c q : ℝ) (hq : (1-c)*q = s)
    (hs : s^2+c^2=1) (hc : c < 1) :
    (1-c)*q^2=1+c := by
  apply mul_left_cancel₀ (show 1-c ≠ 0 from by linarith)
  calc
    _ = ((1-c)*q)^2 := by ring
    _ = _ := by rw [hq]; nlinarith

/-- Taylor contribution with C = cosh alpha, S = sinh alpha. -/
theorem taylor_cost (c h C S : ℝ) (hc : -1 ≤ c)
    (hh : h ≤ 1) (hC : 1 ≤ C) (hS : 0 ≤ S) :
    1+c+(1-c)*C+h*S ≤ 2*(C+S) := by
  nlinarith [mul_nonneg (show 0 ≤ 1+c by linarith) (sub_nonneg.mpr hC),
    mul_nonneg (sub_nonneg.mpr hh) hS]

/-- Square root of a point in the numerical range parabola. -/
theorem parabola_imag (x y v : ℝ) (hv : 0 ≤ v)
    (h : (x^2+y^2)-(x^2-y^2) ≤ 2*v^2) : -v ≤ y ∧ y ≤ v := by
  constructor <;> nlinarith

/-- The smaller linear factor is at least sigma minus v. -/
theorem factor_lower (s t y x v : ℝ) (hs : v < s) (hy : y ≤ v) :
    (s-v)^2 ≤ (s-y)^2+(t+x)^2 := by
  nlinarith [sq_nonneg (t+x)]

/-- Averaging both squared linear factors gives at least the squared
Laplace frequency. -/
theorem factor_average (s t y x : ℝ) :
    2*(s^2+t^2) ≤ (s-y)^2+(t+x)^2 + ((s+y)^2+(t-x)^2) := by
  nlinarith [sq_nonneg x,sq_nonneg y]

/-- Resolvent denominator bound after squaring. -/
theorem product_lower (A B m r : ℝ) (ha : m ≤ A) (hb : m ≤ B)
    (hm : 0 ≤ m) (hr : 2*r ≤ A+B) :
    m*r ≤ A*B := by
  have hn : 0 ≤ A := hm.trans ha
  have hp : 0 ≤ B := hm.trans hb
  rcases le_total A B with h|h
  · have hh : r ≤ B := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left hh hm)
      (mul_le_mul_of_nonneg_right ha hp)
  · have hh : r ≤ A := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left hh hm)
      (by rw [mul_comm m A]; exact mul_le_mul_of_nonneg_left hb hn)

/-- Radial energy test for the three spatial curl components. -/
theorem curl_identity (p q r a b c : ℝ) :
    (p*b-q*a)^2+(q*c-r*b)^2+(r*a-p*c)^2 =
    (p^2+q^2+r^2)*(a^2+b^2+c^2)-(p*a+q*b+r*c)^2 := by ring

/-- The same bound after the spectrum condition. -/
theorem curl_bound (p q r a b c E : ℝ) (h : p^2+q^2+r^2 ≤ E^2) :
    (p*b-q*a)^2+(q*c-r*b)^2+(r*a-p*c)^2 ≤ E^2*(a^2+b^2+c^2) := by
  rw [curl_identity]
  exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right h
    (by positivity))

/-- Lower bound on the averaged holonomy square for normalized low modes. -/
theorem positive_cost (b D B c : ℝ) (hb : 1 ≤ b) (hB : 0 ≤ B)
    (hD : D ≤ 25*b) (h : c ≤ (1+b+D)*B) :
    c ≤ 27*(b*B) := by
  have hx : 1+b+D ≤ 27*b := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hx hB]

/-- Cancellation is necessary regardless of the sign of the individual
residual plaquette terms. -/
theorem deficit (P R c z : ℝ) (hp : 0 < c) (hc : c ≤ P)
    (hl : 0 ≤ P+R) (hu : P+R ≤ z) :
    0 ≤ 1+R/P ∧ 1+R/P ≤ z/c := by
  have hP : 0 < P := hp.trans_le hc
  have h : 1+R/P = (P+R)/P := by rw [add_div,div_self hP.ne']
  rw [h]
  refine ⟨div_nonneg hl hP.le, ?_⟩
  rw [div_le_div_iff₀ hP hp]
  exact le_trans (mul_le_mul_of_nonneg_right hu hp.le)
    (mul_le_mul_of_nonneg_left hc (hl.trans hu))

/-- The regularized inverse moment bounds both branches simultaneously. -/
theorem regularized (x y A B q : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (ha : q*x ≤ A) (hb : q*y ≤ B) :
    q^4*(x+y)^4 ≤ (A+B)^4 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hq (add_nonneg hx hy))
    (by linarith) 4

end LangevinWaves

#print axioms LangevinWaves.spatial_temporal_bound
#print axioms LangevinWaves.full_midpoint_bound
#print axioms LangevinWaves.euclidean_midpoint
#print axioms LangevinWaves.linear_cancellation
#print axioms LangevinWaves.half_angle
#print axioms LangevinWaves.taylor_cost
#print axioms LangevinWaves.parabola_imag
#print axioms LangevinWaves.factor_lower
#print axioms LangevinWaves.factor_average
#print axioms LangevinWaves.product_lower
#print axioms LangevinWaves.curl_identity
#print axioms LangevinWaves.curl_bound
#print axioms LangevinWaves.positive_cost
#print axioms LangevinWaves.deficit
#print axioms LangevinWaves.regularized
