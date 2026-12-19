import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebra and finite inequalities for the analytic estimate and the
planar example in "Wilson transitions below the light cone and an
elliptic counterexample". No analytic continuation, spectral
convergence or physical energy margin is postulated here.
-/

namespace ThermalCone

theorem aperture (s c u v : ℝ)
    (hc : s^2+c^2=1) (hv : u^2+v^2=1) :
    (s*v+c*u)*(s*v-c*u)=s^2-u^2 := by
  have a := congrArg (fun x : ℝ => s^2*x) hv
  have b := congrArg (fun x : ℝ => u^2*x) hc
  dsimp only at a b
  linarith only [a,b]

theorem cone_cost (t Y D δ K p E : ℝ)
    (hp : p ≤ K) (h : E ≤ p-δ) (ht : 0 ≤ t)
    (hY : Y-D ≤ t) :
    t*E-(Y-D)*p ≤ -t*δ+(t-Y+D)*K := by
  linarith only [mul_le_mul_of_nonneg_left h ht,
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hY)]

theorem cubic_scale (r d : ℝ) (hd : r^2=d) :
    d*r-r^3/3=2*r^3/3 := by rw [← hd]; ring

/-- Addition formula with both signs of the derivative term
after clearing the common denominator. -/
theorem weierstrass (p q a g h v w : ℝ)
    (hp : v^2=4*p^3-g*p-h) (hq : w^2=4*q^3-g*q-h) :
    ((v-w)^2+(v+w)^2)/8 - (p+q+a)*(p-q)^2 =
      (p+q)*(p*q-g/4)-h/2-a*(p-q)^2 := by
  linarith only [hp,hq]

theorem elliptic_factor (p q a g h : ℝ) :
    (p+q)*(p*q-g/4)-h/2-a*(p-q)^2 =
      (q-a)*p^2+(q^2-g/4+2*a*q)*p-q*g/4-h/2-a*q^2 := by ring

theorem root_separation (x y t δ : ℝ)
    (h : δ ≤ y-x) (h1 : t-x < δ/2) :
    δ/2 < y-t := by linarith

/-- Real and imaginary parts at a saddle on the Airy scale. -/
theorem cubic_contour (a v r : ℝ) :
    (a^3-3*a*v^2)/3-r*a = (a^3/3-r*a)-a*v^2 := by ring

theorem saddle_center (p q t : ℝ) (h : q = p*t) :
    p*t^2/2-q*t = -p*t^2/2 := by rw [h]; ring

theorem half_odd_cost (c r x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : c*r^2 < 1) :
    c*(r*x)*(r*y) ≤ x*y := by
  linarith only [mul_le_mul_of_nonneg_right hr.le (mul_nonneg hx hy)]

theorem frequency_pair (T m n : ℝ) :
    ((m+T*n)-(m-T*n)=2*T*n) ∧ ((m+T*n)+(m-T*n)=2*m) := by
  constructor <;> ring

theorem amplitude_square (z e w v : ℝ) (hz : 0 < z) (he : 0 < e)
    (hw : 0 < w) :
    (1/e)*(1/w)*(z*e*w*v)/z = v := by
  field_simp
  ring

theorem support_shift (E p η : ℝ) (hp : 0 ≤ p) (hη : 0 < η)
    (h : E^2-p^2 < 2*p*η+η^2) :
    E-p < η := by
  by_contra! hn
  have ha : p+η ≤ E := by linarith
  linarith only [mul_self_le_mul_self (by positivity) ha,h]

theorem open_margin (p ε η b : ℝ) (hb : 0 < b)
    (h : b*ε ≤ b*η-p) (hp : 0 < p) :
    ε < η := by
  exact lt_of_mul_lt_mul_left (by linarith : b*ε < b*η) hb.le


#print axioms aperture
#print axioms cone_cost
#print axioms cubic_scale
#print axioms weierstrass
#print axioms elliptic_factor
#print axioms root_separation
#print axioms cubic_contour
#print axioms saddle_center
#print axioms half_odd_cost
#print axioms frequency_pair
#print axioms amplitude_square
#print axioms support_shift
#print axioms open_margin

end ThermalCone
