import Foam

/-! Finite algebra behind the all-frequency, uniform and selection arguments.
    The analytic hypotheses, enclosures and external regularity inputs are not formalized. -/

namespace Collective
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/- Transporting a bilinear mixed term without bounding its size. -/
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem transport (e o b d J R u v t : K) (product : u*v=t) :
    e+o+(t*R)*J+(t*R)^2*(b+d)
    = (u^2*e+v^2*o+R*(u*v)*J+R^2*(u^2*b+v^2*d))
      + (1-u^2)*e+(1-v^2)*o-R^2*((u^2-t^2)*b+(v^2-t^2)*d) := by
  rw [← product]
  ring

/- Quadratic cost of moving a test between two phase endpoints. -/
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem phase_chord (a b c t : K) :
    a+t*b+t^2*c=(1-t)*a+t*(a+b+c)-t*(1-t)*c := by ring

/-- The projection onto two translation directions is eliminated by a square. -/
theorem eliminated (a b c h : K) (pos : 0 < a) :
    c-b^2/a ≤ a*h^2+2*b*h+c := by
  apply le_of_mul_le_mul_left _ pos
  field_simp
  nlinarith only [sq_nonneg (a*h+b)]

/-- Absolute error of a mixed moment can be assigned to the diagonal.
    Apply separately to real and imaginary parts. -/
theorem moment_guard (d r x y : K) (hd : 0 ≤ d) (hr : 0 < r) :
    2*d*x*y ≤ d*r*x^2+d/r*y^2 := by
  apply le_of_mul_le_mul_left _ hr
  field_simp
  nlinarith only [mul_nonneg hd (sq_nonneg (r*x-y))]

/-- Pressure-shift argument for an incomplete label. The deficit is the amount missing. -/
theorem cap_shift (A B p d : K) (lo : 0 ≤ d) (hi : d ≤ 1) (cost : 0 ≤ B)
    (shift : p ≤ -A-B) : p*d+B*d^2 ≤ -A*d := by
  have h : d^2 ≤ d := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right shift lo, mul_le_mul_of_nonneg_left h cost]

/-- A selected small marking yields a lower cost for every nearby partition. -/
theorem selection (P G A D B L d J H : K)
    (candidate : J ≤ G - P - A*D)
    (chosen : H + L*d ≤ J) (localCost : B ≤ H) :
    A*D + B + L*d ≤ G - P := by
  linarith only [candidate, chosen, localCost]

/-- The pressure-penalized lower bound absorbs both nonlinear errors without
    any use of the diameter of a cover. -/
theorem uniform (x err flux q gain P C eps area : K) (xx : 0 ≤ x)
    (pp : 0 ≤ P) (coercive : gain*x ≤ q + P*flux)
    (remainder : q/2 - err ≤ area)
    (volume : flux ≤ C*eps^2*x)
    (taylor : err ≤ C*eps*x)
    (small : 2*C*eps+P*C*eps^2 ≤ gain/2) :
    gain*x/4 ≤ area := by
  nlinarith only [coercive, remainder, taylor, mul_le_mul_of_nonneg_left volume pp,
    mul_le_mul_of_nonneg_right small xx]

end Collective

#print axioms Collective.transport
#print axioms Collective.phase_chord
#print axioms Collective.eliminated
#print axioms Collective.moment_guard
#print axioms Collective.cap_shift
#print axioms Collective.selection
#print axioms Collective.uniform

