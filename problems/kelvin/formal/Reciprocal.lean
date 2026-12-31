import Foam

/-! The auxiliary polynomial is allowed to have arbitrary interpolation error. -/
namespace Reciprocal
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A polynomial bracket for the positive square root of g.  The input b is
    a nonnegative approximation to its reciprocal and m is an upper bound. -/
theorem length_bounds (g t b m : K) (hg : g = t^2) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hm : t ≤ m) :
    g*b*(1+(1-g*b^2)/2) ≤ t ∧
    t ≤ g*b*(1+(1-g*b^2)/2) + m*(1-g*b^2)^2 := by
  subst g
  have hz := mul_nonneg hb ht
  have htwo : 0 ≤ 2 + b*t := by linarith only [hz]
  have hthree : 0 ≤ 3 + 2*(b*t) := by linarith only [hz]
  have base := mul_nonneg ht (sq_nonneg (1-b*t))
  constructor
  · linarith only [mul_nonneg base htwo]
  · have tail := mul_nonneg (mul_nonneg base hz) hthree
    have room := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (1-t^2*b^2))
    linarith only [tail, room]

end Reciprocal
#print axioms Reciprocal.length_bounds
