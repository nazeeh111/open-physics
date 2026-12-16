import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact local identities for "Dyadic gauge estimates and powers
of the Wilson transfer". The matrix and probabilistic bounds use
ordinary mathematical proofs in the accompanying paper. -/
namespace DyadicBridges

variable {G : Type*} [Group G]

/-- Horizontal joining at a shared side. -/
theorem horizontal (a b c d p e f : G) :
    (a*(b*c*d⁻¹*p⁻¹)*a⁻¹)*(a*p*e⁻¹*f⁻¹) =
        (a*b)*c*(e*d)⁻¹*f⁻¹ := by
  group

/-- Vertical joining at a shared side. -/
theorem vertical (a b c d p e f : G) :
    (a*b*p⁻¹*d⁻¹)*(d*(p*c*e⁻¹*f⁻¹)*d⁻¹) =
        a*(b*c)*e⁻¹*(d*f)⁻¹ := by
  group

/-- Changing a frame conjugates a rooted loop. -/
theorem transported (g h p q : G) :
    (g*p*h⁻¹)*(g*q*h⁻¹)⁻¹ = g*(p*q⁻¹)*g⁻¹ := by
  group

/-- The coefficient norm remains one in one more angular step. -/
theorem angle_norm {a b u v : ℝ} (h : a^2+b^2=1) (hk : u^2+v^2=1) :
    a^2+(b*u)^2+(b*v)^2=1 := by
  calc
    _ = a^2+b^2*(u^2+v^2) := by ring
    _ = 1 := by rw [hk,mul_one,h]

/-- Orthogonality of the remaining unit vector and its variation
removes the mixed term from the squared differential. -/
theorem angle_speed {a b u v du dv : ℝ} (t : ℝ)
    (h : a^2+b^2=1) (hk : u^2+v^2=1) (ho : u*du+v*dv=0) :
    (t*b)^2 + (b*du-t*a*u)^2 + (b*dv-t*a*v)^2 =
      t^2 + b^2*(du^2+dv^2) := by
  calc
    _ = t^2*b^2+t^2*a^2*(u^2+v^2) - 2*b*t*a*(u*du+v*dv)
        + b^2*(du^2+dv^2) := by ring
    _ = _ := by rw [hk,ho]; linarith [congrArg (fun z : ℝ => t^2*z) h]

/-- A refinement with half the parent discrepancy telescopes. -/
theorem half_step {x y R e : ℝ} (h : x ≤ y/2+e) (h' : y ≤ R) :
    x ≤ R/2 + e := by linarith

/-- The mean discrepancy is small on at least half the offsets
if the total is less than one quarter of their number. -/
theorem offsets {bad total mass : ℝ} (h : bad/2 ≤ mass)
    (h' : mass ≤ total/4) : 2*bad ≤ total := by linarith

/-- At most eight distinct seeds, with total path mass one. -/
theorem eight_seeds (a b c d e f g h : ℝ)
    (hc : a+b+c+d+e+f+g+h=1) :
    1 ≤ 8*(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2) := by
  have he : (a+b+c+d+e+f+g+h)^2 ≤
        8*(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2) := by
    nlinarith [sq_nonneg (a-b), sq_nonneg (c-d), sq_nonneg (e-f),
               sq_nonneg (g-h), sq_nonneg (a+b-c-d), sq_nonneg (e+f-g-h),
               sq_nonneg (a+b+c+d-e-f-g-h)]
  rw [hc] at he
  simpa using he

/-- The lower covariance contribution after discarding half the offsets. -/
theorem min_cov {m c : ℝ} (h : 1 ≤ 8*m) (hc : m/8 ≤ c) :
    1/64 ≤ c := by linarith

/-- One end of a fan has the familiar sum of squares of counts. -/
theorem fan_square_step (x : ℝ) :
    x*(x+1)*(2*x+1) - (x-1)*x*(2*x-1) = 6*x^2 := by ring

/-- In the p=2 optimization the thresholds are proportional
to the 2/3 powers. This is the denominator-cleared identity. -/
theorem optimal_second (a b c : ℝ) :
    a^6*b^4*c^4 + a^4*b^6*c^4 + a^4*b^4*c^6 =
    (a*b*c)^4*(a^2+b^2+c^2) := by ring

/-- Concentration at every witness has enough rate after selecting
one dyadic height. -/
theorem witness {m u n b U : ℝ} (h : n ≤ m*b*u*U) :
    n ≤ u*m*(b*U) := by
  calc
    n ≤ m*b*u*U := h
    _ = _ := by ring

/-- Number of parent square positions when two subdivision stages
are composed. -/
theorem subdivisions (r s : ℕ) : (r*s)^2 = r^2*s^2 := by ring

/-- One dyadic angle normalized by the local scale pays exactly
its weight in the radius expansion. -/
theorem dyadic_step (t : ℝ) :
    t^2*(1 + t^2) + t^6*(1 + t^2) =
      t^2 + t^4 + t^6 + t^8 := by ring

/-- The common factor in two first-visit decompositions cancels. -/
theorem normalize {h f b x y : ℝ} (hb : 0 ≤ b)
    (hx : x ≤ b*(h*f)) (hy : h*f ≤ b*y) : x ≤ b^2*y := by
  calc
    _ ≤ b*(h*f) := hx
    _ ≤ b*(b*y) := mul_le_mul_of_nonneg_left hy hb
    _ = _ := by ring

#print axioms horizontal
#print axioms vertical
#print axioms transported
#print axioms angle_norm
#print axioms angle_speed
#print axioms half_step
#print axioms offsets
#print axioms eight_seeds
#print axioms min_cov
#print axioms fan_square_step
#print axioms optimal_second
#print axioms witness
#print axioms subdivisions
#print axioms dyadic_step
#print axioms normalize

end DyadicBridges
