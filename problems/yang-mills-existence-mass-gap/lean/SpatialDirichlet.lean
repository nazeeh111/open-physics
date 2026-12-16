import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra of the bridge optimization and finite path bound. This does
not formalize the measure, the calculus, or the physical hypotheses. -/
namespace SpatialDirichlet

theorem heat_quotient (f b d u c : ℝ) (h : d = f*b) :
    2 * (b*u-d*c) * f + f^2 * b*c = (2*u*f - f^2*c)*b := by
  rw [h]
  ring

theorem exponential_kernel (l r : ℝ) :
    l + (1-l) + (1-r) + r = 2 := by ring

theorem kernel_schur {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (x y : ℝ) : 2*x*y ≤ x^2*w/v + y^2*v/w := by
  have hs := sq_nonneg (x*w-y*v)
  field_simp
  rw [le_div_iff₀ (by positivity : 0 < v*w)]
  linarith only [hs]

theorem scale_coefficient {μ S K R V : ℝ}
    (hm : 0 < μ) (hs : 0 ≤ S)
    (hl : 2*K^2*R^2/(S+2) ≤ V)
    (hu : μ*V ≤ 2*μ*S) :
    K^2*R^2 ≤ S*(S+2) := by
  have hx : V ≤ 2*S := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hu]
  have ht := (div_le_iff₀ (by linarith : 0 < S+2)).mp (hl.trans hx)
  linarith only [ht]

theorem log_response {S K R : ℝ} (h : K^2*R^2 ≤ S*(S+2))
    (hs : 0 ≤ S) : K*R ≤ 1+S := by
  by_contra! hbad
  have hx := mul_self_lt_mul_self (by linarith : (0:ℝ) ≤ 1+S) hbad
  linarith only [hx,h]

theorem profile_curvature (A c t : ℝ) :
    (A+(A^2-c^2)*t)^2 - (A^2-c^2)*(1+2*A*t+(A^2-c^2)*t^2) = c^2 := by
  ring

theorem profile_ends {μ η T D : ℝ}
    (ht : 4*T^2 = 4+μ+12*η) (hd : (T+1)*D=6*η)
    (A : ℝ) (ha : A=μ/2+D) :
    2*(A-D)=μ ∧ 2*A + A^2 - ((2+A)^2-4*T^2) = 2*D*T ∧
    2*(T+1)*(2+A-2*T) = μ*T := by
  rw [ha]
  constructor
  · ring
  constructor
  · linarith only [ht,hd]
  · linarith only [ht,hd]

theorem profile_moment {μ η T D : ℝ}
    (ht : 4*T^2 = 4+μ+12*η) (hd : (T+1)*D=6*η)
    (hp : 0 < T) :
    2*(T-1)-D = μ/(2*(T+1)) ∧ 12*η*(2*(T-1)-D)=μ*D := by
  have he : 2*(T-1)-D = μ/(2*(T+1)) := by
    apply (eq_div_iff (by positivity : 2*(T+1) ≠ 0)).mpr
    linarith only [ht,hd]
  refine ⟨he, ?_⟩
  rw [he]
  field_simp
  linarith only [congrArg (fun x : ℝ => 2*μ*x) hd]

theorem spatial_profile (μ t : ℝ) :
    1+2*(μ/2)*t+((μ/2)^2-μ*(1+μ/4))*t^2 = 1+μ*t*(1-t) := by ring

theorem stationary_calibration {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    ((1-r)/(1+r))/(r/(1-r^2)) = (1-r)^2/r := by
  have hp : 0 < 1+r := by linarith
  have hm : 0 < 1-r^2 := by nlinarith
  field_simp
  ring

theorem geometric_budget {q δ : ℝ} (hd : 0 < δ)
    (hr : q^2 = 1-δ) : 1/(1-q) ≤ 2/δ := by
  have hu : q < 1 := by nlinarith
  rw [div_le_div_iff₀ (by linarith) hd]
  linarith only [hr, sq_nonneg (1-q)]

theorem overlap_budget {N a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : v ≤ 2*N) : -N ≤ (a+b-v)/2 := by
  linarith

theorem strip_exponent (N β D : ℝ) :
    3*β*N + 2*β*(N+D) + β*(3*N+2) = β*(8*N+2*D+2) := by ring

end SpatialDirichlet

#print axioms SpatialDirichlet.heat_quotient
#print axioms SpatialDirichlet.exponential_kernel
#print axioms SpatialDirichlet.kernel_schur
#print axioms SpatialDirichlet.scale_coefficient
#print axioms SpatialDirichlet.log_response
#print axioms SpatialDirichlet.profile_curvature
#print axioms SpatialDirichlet.profile_ends
#print axioms SpatialDirichlet.profile_moment
#print axioms SpatialDirichlet.spatial_profile
#print axioms SpatialDirichlet.stationary_calibration
#print axioms SpatialDirichlet.geometric_budget
#print axioms SpatialDirichlet.overlap_budget
#print axioms SpatialDirichlet.strip_exponent
