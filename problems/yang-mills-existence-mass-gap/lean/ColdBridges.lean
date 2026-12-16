import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Abstract signed bridge comparison on a real inner product space.
The hypotheses express the signs of a single eigenvector, row
contraction on their normalizations, and the one-sided lower bound
on a transition. The integrals supplying that bound are separate.
-/

namespace ColdBridges

open scoped InnerProductSpace

section Signs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sign_identities (T : E →ₗ[ℝ] E) (u v : E) (a b r : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (disjoint : ⟪u,v⟫_ℝ = 0)
    (eigen : T (a • u - b • v) = r • (a • u - b • v))
    (symm : ⟪v,T u⟫_ℝ = ⟪u,T v⟫_ℝ) :
    a * r = a * ⟪u,T u⟫_ℝ - b * ⟪u,T v⟫_ℝ ∧
    b * r = b * ⟪v,T v⟫_ℝ - a * ⟪u,T v⟫_ℝ := by
  have h₁ := congrArg (fun x : E => ⟪u,x⟫_ℝ) eigen
  have h₂ := congrArg (fun x : E => ⟪v,x⟫_ℝ) eigen
  have hdis : ⟪v,u⟫_ℝ = 0 := (real_inner_comm u v).trans disjoint
  simp only [map_sub, map_smul, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, hv, disjoint, hdis, symm] at h₁ h₂
  constructor
  · linarith only [h₁]
  · linarith only [h₂]

/-- At one step each normalized sign has at most the original deficit. -/
theorem sign_deficit (T : E →ₗ[ℝ] E) (u v : E) (a b r : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (disjoint : ⟪u,v⟫_ℝ = 0)
    (eigen : T (a • u - b • v) = r • (a • u - b • v))
    (symm : ⟪v,T u⟫_ℝ = ⟪u,T v⟫_ℝ)
    (positive : 0 ≤ ⟪u,T v⟫_ℝ) :
    r ≤ ⟪u,T u⟫_ℝ ∧ r ≤ ⟪v,T v⟫_ℝ := by
  obtain ⟨h₁,h₂⟩ := sign_identities T u v a b r hu hv disjoint eigen symm
  constructor
  · apply le_of_mul_le_mul_left _ ha
    linarith only [h₁, mul_nonneg hb.le positive]
  · apply le_of_mul_le_mul_left _ hb
    linarith only [h₂, mul_nonneg ha.le positive]

/-- Adding the two signed identities avoids division by either sign mass. -/
theorem signed_bridge (T : E →ₗ[ℝ] E) (u v : E) (a b r cost : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (disjoint : ⟪u,v⟫_ℝ = 0)
    (eigen : T (a • u - b • v) = r • (a • u - b • v))
    (symm : ⟪v,T u⟫_ℝ = ⟪u,T v⟫_ℝ)
    (contract₁ : ⟪u,T u⟫_ℝ ≤ 1) (contract₂ : ⟪v,T v⟫_ℝ ≤ 1)
    (bridge : cost ≤ ⟪u,T v⟫_ℝ) :
    cost ≤ 1 - r := by
  obtain ⟨h₁,h₂⟩ := sign_identities T u v a b r hu hv disjoint eigen symm
  apply le_of_mul_le_mul_left _ (add_pos ha hb)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left contract₁ ha.le,
    mul_le_mul_of_nonneg_left contract₂ hb.le,
    mul_le_mul_of_nonneg_left bridge (add_pos ha hb).le]

end Signs

theorem power_deficit (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (j : ℕ) :
    1 - r^j ≤ (j : ℝ)*(1-r) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr' (n := j))
      (sub_nonneg.mpr hr')
    rw [pow_succ, Nat.cast_succ]
    linarith only [h,ih]

theorem back_to_one (r cost : ℝ) (j : ℕ) (hj : 0 < (j : ℝ))
    (hr : 0 ≤ r) (hr' : r ≤ 1) (d : cost ≤ 1-r^j) :
    cost/j ≤ 1-r := by
  rw [div_le_iff₀ hj, mul_comm]
  exact d.trans (power_deficit r hr hr' j)

theorem good_mass (p v a : ℝ) (hp : 0 ≤ p)
    (err : p * a^2 ≤ 1/64) (hit : 1/2 ≤ p*(v+a)^2) :
    1/4 ≤ p*v^2 := by
  have h : (v+a)^2 ≤ (3/2)*v^2 + 3*a^2 := by
    linarith only [sq_nonneg (v-2*a)]
  linarith only [mul_le_mul_of_nonneg_left h hp, hit, err]

theorem integrated_count (V N p : ℤ) :
    (4*V-3*N)-(V-N-p)-3*V = -2*N+p := by ring

theorem determinant_count (u v pin loss : ℝ)
    (minor : u - loss ≤ pin) :
    -(u+v)/2 - loss ≤ pin - (3*u+v)/2 := by
  linarith

theorem pin_coercivity (x y κ : ℝ) (hk : κ ≤ 1/2)
    (h : x^2 - κ*x^2 ≤ y) :
    x^2/2 ≤ y := by
  linarith only [h, mul_le_mul_of_nonneg_right hk (sq_nonneg x)]

theorem projected_potential (m b R h : ℝ) (hR : 0 < R)
    (scale : m^2 = b * R^2) :
    (m/R^3)*(R*m*h) = b*h := by
  field_simp
  linarith only [congrArg (fun x : ℝ => R*h*x) scale]

end ColdBridges

#print axioms ColdBridges.sign_identities
#print axioms ColdBridges.sign_deficit
#print axioms ColdBridges.signed_bridge
#print axioms ColdBridges.power_deficit
#print axioms ColdBridges.back_to_one
#print axioms ColdBridges.good_mass
#print axioms ColdBridges.integrated_count
#print axioms ColdBridges.determinant_count
#print axioms ColdBridges.pin_coercivity
#print axioms ColdBridges.projected_potential
