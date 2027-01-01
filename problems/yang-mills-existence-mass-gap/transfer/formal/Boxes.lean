import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial propagation and the three conditional expectation test.
All statements use real inner products. Complex functions can be viewed
as real Hilbert vectors. The measure, localization and stress estimates
are separate analytic arguments. -/
noncomputable section
open scoped InnerProductSpace
namespace YangMills.Boxes

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A polynomial of a conditional sweep, written using a finite sum. -/
def filtered (a : Finset ℕ) (c : ℕ → ℝ) (P : E →ₗ[ℝ] E) (x : E) : E :=
  ∑ i ∈ a, c i • (P ^ i) x

/-- Only the pairings within the two propagation cones are required. -/
theorem unchanged (a b : Finset ℕ) (c d : ℕ → ℝ) (P Q : E →ₗ[ℝ] E) (x y : E)
    (hc : ∑ i ∈ a, c i = 1) (hd : ∑ j ∈ b, d j = 1)
    (h : ∀ i ∈ a, ∀ j ∈ b, ⟪(P ^ i) x, (Q ^ j) y⟫_ℝ = ⟪x,y⟫_ℝ) :
    ⟪filtered a c P x,filtered b d Q y⟫_ℝ = ⟪x,y⟫_ℝ := by
  unfold filtered
  rw [sum_inner]
  calc
    _ = ∑ i ∈ a, c i * ⟪x,y⟫_ℝ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [real_inner_smul_left,inner_sum]
      have e : ∑ j ∈ b, ⟪(P ^ i) x,d j • (Q ^ j) y⟫_ℝ =
          ∑ j ∈ b, d j * ⟪x,y⟫_ℝ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [real_inner_smul_right,h i hi j hj]
      rw [e,← Finset.sum_mul,hd,one_mul]
    _ = _ := by rw [← Finset.sum_mul,hc,one_mul]

/-- The two maps are the conditional residual and its adjoint. -/
structure Pair (E U : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  D : E →ₗ[ℝ] U
  B : U →ₗ[ℝ] E
  dual (x : E) (z : U) : ⟪D x,z⟫_ℝ = ⟪x,B z⟫_ℝ

namespace Pair
variable (p : Pair E U)

def L (x : E) := p.B (p.D x)

def trial : U →ₗ[ℝ] E :=
  p.B.comp (p.D.comp (p.B.comp (p.D.comp p.B)))

def back (x : E) := p.D (p.L (p.L x))

theorem symm (x y : E) : ⟪p.L x,y⟫_ℝ = ⟪x,p.L y⟫_ℝ := by
  unfold L
  rw [real_inner_comm,← p.dual,real_inner_comm,p.dual]

theorem transpose (x : E) (z : U) : ⟪p.back x,z⟫_ℝ = ⟪x,p.trial z⟫_ℝ := by
  unfold back
  rw [p.dual,p.symm,p.symm]
  rfl

theorem fifth (x : E) :
    p.trial (p.back x) = p.L (p.L (p.L (p.L (p.L x)))) := rfl

def cost (c : ℝ) (f : E) (z : U) := c * ‖f - p.trial z‖ ^ 2 + ‖z‖ ^ 2

/-- The normal equation gives a certificate of the exact minimum
for every competitor. The coefficient c used in the paper is M^5.
Division by M gives the physical test. -/
theorem difference (c : ℝ) (f u : E) (z : U)
    (normal : f = u + c • p.L (p.L (p.L (p.L (p.L u))))) :
    p.cost c f z = c * ⟪u,f⟫_ℝ + c * ‖p.trial (z - c • p.back u)‖ ^ 2 +
      ‖z - c • p.back u‖ ^ 2 := by
  let h := z - c • p.back u
  have hz : z = c • p.back u + h := by unfold h; abel
  have hf : f = u + c • p.trial (p.back u) := by rw [p.fifth,← normal]
  have res : f - p.trial z = u - p.trial h := by
    rw [hz,map_add,map_smul,hf]
    abel
  have hi : ⟪u,f⟫_ℝ = ‖u‖^2 + c * ‖p.back u‖^2 := by
    rw [hf, inner_add_right, real_inner_smul_right,← p.transpose,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have hn : ‖z‖^2 = c^2 * ‖p.back u‖^2 + 2 * (c * ⟪u,p.trial h⟫_ℝ) + ‖h‖^2 := by
    rw [hz,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
        real_inner_smul_left,p.transpose]
  unfold cost
  change _ = c * ⟪u,f⟫_ℝ + c * ‖p.trial h‖ ^ 2 + ‖h‖ ^ 2
  rw [res,norm_sub_sq_real,hi,hn]
  ring

theorem optimal (c : ℝ) (hc : 0 ≤ c) (f u : E)
    (normal : f = u + c • p.L (p.L (p.L (p.L (p.L u))))) :
    IsLeast (Set.range (p.cost c f)) (c * ⟪u,f⟫_ℝ) := by
  constructor
  · refine ⟨c • p.back u, ?_⟩
    rw [p.difference c f u _ normal]
    simp
  · rintro _ ⟨z,rfl⟩
    rw [p.difference c f u z normal]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _)))
      (le_add_of_nonneg_right (sq_nonneg _))

end Pair

#print axioms unchanged
#print axioms Pair.symm
#print axioms Pair.transpose
#print axioms Pair.fifth
#print axioms Pair.difference
#print axioms Pair.optimal

end YangMills.Boxes
