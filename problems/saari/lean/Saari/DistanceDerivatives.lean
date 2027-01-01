import Saari.EdgeJets
import Saari.GeneratorOrbit
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Ordinary derivatives of the physical squared distances

The derivatives of the inverse cubes are taken before specializing
to a state with stationary first and second distance derivatives.
-/

noncomputable section
open Filter
open scoped RealInnerProductSpace Topology
namespace Saari.Mechanics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Set ℝ} {t : ℝ}

private theorem next_jet {n : ℕ} {f g : ℝ → ℝ} {a : ℝ}
    (ht : t ∈ interior S) (he : ∀ r ∈ interior S, iteratedDeriv n f r = g r)
    (hd : HasDerivAt g a t) : iteratedDeriv (n+1) f t = a := by
  have h : iteratedDeriv n f =ᶠ[𝓝 t] g :=
    (isOpen_interior.eventually_mem ht).mono he
  rw [iteratedDeriv_succ, h.deriv_eq, hd.deriv]

section OnePair
variable {x v a b : ℝ → E}
  (hx : ∀ r ∈ interior S, HasDerivAt x (v r) r)
  (hv : ∀ r ∈ interior S, HasDerivAt v (a r) r)
  (ha : ∀ r ∈ interior S, HasDerivAt a (b r) r)

include hx in
private theorem edge_one (ht : t ∈ interior S) :
    iteratedDeriv 1 (fun r => ‖x r‖^2) t = 2 * ⟪x t,v t⟫ := by
  rw [iteratedDeriv_one]
  exact (hx t ht).norm_sq.deriv

include hx hv in
private theorem edge_two (ht : t ∈ interior S) :
    iteratedDeriv 2 (fun r => ‖x r‖^2) t = 2 * (⟪x t,a t⟫ + ⟪v t,v t⟫) := by
  exact next_jet (n := 1) ht (g := fun r => 2 * ⟪x r,v r⟫)
    (fun _ hr => edge_one hx hr) (((hx t ht).inner ℝ (hv t ht)).const_mul 2)

include hx hv ha in
private theorem edge_three (ht : t ∈ interior S) :
    iteratedDeriv 3 (fun r => ‖x r‖^2) t =
      2 * (⟪x t,b t⟫ + 3 * ⟪v t,a t⟫) := by
  refine next_jet (n := 2) ht (g := fun r => 2 * (⟪x r,a r⟫ + ⟪v r,v r⟫))
    (fun _ hr => edge_two hx hv hr) ?_
  refine ((((hx t ht).inner ℝ (ha t ht)).add
    ((hv t ht).inner ℝ (hv t ht))).const_mul 2).congr_deriv ?_
  simp only [real_inner_comm]
  ring

include hx hv ha in
private theorem edge_four {d : E} (ht : t ∈ interior S) (hb : HasDerivAt b d t) :
    iteratedDeriv 4 (fun r => ‖x r‖^2) t =
      2 * (⟪x t,d⟫ + 4 * ⟪v t,b t⟫ + 3 * ⟪a t,a t⟫) := by
  refine next_jet (n := 3) ht (g := fun r => 2 * (⟪x r,b r⟫ + 3 * ⟪v r,a r⟫))
    (fun _ hr => edge_three hx hv ha hr) ?_
  refine ((((hx t ht).inner ℝ hb).add
    (((hv t ht).inner ℝ (ha t ht)).const_mul 3)).const_mul 2).congr_deriv ?_
  ring

end OnePair

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {G : ℝ}
  {q v : ℝ → ι → E}

def couplingRate (G : ℝ) (x w : ι → E) (i j : ι) : ℝ :=
  (-3 * G) * (‖x i - x j‖⁻¹)^5 * ⟪x i - x j,w i - w j⟫

def jerk (G : ℝ) (m : ι → ℝ) (x w : ι → E) (i : ι) : E :=
  spring m (coupling G x) w i + spring m (couplingRate G x w) x i

theorem variable_spring_deriv {c d : ℝ → ι → ι → ℝ} (m : ι → ℝ)
    (hx : ∀ i, HasDerivAt (fun s => q s i) (v t i) t)
    (hc : ∀ i j, HasDerivAt (fun s => c s i j) (d t i j) t) (i : ι) :
    HasDerivAt (fun s => spring m (c s) (q s) i)
      (spring m (c t) (v t) i + spring m (d t) (q t) i) t := by
  simp only [spring, ← Finset.sum_add_distrib]
  exact HasDerivAt.sum (A := fun j s => (c s i j*m j) • (q s j-q s i))
    fun j _ => ((hc i j).mul_const (m j)).smul ((hx j).sub (hx i))

namespace SolutionOn
variable (sol : SolutionOn G m S q v)
include sol

theorem coupling_deriv (ht : t ∈ interior S) (i j : ι) :
    HasDerivAt (fun s => coupling G (q s) i j) (couplingRate G (q t) (v t) i j) t := by
  by_cases hij : i=j
  · subst j
    simp only [coupling,couplingRate,sub_self,inner_zero_right,mul_zero]
    exact hasDerivAt_const _ _
  have hr := interior_subset ht
  have hz := sub_ne_zero.mpr ((sol.free t hr).ne hij)
  have h := (inverse_norm_deriv ((sol.dq t hr i).sub (sol.dq t hr j)) hz).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  simp only [coupling,div_eq_mul_inv,← inv_pow]
  refine ((h.pow 3).const_mul G).congr_deriv ?_
  simp only [couplingRate,div_eq_mul_inv,← inv_pow]
  norm_num
  ring

theorem acceleration_deriv (ht : t ∈ interior S) (i : ι) :
    HasDerivAt (fun s => acceleration G m (q s) i) (jerk G m (q t) (v t) i) t := by
  simp_rw [← spring_acceleration]
  exact variable_spring_deriv (q := q) (v := v) (c := fun s => coupling G (q s))
    (d := fun s => couplingRate G (q s) (v s)) (t := t) m
    (fun j => (sol.dq t (interior_subset ht) j).hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
    (sol.coupling_deriv ht) i

theorem rate_stationary (ht : t ∈ interior S) (i j : ι)
    (h₁ : ⟪q t i - q t j,v t i - v t j⟫ = 0)
    (h₂ : ⟪q t i - q t j,acceleration G m (q t) i - acceleration G m (q t) j⟫ +
      ⟪v t i - v t j,v t i - v t j⟫ = 0) :
    HasDerivAt (fun s => couplingRate G (q s) (v s) i j) 0 t := by
  by_cases hij : i=j
  · subst j
    simp only [couplingRate,sub_self,inner_zero_right,mul_zero]
    exact hasDerivAt_const _ _
  have hr := interior_subset ht
  have hu := mem_interior_iff_mem_nhds.mp ht
  have hz := sub_ne_zero.mpr ((sol.free t hr).ne hij)
  have hd := (sol.dq t hr i).sub (sol.dq t hr j)
  have hc := (inverse_norm_deriv hd hz).hasDerivAt hu
  have hb := (hd.hasDerivAt hu).inner ℝ (((sol.dv t hr i).sub (sol.dv t hr j)).hasDerivAt hu)
  refine (((hc.pow 5).const_mul (-3*G)).mul hb).congr_deriv ?_
  simp only [h₁,h₂,mul_zero,zero_mul,add_zero]

theorem jerk_stationary (ht : t ∈ interior S)
    (h₁ : ∀ i j, ⟪q t i - q t j,v t i - v t j⟫ = 0)
    (h₂ : ∀ i j, ⟪q t i - q t j,acceleration G m (q t) i - acceleration G m (q t) j⟫ +
      ⟪v t i - v t j,v t i - v t j⟫ = 0) (i : ι) :
    HasDerivAt (fun s => jerk G m (q s) (v s) i)
      (spring m (coupling G (q t)) (acceleration G m (q t)) i) t := by
  have hr := interior_subset ht
  have hu := mem_interior_iff_mem_nhds.mp ht
  have h := variable_spring_deriv (q := v) (v := fun r => acceleration G m (q r))
    (c := fun r => coupling G (q r)) (d := fun r => couplingRate G (q r) (v r)) (t := t) m
    (fun k => (sol.dv t hr k).hasDerivAt hu) (sol.coupling_deriv ht) i
  have g := variable_spring_deriv (q := q) (v := v) (t := t)
    (c := fun r => couplingRate G (q r) (v r)) (d := fun _ _ _ => 0) m
    (fun k => (sol.dq t hr k).hasDerivAt hu)
    (fun k l => sol.rate_stationary ht k l (h₁ k l) (h₂ k l)) i
  refine (h.add g).congr_deriv ?_
  simp [spring,couplingRate,h₁]

/-- Compute four conditions from ordinary derivatives without assuming that the
inertia or the acceleration coefficients are constant on the trajectory. -/
theorem four_edges (ht : t ∈ interior S)
    (h : ∀ i j, ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
        iteratedDeriv k (fun r => ‖q r i - q r j‖^2) t = 0) :
    FourEdges (q t) (v t) (spring m (coupling G (q t)) (q t))
      (spring m (coupling G (q t)) (v t))
      (spring m (coupling G (q t)) (spring m (coupling G (q t)) (q t))) := by
  let a (r : ℝ) := acceleration G m (q r)
  let b (r : ℝ) := jerk G m (q r) (v r)
  have hx (i j : ι) (r : ℝ) (hr : r ∈ interior S) :
      HasDerivAt (fun s => q s i - q s j) (v r i - v r j) r :=
    ((sol.dq r (interior_subset hr) i).sub (sol.dq r (interior_subset hr) j)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hr)
  have hv (i j : ι) (r : ℝ) (hr : r ∈ interior S) :
      HasDerivAt (fun s => v s i - v s j) (a r i - a r j) r :=
    ((sol.dv r (interior_subset hr) i).sub (sol.dv r (interior_subset hr) j)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hr)
  have ha (i j : ι) (r : ℝ) (hr : r ∈ interior S) :
      HasDerivAt (fun s => a s i - a s j) (b r i - b r j) r :=
    (sol.acceleration_deriv hr i).sub (sol.acceleration_deriv hr j)
  have h₁ (i j : ι) : ⟪q t i - q t j,v t i - v t j⟫ = 0 := by
    have h' := h i j 1 le_rfl (by decide)
    rw [edge_one (v := fun r => v r i - v r j) (hx i j) ht] at h'
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  have h₂ (i j : ι) : ⟪q t i - q t j,a t i - a t j⟫ +
      ⟪v t i - v t j,v t i - v t j⟫ = 0 := by
    have h' := h i j 2 (by decide) (by decide)
    rw [edge_two (v := fun r => v r i - v r j) (a := fun r => a r i - a r j)
      (hx i j) (hv i j) ht] at h'
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  have he : spring m (coupling G (q t)) (v t) = b t := by
    funext i
    simp [b,jerk,spring,couplingRate,h₁]
  rw [spring_acceleration,he]
  refine ⟨h₁,h₂,?_,?_⟩
  · intro i j
    have h' := h i j 3 (by decide) (by decide)
    rw [edge_three (v := fun r => v r i - v r j) (a := fun r => a r i - a r j)
      (b := fun r => b r i - b r j) (hx i j) (hv i j) (ha i j) ht] at h'
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  · intro i j
    have hb := (sol.jerk_stationary ht h₁ h₂ i).sub (sol.jerk_stationary ht h₁ h₂ j)
    have h' := h i j 4 (by decide) le_rfl
    rw [edge_four (v := fun r => v r i - v r j) (a := fun r => a r i - a r j)
      (b := fun r => b r i - b r j) (hx i j) (hv i j) (ha i j) ht hb] at h'
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)

/-- The single-instant test, on an arbitrary nondegenerate interval. -/
theorem rotating_of_four_derivatives [Nonempty ι] [FiniteDimensional ℝ E]
    (ht : t ∈ interior S) (h : ∀ i j, ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      iteratedDeriv k (fun r => ‖q r i - q r j‖^2) t = 0) :
    Rotating m S q v := by
  apply sol.rotating_of_fourGram (interior_subset ht)
  apply FourEdges.toGram sol.mass (coupling_symm _ _)
    (sum_centered sol.mass (q t)) (sum_centered sol.mass (v t))
  apply sol.toCentered.four_edges ht
  intro i j k hk h4
  simpa only [centered_sub] using h i j k hk h4

end SolutionOn
end Saari.Mechanics
