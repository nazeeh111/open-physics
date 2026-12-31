import Saari.Mechanics
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pair distances and angular momentum

The pair expression for inertia works in any real inner product space.
Angular momentum is expressed as an alternating form on test directions.
For the three coordinate axes the cyclic components are the usual components
of the angular momentum vector. No rank assumption on the positions is needed.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Saari.Mechanics

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted sum of squared distances, counting each unordered pair once. -/
def pairInertia (m : ι → ℝ) (x : ι → E) : ℝ :=
  (∑ i, ∑ j, m i * m j * ‖x i - x j‖ ^ 2) / 2

theorem pairInertia_origin (m : ι → ℝ) (x : ι → E) :
    pairInertia m x = (∑ i, m i) * inertia m x - ‖∑ i, m i • x i‖ ^ 2 := by
  have hl : (∑ i, ∑ j, m i * m j * ‖x i‖ ^ 2) = inertia m x * ∑ i, m i := by
    rw [inertia, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hr : (∑ i, ∑ j, m i * m j * ‖x j‖ ^ 2) = (∑ i, m i) * inertia m x := by
    rw [inertia, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc : (∑ i, ∑ j, m i * m j * ⟪x i, x j⟫) = ‖∑ i, m i • x i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  calc
    pairInertia m x =
        ((∑ i, ∑ j, m i * m j * ‖x i‖ ^ 2) -
         2 * (∑ i, ∑ j, m i * m j * ⟪x i, x j⟫) +
         (∑ i, ∑ j, m i * m j * ‖x j‖ ^ 2)) / 2 := by
      unfold pairInertia
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [norm_sub_sq_real]
      ring
    _ = _ := by rw [hl, hr, hc]; ring

/-- The pair sum is total mass times the moment of inertia about the center. -/
theorem pairInertia_eq [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (x : ι → E) :
    pairInertia m x = (∑ i, m i) * inertia m (centered m x) := by
  have h := pairInertia_origin m (centered m x)
  rw [sum_centered hm, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  simpa only [pairInertia, centered_sub] using h

/-- Infinitesimal rotation determined by the two test directions. -/
def skew (a b x : E) : E := ⟪a, x⟫ • b - ⟪b, x⟫ • a

theorem skew_sub (a b x y : E) : skew a b (x - y) = skew a b x - skew a b y := by
  simp only [skew, inner_sub_right, sub_smul]
  abel

theorem skew_orthogonal (a b x : E) : ⟪skew a b x, x⟫ = 0 := by
  rw [skew, inner_sub_left, real_inner_smul_left, real_inner_smul_left, mul_comm, sub_self]

theorem skew_deriv {S : Set ℝ} {t : ℝ} {f : ℝ → E} {y : E}
    (a b : E) (hd : HasDerivWithinAt f y S t) :
    HasDerivWithinAt (fun r => skew a b (f r)) (skew a b y) S t := by
  have ha := ((hasDerivWithinAt_const t S a).inner ℝ hd).smul_const b
  have hb := ((hasDerivWithinAt_const t S b).inner ℝ hd).smul_const a
  simpa only [skew, inner_zero_left, add_zero] using ha.sub hb

/-- Angular momentum tested against directions `a` and `b`. -/
def angularMomentum (m : ι → ℝ) (x v : ι → E) (a b : E) : ℝ :=
  pairing m (fun i => skew a b (x i)) v

theorem angularMomentum_expand (m : ι → ℝ) (x v : ι → E) (a b : E) :
    angularMomentum m x v a b =
      ∑ i, m i * (⟪a, x i⟫ * ⟪b, v i⟫ - ⟪b, x i⟫ * ⟪a, v i⟫) := by
  simp only [angularMomentum, pairing, skew, inner_sub_left, real_inner_smul_left]

/-- Each pair force acts along the line of centers. -/
theorem net_torque (G : ℝ) (m : ι → ℝ) (x : ι → E) (a b : E) :
    angularMomentum m x (acceleration G m x) a b = 0 := by
  rw [angularMomentum, work_identity]
  simp only [← skew_sub, pairForce, real_inner_smul_right, skew_orthogonal,
    mul_zero, Finset.sum_const_zero, zero_div]

namespace SolutionOn

variable {G : ℝ} {m : ι → ℝ} {S : Set ℝ} {q v : ℝ → ι → E} {t u I : ℝ}
    (sol : SolutionOn G m S q v)
include sol

theorem pairInertia_constant [Nonempty ι]
    (hC : ∀ r ∈ S, inertia m (centered m (q r)) = I) (ht : t ∈ S) :
    pairInertia m (q t) = (∑ i, m i) * I := by
  rw [pairInertia_eq sol.mass, hC t ht]

theorem angularMomentum_deriv (ht : t ∈ S) (a b : E) :
    HasDerivWithinAt (fun r => angularMomentum m (q r) (v r) a b) 0 S t := by
  rw [← net_torque G m (q t) a b]
  unfold angularMomentum pairing
  refine HasDerivWithinAt.sum (A := fun i r => m i * ⟪skew a b (q r i), v r i⟫)
    fun i _ => ?_
  have h := (skew_deriv a b (sol.dq t ht i)).inner ℝ (sol.dv t ht i)
  exact (h.const_mul (m i)).congr_deriv (by rw [skew_orthogonal, add_zero])

/-- Conservation of every angular momentum component, with no inertia hypothesis. -/
theorem angularMomentum_eq (ht : t ∈ S) (hu : u ∈ S) (a b : E) :
    angularMomentum m (q t) (v t) a b = angularMomentum m (q u) (v u) a b :=
  constant_of_zero_derivative sol.interval (fun _ hr => sol.angularMomentum_deriv hr a b) ht hu

theorem centered_angularMomentum_eq (ht : t ∈ S) (hu : u ∈ S) (a b : E) :
    angularMomentum m (centered m (q t)) (centered m (v t)) a b =
      angularMomentum m (centered m (q u)) (centered m (v u)) a b :=
  sol.toCentered.angularMomentum_eq ht hu a b

end SolutionOn

/-- In three dimensions the cyclic pairs (1,2), (2,0), (0,1) give the
three Cartesian components of the usual angular momentum vector. -/
theorem SolutionOn.angular_component {G : ℝ} {m : ι → ℝ} {S : Set ℝ} {t u : ℝ}
    {q v : ℝ → ι → EuclideanSpace ℝ (Fin 3)} (sol : SolutionOn G m S q v)
    (ht : t ∈ S) (hu : u ∈ S) (a b : Fin 3) :
    (∑ i, m i * (q t i a * v t i b - q t i b * v t i a)) =
    (∑ i, m i * (q u i a * v u i b - q u i b * v u i a)) := by
  simpa only [angularMomentum_expand, EuclideanSpace.inner_single_left, map_one, one_mul]
    using sol.angularMomentum_eq ht hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)

end Saari.Mechanics
