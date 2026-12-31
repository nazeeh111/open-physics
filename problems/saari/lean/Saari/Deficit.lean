import Saari.MechanicsMoments
import Saari.MechanicsRigid
import Saari.MechanicsBounds

/-!
# Angular momentum and the obstruction to asymptotic rigidity

For three-dimensional motion with constant centered inertia the scalar
deficit vanishes at a single time exactly when every distance stays fixed.
The converse uses the axial component of the actual Newton equations.
-/
noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace Saari.Mechanics

abbrev Cartesian := EuclideanSpace ℝ (Fin 3)

/-- The right-handed cross product written in Cartesian components. -/
def cross3 (x y : Cartesian) : Cartesian :=
  !₂[x 1*y 2 - x 2*y 1, x 2*y 0 - x 0*y 2, x 0*y 1 - x 1*y 0]

private lemma components (x y : Cartesian) :
    ⟪x, y⟫ = y 0 * x 0 + (y 1 * x 1 + y 2 * x 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

private lemma cross_orth (x y : Cartesian) : ⟪x, cross3 x y⟫ = 0 := by
  rw [components]
  change (x 1*y 2 - x 2*y 1)*x 0 + ((x 2*y 0 - x 0*y 2)*x 1 +
    (x 0*y 1 - x 1*y 0)*x 2) = 0
  ring

private lemma cross_orth_right (x y : Cartesian) : ⟪cross3 x y, y⟫ = 0 := by
  rw [components]
  change y 0*(x 1*y 2 - x 2*y 1) + (y 1*(x 2*y 0 - x 0*y 2) +
    y 2*(x 0*y 1 - x 1*y 0)) = 0
  ring

private lemma cross_sub (w x y : Cartesian) : cross3 w (x-y) = cross3 w x - cross3 w y := by
  ext i
  have h : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases h i with rfl | rfl | rfl <;>
    simp [cross3, PiLp.sub_apply] <;> ring

private lemma lagrange3 (x v a : Cartesian) :
    ‖v - cross3 a x‖ ^ 2 + ⟪a,x⟫ ^ 2 =
      ‖v‖ ^ 2 + ‖x‖ ^ 2 * ‖a‖ ^ 2 - 2 * ⟪a,cross3 x v⟫ := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [components]
  simp [cross3]
  ring

variable {ι : Type*} [Fintype ι]

/-- Angular momentum of the supplied coordinates. Use centered lists in the deficit. -/
def angularVector (m : ι → ℝ) (x v : ι → Cartesian) : Cartesian :=
  ∑ i, m i • cross3 (x i) (v i)

def deficit (m : ι → ℝ) (x v : ι → Cartesian) : ℝ :=
  inertia m x * inertia m v - ‖angularVector m x v‖ ^ 2

def discrepancy (m : ι → ℝ) (x v : ι → Cartesian) (a : Cartesian) : ℝ :=
  ∑ i, m i * (‖v i - cross3 a (x i)‖ ^ 2 + ⟪a,x i⟫ ^ 2)

lemma complete_square (m : ι → ℝ) (x v : ι → Cartesian) (a : Cartesian) :
    inertia m x * discrepancy m x v a =
      deficit m x v + ‖inertia m x • a - angularVector m x v‖ ^ 2 := by
  have h : discrepancy m x v a = inertia m v + inertia m x * ‖a‖^2 -
      2 * ⟪a, angularVector m x v⟫ := by
    unfold discrepancy inertia angularVector
    rw [inner_sum, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [lagrange3, real_inner_smul_right]
    ring
  rw [h, deficit, norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

variable {m : ι → ℝ} {x v : ι → Cartesian}

lemma discrepancy_nonneg (hm : ∀ i, 0 < m i) (x v : ι → Cartesian) (a : Cartesian) :
    0 ≤ discrepancy m x v a :=
  sum_nonneg fun i _ => mul_nonneg (hm i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma discrepancy_zero (hm : ∀ i, 0 < m i) {a : Cartesian}
    (h : discrepancy m x v a = 0) (i : ι) :
    v i = cross3 a (x i) ∧ ⟪a, x i⟫ = 0 := by
  have he := (sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (univ : Finset ι)) => mul_nonneg (hm j).le
      (add_nonneg (sq_nonneg ‖v j - cross3 a (x j)‖) (sq_nonneg ⟪a,x j⟫)))).mp h i (mem_univ i)
  have hsum := (mul_eq_zero.mp he).resolve_left (hm i).ne'
  have h1 : ‖v i - cross3 a (x i)‖ = 0 := by nlinarith [sq_nonneg ⟪a,x i⟫]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp h1), by nlinarith [sq_nonneg ‖v i - cross3 a (x i)‖]⟩

private theorem inertia_ne_zero [Nontrivial ι] (hm : ∀ i, 0 < m i)
    (hx : Function.Injective x) : inertia m x ≠ 0 := by
  intro he
  have h0 (i : ι) : x i = 0 := by
    have hu := (sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (univ : Finset ι)) =>
        mul_nonneg (hm j).le (sq_nonneg ‖x j‖))).mp he i (mem_univ _)
    have hv := (mul_eq_zero.mp hu).resolve_left (hm i).ne'
    exact norm_eq_zero.mp (by nlinarith)
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  exact hij (hx ((h0 i).trans (h0 j).symm))

theorem deficit_nonneg [Nontrivial ι] (hm : ∀ i, 0 < m i) (hx : Function.Injective x)
    (v : ι → Cartesian) : 0 ≤ deficit m x v := by
  have hi : 0 ≤ inertia m x := sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)
  have hn := inertia_ne_zero hm hx
  have ht := complete_square m x v ((inertia m x)⁻¹ • angularVector m x v)
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero] at ht
  rw [← ht]
  exact mul_nonneg hi (discrepancy_nonneg hm x v _)

/-- All the positions lie in a plane perpendicular to the rotation vector.
The assumption is the projection of the accelerations, not of the positions. -/
private theorem axial_vanish [Nonempty ι] {G : ℝ} (hG : 0 < G) (hm : ∀ i, 0 < m i)
    (hx : Function.Injective x) (hx0 : (∑ i, m i • x i) = 0) (a : Cartesian)
    (ha : ∀ i, ⟪a, acceleration G m x i⟫ = 0) (i : ι) : ⟪a,x i⟫ = 0 := by
  have hdiff (i j : ι) : ⟪a,x i⟫ = ⟪a,x j⟫ := by
    obtain ⟨u,_,hu⟩ := exists_max_image univ (fun k => ⟪a, x k⟫) univ_nonempty
    have hn (k : ι) (_ : k ∈ (univ : Finset ι)) :
        (-(G*m k)/‖x u - x k‖^3) * (⟪a,x u⟫ - ⟪a,x k⟫) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hG (hm k)).le)
          (pow_nonneg (norm_nonneg _) _)) (sub_nonneg.mpr (hu k (mem_univ _)))
    have he := ha u
    simp only [acceleration, inner_sum, real_inner_smul_right, inner_sub_right] at he
    have heq (k : ι) : ⟪a,x u⟫ = ⟪a,x k⟫ := by
      by_cases h : u = k
      · rw [h]
      have h0 := (sum_eq_zero_iff_of_nonpos hn).mp he k (mem_univ _)
      have hz := div_ne_zero (neg_ne_zero.mpr (mul_pos hG (hm k)).ne')
        (pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.ne h))))
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hz)
    exact (heq i).symm.trans (heq j)
  have hsum : ⟪a, ∑ j, m j • x j⟫ = (∑ j, m j) * ⟪a,x i⟫ := by
    rw [inner_sum, sum_mul]
    exact sum_congr rfl fun j _ => by rw [real_inner_smul_right, hdiff j i]
  rw [hx0, inner_zero_right] at hsum
  exact (mul_eq_zero.mp hsum.symm).resolve_left (sum_pos (fun j _ => hm j) univ_nonempty).ne'

private lemma angular_component_eq (m : ι → ℝ) (x v : ι → Cartesian) (k : Fin 3) :
    angularVector m x v k = ∑ i, m i * (cross3 (x i) (v i)) k := by
  have he (w : Cartesian) : ⟪EuclideanSpace.single k (1:ℝ), w⟫ = w k := by
    simp [EuclideanSpace.inner_single_left]
  rw [← he (angularVector m x v), angularVector, inner_sum]
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_right, he]

namespace SolutionOn
variable {G I t u : ℝ} {S : Set ℝ} {q v : ℝ → ι → Cartesian}
    (sol : SolutionOn G m S q v)
include sol

theorem angularVector_eq (ht : t ∈ S) (hu : u ∈ S) :
    angularVector m (q t) (v t) = angularVector m (q u) (v u) := by
  apply PiLp.ext
  intro k
  rw [angular_component_eq, angular_component_eq]
  have h : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases h k with rfl | rfl | rfl
  · exact sol.angular_component ht hu 1 2
  · exact sol.angular_component ht hu 2 0
  · exact sol.angular_component ht hu 0 1

theorem deficit_eq (hc : ∀ r ∈ S, inertia m (centered m (q r)) = I)
    (ht : t ∈ S) (hu : u ∈ S) :
    deficit m (centered m (q t)) (centered m (v t)) =
      deficit m (centered m (q u)) (centered m (v u)) := by
  have hk := sol.centered_kinetic_eq hc ht hu
  unfold kinetic at hk
  have he : inertia m (centered m (v t)) = inertia m (centered m (v u)) := by linarith
  have hl := sol.toCentered.angularVector_eq ht hu
  unfold deficit
  rw [hc t ht, hc u hu, he, hl]

variable [Nontrivial ι]
/-- Any rigid solution satisfies equality, including at a collinear configuration. -/
theorem deficit_zero_of_rotating (hr : Rotating m S q v) (ht : t ∈ S) :
    deficit m (centered m (q t)) (centered m (v t)) = 0 := by
  obtain ⟨ω,hw⟩ := hr.angular_velocity
  let a : Cartesian := !₂[ω 0, ω 1, ω 2]
  have hv (r : ℝ) (hr' : r ∈ S) (i : ι) :
      centered m (v r) i = cross3 a (centered m (q r) i) := by
    apply PiLp.ext
    intro k
    have h : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases h k with rfl | rfl | rfl
    · exact (hw r hr' i).1
    · exact (hw r hr' i).2.1
    · exact (hw r hr' i).2.2
  have ha (i : ι) : ⟪a, acceleration G m (centered m (q t)) i⟫ = 0 := by
    have hl (r : ℝ) (hr' : r ∈ S) : ⟪a, centered m (v r) i⟫ = 0 := by
      rw [hv r hr' i, cross_orth]
    have hd := (hasDerivWithinAt_const t S a).inner ℝ (sol.toCentered.dv t ht i)
    have h := zero_derivative_of_constant sol.interval sol.nondegenerate
      (f := fun r => ⟪a, centered m (v r) i⟫) hl ht hd
    simpa only [inner_zero_left, add_zero] using h
  have hz := axial_vanish sol.gravity sol.mass (sol.toCentered.free t ht)
    (sum_centered sol.mass (q t)) a ha
  have h0 : discrepancy m (centered m (q t)) (centered m (v t)) a = 0 := by
    exact sum_eq_zero fun i _ => by simp [hv t ht i, hz i]
  have he := complete_square m (centered m (q t)) (centered m (v t)) a
  rw [h0, mul_zero] at he
  have hn := deficit_nonneg sol.mass (sol.toCentered.free t ht) (centered m (v t))
  have hs := sq_nonneg ‖inertia m (centered m (q t)) • a -
    angularVector m (centered m (q t)) (centered m (v t))‖
  exact le_antisymm (by linarith only [he, hs]) hn

/-- The deficit at one time detects rigid rotation on the whole interval. -/
theorem deficit_zero_iff (hc : ∀ r ∈ S, inertia m (centered m (q r)) = I)
    (ht : t ∈ S) :
    deficit m (centered m (q t)) (centered m (v t)) = 0 ↔ Rotating m S q v := by
  refine ⟨fun he => ?_, fun hr => sol.deficit_zero_of_rotating hr ht⟩
  apply sol.rotating_of_fixed_distances
  intro s hs u hu i j
  have hd (r : ℝ) (hr : r ∈ S) :
      HasDerivWithinAt (fun z => ‖q z i - q z j‖ ^ 2) 0 S r := by
    let x := centered m (q r)
    let w := centered m (v r)
    let a := (inertia m x)⁻¹ • angularVector m x w
    have hn : inertia m x ≠ 0 := inertia_ne_zero sol.mass (sol.toCentered.free r hr)
    have hz : deficit m x w = 0 := (sol.deficit_eq hc hr ht).trans he
    have heq : discrepancy m x w a = 0 := by
      have h := complete_square m x w a
      dsimp only [a] at h
      rw [hz, smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self, norm_zero,
        zero_pow (by decide : 2 ≠ 0), add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hn
    have hv : v r i - v r j = cross3 a (q r i - q r j) := by
      rw [← centered_sub m (q r), ← centered_sub m (v r), cross_sub]
      exact congrArg₂ (fun x y : Cartesian => x - y) (discrepancy_zero sol.mass heq i).1
        (discrepancy_zero sol.mass heq j).1
    refine ((sol.dq r hr i).sub (sol.dq r hr j)).norm_sq.congr_deriv ?_
    rw [hv, real_inner_comm, cross_orth_right, mul_zero]
  have h := constant_of_zero_derivative sol.interval hd hs hu
  nlinarith [norm_nonneg (q s i - q s j), norm_nonneg (q u i - q u j)]

theorem deficit_pos_iff (hc : ∀ r ∈ S, inertia m (centered m (q r)) = I)
    (ht : t ∈ S) :
    0 < deficit m (centered m (q t)) (centered m (v t)) ↔ ¬ Rotating m S q v := by
  rw [← sol.deficit_zero_iff hc ht]
  exact (lt_iff_le_and_ne.trans (and_iff_right
    (deficit_nonneg sol.mass (sol.toCentered.free t ht) (centered m (v t))))).trans ne_comm

end SolutionOn
end Saari.Mechanics
