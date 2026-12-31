import Saari.Deficit
import Saari.MechanicsBounds
import Saari.MechanicsRigid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/- A family of exact circular two-body solutions used to test the reductions.
   The gravitational constant, total mass, distance and frequency are one.
   The mass fraction can be arbitrarily small and strictly positive. -/

noncomputable section
open scoped RealInnerProductSpace
namespace Saari.Mechanics.Binary

abbrev Space := EuclideanSpace ℝ (Fin 3)

def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

def radius (t : ℝ) : Space := Real.cos t • axis 0 + Real.sin t • axis 1

def tangent (t : ℝ) : Space := (-Real.sin t) • axis 0 + Real.cos t • axis 1

theorem radius_deriv (t : ℝ) : HasDerivAt radius (tangent t) t :=
  ((Real.hasDerivAt_cos t).smul_const (axis 0)).add
    ((Real.hasDerivAt_sin t).smul_const (axis 1))

theorem tangent_deriv (t : ℝ) : HasDerivAt tangent (-radius t) t := by
  have hd := ((Real.hasDerivAt_sin t).neg.smul_const (axis 0)).add
    ((Real.hasDerivAt_cos t).smul_const (axis 1))
  exact hd.congr_deriv (by rw [radius, neg_add, neg_smul, neg_smul])

theorem axes (i j : Fin 3) : ⟪axis i, axis j⟫ = if i = j then 1 else 0 := by
  simp [axis, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]

theorem radius_norm (t : ℝ) : ‖radius t‖ = 1 := by
  have h : ‖radius t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [radius, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, axes]
    norm_num
    nlinarith only [Real.sin_sq_add_cos_sq t]
  nlinarith only [h, norm_nonneg (radius t)]

def mass (a : ℝ) (i : Fin 2) := if i = 0 then a else 1 - a

def scale (a : ℝ) (i : Fin 2) := if i = 0 then 1 - a else -a

def pos (a t : ℝ) (i : Fin 2) := scale a i • radius t

def vel (a t : ℝ) (i : Fin 2) := scale a i • tangent t

theorem labels : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

theorem separation (a t : ℝ) : pos a t 0 - pos a t 1 = radius t := by
  change (1 - a) • radius t - (-a) • radius t = radius t
  rw [← sub_smul, sub_neg_eq_add, sub_add_cancel, one_smul]

theorem acceleration_eq (a t : ℝ) (i : Fin 2) :
    acceleration 1 (mass a) (pos a t) i = scale a i • (-radius t) := by
  rcases labels i with rfl | rfl
  · rw [acceleration, Fin.sum_univ_two, sub_self, smul_zero, zero_add,
      separation, radius_norm]
    change (-(1 * (1 - a)) / (1 : ℝ) ^ 3) • radius t = (1 - a) • -radius t
    rw [one_mul, one_pow, div_one, neg_smul, smul_neg]
  · rw [acceleration, Fin.sum_univ_two, sub_self, smul_zero, add_zero,
      ← neg_sub (pos a t 0) (pos a t 1), separation, norm_neg, radius_norm]
    simp [mass, scale]

theorem center_eq (a t : ℝ) : center (mass a) (pos a t) = 0 := by
  have h : (∑ i, mass a i • pos a t i) = 0 := by
    rw [Fin.sum_univ_two, pos, pos, smul_smul, smul_smul, ← add_smul]
    change (a * (1 - a) + (1 - a) * (-a)) • radius t = 0
    rw [show a * (1 - a) + (1 - a) * (-a) = 0 by ring, zero_smul]
  rw [center, h, smul_zero]

theorem moment_eq (a t : ℝ) :
    inertia (mass a) (centered (mass a) (pos a t)) = a * (1 - a) := by
  simp only [inertia, centered, center_eq, sub_zero, Fin.sum_univ_two,
    pos, norm_smul, radius_norm, mul_one, Real.norm_eq_abs, sq_abs]
  change a * (1 - a) ^ 2 + (1 - a) * (-a) ^ 2 = a * (1 - a)
  ring

theorem potential_eq (a t : ℝ) :
    potential 1 (mass a) (pos a t) = a * (1 - a) := by
  simp only [potential, Fin.sum_univ_two]
  rw [pairPotential_swap 1 (mass a) (pos a t) 0 1]
  simp [pairPotential, separation, radius_norm, mass]

theorem solution {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    SolutionOn 1 (mass a) Set.univ (pos a) (vel a) where
  gravity := zero_lt_one
  mass i := by
    rcases labels i with rfl | rfl
    · exact ha
    · exact sub_pos.mpr hb
  interval := convex_univ
  nondegenerate := by rw [interior_univ]; exact Set.univ_nonempty
  free t _ := by
    have h : pos a t 0 ≠ pos a t 1 := by
      apply sub_ne_zero.mp
      rw [separation]
      exact norm_ne_zero_iff.mp (by rw [radius_norm]; exact one_ne_zero)
    intro i j he
    rcases labels i with rfl | rfl <;> rcases labels j with rfl | rfl
    · rfl
    · exact (h he).elim
    · exact (h he.symm).elim
    · rfl
  dq t _ i := ((radius_deriv t).const_smul (scale a i)).hasDerivWithinAt
  dv t _ i := by
    rw [acceleration_eq]
    exact ((tangent_deriv t).const_smul (scale a i)).hasDerivWithinAt

theorem rotating {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    Rotating (mass a) Set.univ (pos a) (vel a) :=
  (solution ha hb).rotating_two (I := a * (1 - a)) (fun r _ => moment_eq a r)

theorem kinetic_eq {a : ℝ} (ha : 0 < a) (hb : a < 1) (t : ℝ) :
    kinetic (mass a) (centered (mass a) (vel a t)) = a * (1 - a) / 2 := by
  have hv := (solution ha hb).centered_virial (I := a * (1 - a))
    (fun r _ => moment_eq a r) (Set.mem_univ t)
  rw [potential_eq] at hv
  linarith only [hv]

theorem sharp_separation {a : ℝ} (ha : 0 < a) (hb : a < 1) (t : ℝ) :
    1 * mass a 0 * mass a 1 / potential 1 (mass a) (pos a t) = ‖pos a t 0 - pos a t 1‖ := by
  rw [potential_eq, separation, radius_norm, one_mul]
  exact div_self (mul_pos ha (sub_pos.mpr hb)).ne'

theorem larger_bound_fails {a : ℝ} (ha : 0 < a) (hb : a < 1) (t : ℝ) :
    ¬ 2 * (1 * mass a 0 * mass a 1 / potential 1 (mass a) (pos a t)) ≤
      ‖pos a t 0 - pos a t 1‖ := by
  rw [sharp_separation ha hb, separation, radius_norm]
  norm_num

example (t : ℝ) : kinetic (mass (1 / 100000))
    (centered (mass (1 / 100000)) (vel (1 / 100000) t)) = 99999 / 20000000000 := by
  rw [kinetic_eq (by norm_num) (by norm_num)]
  norm_num

theorem zero_deficit {a : ℝ} (ha : 0 < a) (hb : a < 1) (t : ℝ) :
    deficit (mass a) (centered (mass a) (pos a t)) (centered (mass a) (vel a t)) = 0 :=
  (solution ha hb).deficit_zero_of_rotating (rotating ha hb) (Set.mem_univ t)

#print axioms zero_deficit
#print axioms larger_bound_fails
#print axioms solution
#print axioms rotating
#print axioms kinetic_eq
end Saari.Mechanics.Binary
