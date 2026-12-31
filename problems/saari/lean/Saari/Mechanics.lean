import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Newtonian dynamics on an interval

All sums range over a finite set of labels. The potential `U` is positive for at
least two distinct bodies. We count ordered pairs and divide by two. Mathlib
defines division by zero as zero, so the diagonal contributes zero. Distinct
labels are explicitly required to have distinct positions.

Derivatives are taken within the time interval, including at any endpoints it
contains. The trajectories need no regularity outside that interval.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Saari.Mechanics

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar moment of inertia about the origin of the given coordinates. -/
def inertia (m : ι → ℝ) (x : ι → E) : ℝ := ∑ i, m i * ‖x i‖ ^ 2

def kinetic (m : ι → ℝ) (v : ι → E) : ℝ := inertia m v / 2

def pairing (m : ι → ℝ) (x y : ι → E) : ℝ := ∑ i, m i * ⟪x i, y i⟫

def pairPotential (G : ℝ) (m : ι → ℝ) (x : ι → E) (i j : ι) : ℝ :=
  G * m i * m j / ‖x i - x j‖

def potential (G : ℝ) (m : ι → ℝ) (x : ι → E) : ℝ :=
  (∑ i, ∑ j, pairPotential G m x i j) / 2

def acceleration (G : ℝ) (m : ι → ℝ) (x : ι → E) (i : ι) : E :=
  ∑ j, (-(G * m j) / ‖x i - x j‖ ^ 3) • (x i - x j)

def pairForce (G : ℝ) (m : ι → ℝ) (x : ι → E) (i j : ι) : E :=
  (-(G * m i * m j) / ‖x i - x j‖ ^ 3) • (x i - x j)

def center (m : ι → ℝ) (x : ι → E) : E :=
  (∑ i, m i)⁻¹ • ∑ i, m i • x i

def centered (m : ι → ℝ) (x : ι → E) (i : ι) : E := x i - center m x

/-- A collision-free solution of the Newtonian point-mass equations on a
nondegenerate interval. The origin and the velocity of the frame are arbitrary. -/
structure SolutionOn (G : ℝ) (m : ι → ℝ) (S : Set ℝ) (q v : ℝ → ι → E) : Prop where
  gravity : 0 < G
  mass : ∀ i, 0 < m i
  interval : Convex ℝ S
  nondegenerate : (interior S).Nonempty
  free : ∀ t ∈ S, Function.Injective (q t)
  dq : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun u => q u i) (v t i) S t
  dv : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun u => v u i) (acceleration G m (q t) i) S t

section Pairs

variable (G : ℝ) (m : ι → ℝ) (x w : ι → E)

omit [Fintype ι] in
theorem pairForce_swap (i j : ι) : pairForce G m x j i = -pairForce G m x i j := by
  unfold pairForce
  rw [norm_sub_rev (x j), ← neg_sub (x i) (x j), smul_neg, mul_right_comm G (m j) (m i)]

theorem mass_acceleration (i : ι) :
    m i • acceleration G m x i = ∑ j, pairForce G m x i j := by
  unfold acceleration pairForce
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  ring

theorem net_force : (∑ i, m i • acceleration G m x i) = 0 := by
  simp only [mass_acceleration]
  apply (neg_eq_self ℝ E).mp
  rw [← Finset.sum_neg_distrib, Finset.sum_comm (f := fun i j => pairForce G m x i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (pairForce_swap G m x i j).symm

/-- Pair cancellation with arbitrary test velocities. -/
theorem work_identity :
    pairing m w (acceleration G m x) =
      (∑ i, ∑ j, ⟪w i - w j, pairForce G m x i j⟫) / 2 := by
  have h : pairing m w (acceleration G m x) =
      ∑ i, ∑ j, ⟪w i, pairForce G m x i j⟫ := by
    unfold pairing
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_inner_smul_right, mass_acceleration, inner_sum]
  have h' : pairing m w (acceleration G m x) =
      ∑ i, ∑ j, -⟪w j, pairForce G m x i j⟫ := by
    rw [h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pairForce_swap G m x i j, inner_neg_right]
  simp only [inner_sub_left]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, ← h, ← h']
  ring

omit [Fintype ι] in
theorem pair_virial (i j : ι) :
    ⟪x i - x j, pairForce G m x i j⟫ = -pairPotential G m x i j := by
  unfold pairForce pairPotential
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases h : ‖x i - x j‖ = 0
  · simp [h]
  · field_simp
    ring

theorem virial_identity : pairing m x (acceleration G m x) = -potential G m x := by
  rw [work_identity]
  simp only [pair_virial, Finset.sum_neg_distrib, potential, neg_div]

end Pairs

variable {G : ℝ} {m : ι → ℝ} {S : Set ℝ} {q v : ℝ → ι → E} {t u : ℝ}

theorem constant_of_zero_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hs : Convex ℝ S) (hd : ∀ r ∈ S, HasDerivWithinAt f 0 S r)
    (ht : t ∈ S) (hu : u ∈ S) : f t = f u := by
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (fun _ _ => by simp) hu ht
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem zero_derivative_of_constant {f : ℝ → ℝ} {a b : ℝ}
    (hs : Convex ℝ S) (hne : (interior S).Nonempty)
    (hf : ∀ r ∈ S, f r = a) (ht : t ∈ S) (hd : HasDerivWithinAt f b S t) : b = 0 := by
  have h : HasDerivWithinAt f 0 S t :=
    (hasDerivWithinAt_const t S a).congr_of_mem hf ht
  have huniq := uniqueDiffOn_convex hs hne t ht
  exact (hd.derivWithin huniq).symm.trans (h.derivWithin huniq)

theorem inertia_deriv (m : ι → ℝ)
    (hd : ∀ i, HasDerivWithinAt (fun r => q r i) (v t i) S t) :
    HasDerivWithinAt (fun r => inertia m (q r)) (2 * pairing m (q t) (v t)) S t := by
  unfold inertia pairing
  rw [Finset.mul_sum]
  refine HasDerivWithinAt.sum (A := fun i r => m i * ‖q r i‖ ^ 2) fun i _ => ?_
  exact ((hd i).norm_sq.const_mul (m i)).congr_deriv (by ring)

theorem inverse_norm_deriv {f : ℝ → E} {y : E}
    (hd : HasDerivWithinAt f y S t) (hne : f t ≠ 0) :
    HasDerivWithinAt (fun r => ‖f r‖⁻¹) (-⟪f t, y⟫ / ‖f t‖ ^ 3) S t := by
  have hn := norm_ne_zero_iff.mpr hne
  have h := hd.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine (h.inv hn).congr_deriv ?_
  field_simp
  ring

theorem center_deriv (m : ι → ℝ) {y : ι → E}
    (hd : ∀ i, HasDerivWithinAt (fun r => q r i) (y i) S t) :
    HasDerivWithinAt (fun r => center m (q r)) (center m y) S t := by
  unfold center
  refine HasDerivWithinAt.const_smul _ ?_
  exact HasDerivWithinAt.sum (A := fun i r => m i • q r i)
    fun i _ => (hd i).const_smul (m i)

theorem centered_sub (m : ι → ℝ) (x : ι → E) (i j : ι) :
    centered m x i - centered m x j = x i - x j :=
  sub_sub_sub_cancel_right _ _ _

theorem sum_centered [Nonempty ι] (hm : ∀ i, 0 < m i) (x : ι → E) :
    (∑ i, m i • centered m x i) = 0 := by
  have h : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  simp only [centered, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [center, smul_smul, mul_inv_cancel₀ h.ne', one_smul, sub_self]

theorem acceleration_centered (G : ℝ) (m : ι → ℝ) (x : ι → E) (i : ι) :
    acceleration G m (centered m x) i = acceleration G m x i := by
  simp only [acceleration, centered_sub]

theorem potential_centered (G : ℝ) (m : ι → ℝ) (x : ι → E) :
    potential G m (centered m x) = potential G m x := by
  simp only [potential, pairPotential, centered_sub]

namespace SolutionOn
variable (sol : SolutionOn G m S q v)
include sol

theorem center_velocity_deriv (ht : t ∈ S) :
    HasDerivWithinAt (fun r => center m (v r)) 0 S t := by
  have h := center_deriv (q := v) (y := acceleration G m (q t)) m (sol.dv t ht)
  simpa only [center, net_force, smul_zero] using h

theorem center_velocity_eq (ht : t ∈ S) (hu : u ∈ S) : center m (v t) = center m (v u) :=
  constant_of_zero_derivative sol.interval (fun _ hr => sol.center_velocity_deriv hr) ht hu

/-- The barycentric frame moves at constant velocity in the initial frame. -/
theorem center_affine (ht : t ∈ S) (hu : u ∈ S) :
    center m (q t) = center m (q u) + (t - u) • center m (v u) := by
  have h : ∀ r ∈ S, HasDerivWithinAt
      (fun a => center m (q a) - (a - u) • center m (v u)) 0 S r := by
    intro r hr
    have hq := center_deriv (q := q) (y := v r) m (sol.dq r hr)
    have hd := ((hasDerivWithinAt_id r S).sub_const u).smul_const (center m (v u))
    refine (hq.sub hd).congr_deriv ?_
    rw [sol.center_velocity_eq hr hu, one_smul, sub_self]
  have he := constant_of_zero_derivative sol.interval h ht hu
  rw [sub_self, zero_smul, sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

theorem toCentered :
    SolutionOn G m S (fun r => centered m (q r)) (fun r => centered m (v r)) where
  gravity := sol.gravity
  mass := sol.mass
  interval := sol.interval
  nondegenerate := sol.nondegenerate
  free t ht := by
    intro i j hij
    exact sol.free t ht (sub_left_inj.mp hij)
  dq t ht i := (sol.dq t ht i).sub (center_deriv (q := q) (y := v t) m (sol.dq t ht))
  dv t ht i := by
    rw [acceleration_centered]
    exact ((sol.dv t ht i).sub (sol.center_velocity_deriv ht)).congr_deriv (sub_zero _)

theorem pairPotential_deriv (ht : t ∈ S) (i j : ι) :
    HasDerivWithinAt (fun r => pairPotential G m (q r) i j)
      ⟪v t i - v t j, pairForce G m (q t) i j⟫ S t := by
  by_cases hij : i = j
  · subst j
    simpa [pairPotential] using hasDerivWithinAt_const t S (0 : ℝ)
  have hd := (sol.dq t ht i).sub (sol.dq t ht j)
  have hn : q t i - q t j ≠ 0 := sub_ne_zero.mpr (fun e => hij (sol.free t ht e))
  have h := (inverse_norm_deriv hd hn).const_mul (G * m i * m j)
  unfold pairPotential pairForce
  simp only [div_eq_mul_inv] at h ⊢
  refine h.congr_deriv ?_
  rw [real_inner_smul_right, real_inner_comm (v t i - v t j)]
  ring

theorem potential_deriv (ht : t ∈ S) :
    HasDerivWithinAt (fun r => potential G m (q r))
      (pairing m (v t) (acceleration G m (q t))) S t := by
  rw [work_identity]
  unfold potential
  refine HasDerivWithinAt.div_const ?_ 2
  refine HasDerivWithinAt.sum (A := fun i r => ∑ j, pairPotential G m (q r) i j) fun i _ => ?_
  exact HasDerivWithinAt.sum (A := fun j r => pairPotential G m (q r) i j)
    fun j _ => sol.pairPotential_deriv ht i j

theorem kinetic_deriv (ht : t ∈ S) :
    HasDerivWithinAt (fun r => kinetic m (v r))
      (pairing m (v t) (acceleration G m (q t))) S t := by
  have hd := inertia_deriv (q := v) (v := fun r => acceleration G m (q r)) m (sol.dv t ht)
  exact (hd.div_const 2).congr_deriv (by ring)

/-- Conservation of total energy with the positive potential convention. -/
theorem energy_eq (ht : t ∈ S) (hu : u ∈ S) :
    kinetic m (v t) - potential G m (q t) = kinetic m (v u) - potential G m (q u) := by
  refine constant_of_zero_derivative (f := fun r => kinetic m (v r) - potential G m (q r))
    sol.interval (fun r hr => ?_) ht hu
  exact ((sol.kinetic_deriv hr).sub (sol.potential_deriv hr)).congr_deriv (sub_self _)

/-- The Lagrange–Jacobi identity in first-order form for half the inertia derivative. -/
theorem pairing_deriv (ht : t ∈ S) :
    HasDerivWithinAt (fun r => pairing m (q r) (v r))
      (2 * kinetic m (v t) - potential G m (q t)) S t := by
  have h : 2 * kinetic m (v t) - potential G m (q t) =
      pairing m (q t) (acceleration G m (q t)) + inertia m (v t) := by
    rw [virial_identity]
    unfold kinetic
    ring
  rw [h]
  unfold pairing inertia
  rw [← Finset.sum_add_distrib]
  refine HasDerivWithinAt.sum (A := fun i r => m i * ⟪q r i, v r i⟫) fun i _ => ?_
  refine (((sol.dq t ht i).inner ℝ (sol.dv t ht i)).const_mul (m i)).congr_deriv ?_
  rw [real_inner_self_eq_norm_sq]
  ring

variable {I : ℝ} (hI : ∀ r ∈ S, inertia m (q r) = I)
include hI

theorem pairing_zero (ht : t ∈ S) : pairing m (q t) (v t) = 0 := by
  have hd := inertia_deriv (q := q) (v := v) m (sol.dq t ht)
  have hz := zero_derivative_of_constant sol.interval sol.nondegenerate hI ht hd
  linarith only [hz]

theorem virial (ht : t ∈ S) : 2 * kinetic m (v t) = potential G m (q t) := by
  exact sub_eq_zero.mp (zero_derivative_of_constant sol.interval sol.nondegenerate
    (fun _ hr => sol.pairing_zero hI hr) ht (sol.pairing_deriv ht))

theorem kinetic_eq (ht : t ∈ S) (hu : u ∈ S) : kinetic m (v t) = kinetic m (v u) := by
  linarith only [sol.virial hI ht, sol.virial hI hu, sol.energy_eq ht hu]

theorem potential_eq (ht : t ∈ S) (hu : u ∈ S) :
    potential G m (q t) = potential G m (q u) := by
  rw [← sol.virial hI ht, ← sol.virial hI hu, sol.kinetic_eq hI ht hu]

omit hI
variable (hC : ∀ r ∈ S, inertia m (centered m (q r)) = I)
include hC

theorem centered_virial (ht : t ∈ S) :
    2 * kinetic m (centered m (v t)) = potential G m (q t) := by
  simpa only [potential_centered] using sol.toCentered.virial hC ht

theorem centered_kinetic_eq (ht : t ∈ S) (hu : u ∈ S) :
    kinetic m (centered m (v t)) = kinetic m (centered m (v u)) :=
  sol.toCentered.kinetic_eq hC ht hu

theorem potential_eq_of_centered_inertia (ht : t ∈ S) (hu : u ∈ S) :
    potential G m (q t) = potential G m (q u) := by
  simpa only [potential_centered] using sol.toCentered.potential_eq hC ht hu

end SolutionOn
end Saari.Mechanics
