import Saari

/- A downstream test using three Cartesian dimensions, an arbitrary number of
   bodies, and the explicit equations of motion. -/

open Saari.Mechanics
noncomputable section
namespace Saari.Mechanics.Acceptance

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem reductions {n : ℕ} (hn : 2 ≤ n)
    {G I u : ℝ} {S : Set ℝ} {m : Fin n → ℝ}
    {q v : ℝ → Fin n → Space}
    (hG : 0 < G) (hm : ∀ i, 0 < m i)
    (hs : Convex ℝ S) (hne : (interior S).Nonempty)
    (hf : ∀ t ∈ S, Function.Injective (q t))
    (hq : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun s => q s i) (v t i) S t)
    (hv : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun s => v s i)
      (∑ j, (-(G * m j) / ‖q t i - q t j‖ ^ 3) • (q t i - q t j)) S t)
    (hI : ∀ t ∈ S, (∑ i, m i * ‖q t i - center m (q t)‖ ^ 2) = I) (hu : u ∈ S) :
    (∀ t ∈ S, center m (q t) = center m (q u) + (t - u) • center m (v u) ∧
      center m (v t) = center m (v u) ∧
      potential G m (q t) = potential G m (q u) ∧
      kinetic m (centered m (v t)) = kinetic m (centered m (v u)) ∧
      2 * kinetic m (centered m (v t)) = potential G m (q t) ∧
      kinetic m (centered m (v t)) - potential G m (q t) < 0 ∧
      (∑ i, ∑ j, m i * m j * ‖q t i - q t j‖ ^ 2) / 2 = (∑ i, m i) * I ∧
      (∀ i, ‖q t i - center m (q t)‖ ≤ Real.sqrt (I / m i)) ∧
      (∀ i, ‖v t i - center m (v t)‖ ≤ Real.sqrt (potential G m (q u) / m i)) ∧
      (∀ i j, i ≠ j → 0 < G * m i * m j / potential G m (q u) ∧
        G * m i * m j / potential G m (q u) ≤ ‖q t i - q t j‖) ∧
      (∀ a b : Fin 3,
        (∑ i, m i * (q t i a * v t i b - q t i b * v t i a)) =
        (∑ i, m i * (q u i a * v u i b - q u i b * v u i a)))) ∧
    IsCompact (closure (phase m q v '' S)) ∧
    (∀ p ∈ closure (phase m q v '' S), Function.Injective p.1) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ closure (phase m q v '' S),
        ∀ i j, i ≠ j → δ ≤ ‖p.1 i - p.1 j‖) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have sol : SolutionOn G m S q v := ⟨hG, hm, hs, hne, hf, hq, hv⟩
  have hc : ∀ t ∈ S, inertia m (centered m (q t)) = I := hI
  refine ⟨?_, sol.compact_closure hc, fun _ hp => sol.closure_free hc hp,
    sol.uniform_separation hc⟩
  intro t ht
  exact ⟨sol.center_affine ht hu, sol.center_velocity_eq ht hu,
    sol.potential_eq_of_centered_inertia hc ht hu, sol.centered_kinetic_eq hc ht hu,
    sol.centered_virial hc ht, sol.centered_energy_negative hc ht, sol.pairInertia_constant hc ht,
    sol.position_bound hc ht, sol.velocity_bound hc hu ht,
    fun _ _ hij => sol.pair_separation hc hu ht hij, sol.angular_component ht hu⟩

#print axioms reductions
#print axioms SolutionOn.energy_eq
#print axioms SolutionOn.pairing_deriv
#print axioms SolutionOn.centered_angularMomentum_eq
#print axioms SolutionOn.compact_closure
#print axioms SolutionOn.uniform_separation
#print axioms pairInertia_eq
#print axioms SolutionOn.closure_free

end Saari.Mechanics.Acceptance
end
open Saari.Mechanics

section
variable {n : ℕ} {G I t u : ℝ} {S : Set ℝ} {m : Fin n → ℝ}
  {q v : ℝ → Fin n → EuclideanSpace ℝ (Fin 3)}
  (sol : SolutionOn G m S q v) (hC : ∀ r ∈ S, inertia m (centered m (q r)) = I)

include sol hC

example (a b : Fin n → Fin n → ℝ)
    (hline : ∀ r ∈ S, ∃ α : ℝ, ∀ i j, ‖q r i - q r j‖ ^ 2 = a i j + α * b i j)
    (ht : t ∈ S) (hu : u ∈ S) (i j : Fin n) : ‖q t i - q t j‖ = ‖q u i - q u j‖ :=
  sol.fixed_distances_of_line hC a b hline ht hu i j

example [Nonempty (Fin n)] (a b c : Fin n → Fin n → ℝ)
    (hb : (∑ i, ∑ j, m i * m j * b i j) ≠ 0)
    (hplane : ∀ r ∈ S, ∃ α β : ℝ, ∀ i j,
      ‖q r i - q r j‖ ^ 2 = a i j + α * b i j + β * c i j)
    (ht : t ∈ S) (hu : u ∈ S) (i j : Fin n) : ‖q t i - q t j‖ = ‖q u i - q u j‖ :=
  sol.fixed_distances_of_plane hC a b c hb hplane ht hu i j

#print axioms SolutionOn.fixed_distances_of_line
#print axioms SolutionOn.fixed_distances_of_plane
end

open Saari.Mechanics
open scoped RealInnerProductSpace
noncomputable section
namespace Saari.Mechanics.Acceptance

abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {G I : ℝ} {S : Set ℝ} {m : Fin n → ℝ}
    {q v : ℝ → Fin n → R3}

/-- A single angular velocity vector suffices for every body and every time. -/
def ConstantAngularVelocity (m : Fin n → ℝ) (S : Set ℝ) (q v : ℝ → Fin n → R3) : Prop :=
  ∃ ω : Fin 3 → ℝ, ∀ t ∈ S, ∀ k,
    let x := q t k - center m (q t)
    let w := v t k - center m (v t)
    w 0 = ω 1 * x 2 - ω 2 * x 1 ∧
    w 1 = ω 2 * x 0 - ω 0 * x 2 ∧
    w 2 = ω 0 * x 1 - ω 1 * x 0

theorem fixed_spatial (hn : 2 ≤ n) (sol : SolutionOn G m S q v)
    (hd : ∀ t ∈ S, ∀ u ∈ S, ∀ i j, ‖q t i - q t j‖ = ‖q u i - q u j‖) :
    ConstantAngularVelocity m S q v := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact (sol.rotating_of_fixed_distances hd).angular_velocity

/-- At one interior instant the four derivatives of every squared distance
vanish. No hypothesis about inertia or any later measurements is required. -/
theorem four_distance_derivatives (hn : 2 ≤ n) (sol : SolutionOn G m S q v)
    {t : ℝ} (ht : t ∈ interior S)
    (hd : ∀ i j, ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      iteratedDeriv k (fun r => ‖q r i - q r j‖^2) t = 0) :
    ConstantAngularVelocity m S q v := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact (sol.rotating_of_four_derivatives ht hd).angular_velocity

#print axioms FourGram.velocity
#print axioms FourGram.generator
#print axioms FourEdges.toGram
#print axioms zero_linear_motion
#print axioms acceleration_skew
#print axioms SolutionOn.propagate_generator
#print axioms SolutionOn.rotating_of_fourGram
#print axioms SolutionOn.acceleration_deriv
#print axioms SolutionOn.jerk_stationary
#print axioms SolutionOn.four_edges
#print axioms SolutionOn.rotating_of_four_derivatives
#print axioms four_distance_derivatives

theorem plane_spatial (hn : 2 ≤ n) (sol : SolutionOn G m S q v)
    (hI : ∀ r ∈ S, inertia m (centered m (q r)) = I)
    (a b c : Fin n → Fin n → ℝ) (hb : (∑ i, ∑ j, m i * m j * b i j) ≠ 0)
    (hplane : ∀ r ∈ S, ∃ α β : ℝ, ∀ i j,
      ‖q r i - q r j‖ ^ 2 = a i j + α * b i j + β * c i j) :
    ConstantAngularVelocity m S q v := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact (sol.rotating_of_plane hI a b c hb hplane).angular_velocity

/-- A single rank test for a Newtonian motion keeping fixed affine relations. -/
theorem affine_rank {d : ℕ} (hn : 2 ≤ n) (sol : SolutionOn G m S q v)
    (hI : ∀ r ∈ S, inertia m (centered m (q r)) = I)
    (b : Fin n → R3) (R : Fin d → Fin n → ℝ)
    (hR : ∀ k, (∑ i, R k i) = 0 ∧ (∑ i, R k i • b i) = 0)
    (hA : ∀ r ∈ S, ∃ (A : R3 →ₗ[ℝ] R3) (z : R3), Function.Injective A ∧
      ∀ i, q r i = A (b i) + z)
    {t : ℝ} (ht : t ∈ S)
    (hrank : Function.Injective (Saari.Secants.weight (AffineTest.allowed m b)
      (AffineTest.measure G m b R) (Saari.Secants.diagonal (AffineTest.lengths (q t))))) :
    ConstantAngularVelocity m S q v := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact (sol.rotating_of_affine_test hI b R hR hA ht hrank).angular_velocity

#print axioms Saari.Secants.coeff_diag
#print axioms Saari.Secants.coeff_identity
#print axioms Saari.Secants.zero_step
#print axioms Saari.Secants.constant
#print axioms AffineTest.rel_acceleration
#print axioms AffineTest.measure_zero
#print axioms AffineTest.squares_mem
#print axioms SolutionOn.rotating_of_affine_test
#print axioms affine_rank

theorem two_spatial {m : Fin 2 → ℝ} {q v : ℝ → Fin 2 → R3}
    (sol : SolutionOn G m S q v) (hI : ∀ r ∈ S, inertia m (centered m (q r)) = I) :
    ConstantAngularVelocity m S q v :=
  (sol.rotating_two hI).angular_velocity

theorem detect_rigidity {n : ℕ} (hn : 2 ≤ n)
    {G I u : ℝ} {S : Set ℝ} {m : Fin n → ℝ}
    {q v : ℝ → Fin n → Space}
    (hG : 0 < G) (hm : ∀ i, 0 < m i)
    (hs : Convex ℝ S) (hne : (interior S).Nonempty)
    (hf : ∀ t ∈ S, Function.Injective (q t))
    (hq : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun s => q s i) (v t i) S t)
    (hv : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun s => v s i)
      (∑ j, (-(G * m j) / ‖q t i - q t j‖ ^ 3) • (q t i - q t j)) S t)
    (hI : ∀ t ∈ S, (∑ i, m i * ‖q t i - center m (q t)‖ ^ 2) = I) (hu : u ∈ S) :
    let D := fun t => I * (∑ i, m i * ‖v t i - center m (v t)‖ ^ 2) -
      ‖∑ i, m i • cross3 (q t i - center m (q t)) (v t i - center m (v t))‖ ^ 2
    (∀ t ∈ S, D t = D u) ∧
    (D u = 0 ↔ ∀ t ∈ S, ∀ r ∈ S, ∀ i j, ‖q t i - q t j‖ = ‖q r i - q r j‖) ∧
    (D u = 0 → ConstantAngularVelocity m S q v) ∧
    (0 < D u ↔ ¬ Rotating m S q v) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have sol : SolutionOn G m S q v := ⟨hG,hm,hs,hne,hf,hq,hv⟩
  have hc : ∀ r ∈ S, inertia m (centered m (q r)) = I := hI
  have he := sol.deficit_zero_iff hc hu
  have hp := sol.deficit_pos_iff hc hu
  unfold deficit at he hp
  rw [hc u hu] at he hp
  refine ⟨fun t ht => ?_, he.trans sol.rotating_iff_fixed_distances,
    fun hz => (he.mp hz).angular_velocity, hp⟩
  have hd := sol.deficit_eq hc ht hu
  unfold deficit at hd
  rw [hc u hu, hc t ht] at hd
  exact hd

#print axioms detect_rigidity
#print axioms complete_square
#print axioms SolutionOn.deficit_eq
#print axioms SolutionOn.deficit_zero_iff
#print axioms SolutionOn.deficit_pos_iff

#print axioms fixed_spatial
#print axioms plane_spatial
#print axioms two_spatial
#print axioms SolutionOn.rotating_iff_fixed_distances
#print axioms Rotating.angular_velocity
#print axioms SpringOn.generator
#print axioms SolutionOn.rotating_of_line
#print axioms SolutionOn.rotating_of_plane
#print axioms SolutionOn.rotating_two
#print axioms SolutionOn.rotating_of_two_classes

end Saari.Mechanics.Acceptance
end

namespace Saari.Shell.Acceptance
open Real Set
open Saari.Mechanics

/-- The user-facing version has the two numbers and physical time scale
written out explicitly. There is no constant-inertia assumption here. -/
theorem physical_escape {m : Fin 4 → ℝ} {S : Set ℝ}
    {q v : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (sol : SolutionOn 1 m S q v) (hm : ∑ i, m i = 1)
    (a : ℝ) (htime : ∀ t ∈ Icc (-(π/2)) (π/2),
      a + Real.sqrt (((1 + ((1237 : ℝ) / 1000)⁻¹ ^ 2) / (1 + 1237/1000))⁻¹) * t ∈ S) :
    ∃ u ∈ S, ∃ i j, i ≠ j ∧
      (‖q u i - q u j‖ < 1 ∨ 1237/1000 < ‖q u i - q u j‖) := by
  obtain ⟨t, ht, he⟩ := escape (by simp) sol hm a (Real.sqrt freqSq⁻¹)
    (Real.sq_sqrt (inv_pos.mpr freqSq_pos).le) htime
  exact ⟨_, htime t ht, he⟩

#print axioms physical_escape
#print axioms Saari.Shell.escape
#print axioms Saari.Shell.quarter_zero
#print axioms Saari.Shell.oscillator_test
#print axioms Saari.Shell.residual_lt
#print axioms Saari.Shell.strict_gap
#print axioms Saari.Shell.contrast_lower
end Saari.Shell.Acceptance

namespace Saari.NewtonContact.Acceptance
open Saari.Mechanics

/-- The uniform qualitative statement, written using only physical inputs
and ordinary derivative witnesses on the actual time domain. -/
theorem contact_order (n : ℕ) :
    ∃ h : ℕ, ∀ {G : ℝ} {m : Fin n → ℝ} {S : Set ℝ} {q v : ℝ → Fin n → Space},
      SolutionOn G m S q v → ∀ t ∈ S, ∀ d : ℕ → ℝ → ℝ,
       (∀ r ∈ S, d 0 r = ∑ i, m i * ‖q r i - center m (q r)‖^2) →
       (∀ i, ∀ r ∈ S, HasDerivWithinAt (d i) (d (i+1) r) S r) →
       ((∀ i < h, d (i+1) t = 0) ↔
       (∀ r ∈ S, (∑ i, m i * ‖q r i - center m (q r)‖^2) = d 0 t)) :=
  derivatives_suffice (Fin n)

#print axioms contact_order
#print axioms Saari.Contact.finite_relations
#print axioms Saari.Contact.finite_test
#print axioms lifted
#print axioms next_derivative
#print axioms common_cutoff
#print axioms derivatives_suffice
end Saari.NewtonContact.Acceptance

namespace Saari.NewtonContact.Acceptance
open Saari.Mechanics Saari.Contact MvPolynomial

/-- Exact polynomial test on a chosen inertia level. Take the very same pair
of polynomials for every mass vector and gravitational constant. -/
theorem positive_change (n : ℕ) :
    ∃ W Q : Poly (Coord (Fin n)), ∀ {G I : ℝ} {m : Fin n → ℝ} {S : Set ℝ}
      {q v : ℝ → Fin n → Space}, SolutionOn G m S q v → ∀ t ∈ S,
       let y := fun r => state G I m (centered m (q r)) (centered m (v r))
       HasDerivWithinAt (fun r => eval (y r) W) (eval (y t) Q) S t ∧
       (inertia m (centered m (q t)) = I →
          (0 < eval (y t) Q ↔ ∃ r ∈ S, inertia m (centered m (q r)) ≠ I)) := by
  obtain ⟨W,Q,h⟩ := inertia_detector (Fin n)
  refine ⟨W,Q,fun {G I m S q v} sol t ht => ?_⟩
  obtain ⟨hd,hq⟩ := h (I := I) sol t ht
  refine ⟨hd,fun hi => ?_⟩
  obtain ⟨hn,hz⟩ := hq hi
  constructor
  · intro hpos
    by_contra! hconst
    exact hpos.ne' (hz.mpr hconst)
  · rintro ⟨r,hr,he⟩
    exact lt_of_le_of_ne hn (fun heq => he ((hz.mp heq.symm) r hr))

#print axioms Saari.Contact.polynomial_detector
#print axioms Saari.NewtonContact.inertia_detector
#print axioms positive_change
end Saari.NewtonContact.Acceptance

namespace Saari.Cloud.Acceptance
open Real Set Saari.Mechanics

/-- A physical comparison for any finite set of labels split into four
groups, using their actual conditional mass fractions. -/
theorem physical_clusters {n : ℕ} {m : Fin n → ℝ} {M : Fin 4 → ℝ}
    {w : Fin 4 → Fin n → ℝ} {S : Set ℝ}
    {q v : ℝ → Fin n → EuclideanSpace ℝ (Fin 3)}
    (sol : SolutionOn 1 m S q v) (g : Groups m M w)
    (hr : ∀ t ∈ S, ∀ a i, 0 < w a i → ‖q t i - centers w (q t) a‖ ≤ 1/700)
    (a : ℝ) (htime : ∀ t ∈ Icc (-(π/2)) (π/2),
      a + Real.sqrt (((1 + ((1237 : ℝ) / 1000)⁻¹ ^ 2) / (1 + 1237/1000))⁻¹) * t ∈ S) :
    ∃ t ∈ S, ∃ i j, i ≠ j ∧
      (‖centers w (q t) i - centers w (q t) j‖ < 1 ∨
       1237/1000 < ‖centers w (q t) i - centers w (q t) j‖) :=
  cluster_escape (by simp) sol g hr a (Real.sqrt Saari.Shell.freqSq⁻¹)
    (Real.sq_sqrt (inv_pos.mpr Saari.Shell.freqSq_pos).le) htime

#print axioms Saari.Shell.gap_margin
#print axioms Saari.Shell.perturbed_residual_lt
#print axioms Saari.Shell.forced_escape
#print axioms Saari.Cloud.pull_taylor
#print axioms Saari.Cloud.pairMean_error
#print axioms Saari.Cloud.centers_near_gravity
#print axioms Saari.Cloud.cluster_escape
#print axioms physical_clusters
end Saari.Cloud.Acceptance

#print axioms Saari.Restricted.simultaneous_gradient
#print axioms Saari.Restricted.hidden_impossible
#print axioms Saari.Restricted.forced_rate
#print axioms Saari.Restricted.coefficient_kernel
#print axioms Saari.Restricted.third_coefficient
#print axioms Saari.Restricted.no_real_pair
#print axioms Saari.Restricted.lone_without_hidden
#print axioms Saari.Restricted.lone_with_hidden

namespace Saari.Transverse.Acceptance

/-- Acceptance test for the analytic implications, after the geometric
construction of the scalar data and the force variance estimate. -/
theorem moment_bounds {U C B L E : ℝ} (g : Data U C B L E)
    (hu : 0 < U) (hc : 0 ≤ C) (hb : 0 ≤ B) (hl : 0 ≤ L) (he : 0 < E)
    (hv : C^2 ≤ U) :
    U/(1+B) ≤ C^2 ∧ U ≤ E^2*(1+4*B)^2 ∧
    (C^2 < U → (U+L*B)/(1+B) ≤ C^2) ∧
    C*(U/E)+(U-C^2) ≤ C^2+max 0 (4*C^2-L)*B :=
  ⟨angular_ratio g hb hl, potential g hu hc hb hl he hv,
    fun h => angular_nonrigid g hb h, joint g hc⟩

/-- A strictly stronger rational factor fails on the open triangle. -/
theorem stronger_fails :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b < 1 ∧
    2*(1/b^3-1)/(1+a^2-b^2)+2*(1/a^3-1)/(1+b^2-a^2) < 28001/1000 := by
  refine ⟨999999/2000000, 999999/2000000, ?_⟩
  norm_num

#print axioms Saari.Transverse.triple_factor
#print axioms Saari.Transverse.drift
#print axioms Saari.Transverse.Projection.logDeriv
#print axioms Saari.Transverse.Projection.rate_lower
#print axioms Saari.Transverse.binary_sharp
#print axioms moment_bounds
#print axioms stronger_fails
end Saari.Transverse.Acceptance
