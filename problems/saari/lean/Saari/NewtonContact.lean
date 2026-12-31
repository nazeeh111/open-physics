import Saari.Contact
import Saari.Mechanics
import Mathlib.Tactic.DeriveFintype

/-!
# A common finite inertia test at fixed body count

Positions and velocities here are given in the original inertial frame.
The auxiliary inverse distances include zero on the diagonal. The mass
and gravity slots have zero derivative. This makes the finite polynomial
test uniform over all positive values of these parameters.
-/

noncomputable section
open MvPolynomial
open scoped RealInnerProductSpace
namespace Saari.NewtonContact
open Saari.Mechanics Saari.Contact

abbrev Space := EuclideanSpace ℝ (Fin 3)

inductive Coord (ι : Type*) where
  | grav | target
  | mass (i : ι)
  | pos (i : ι) (k : Fin 3)
  | vel (i : ι) (k : Fin 3)
  | invDist (i j : ι)
  deriving Fintype

open Coord
variable {ι : Type*} [Fintype ι]

def state (G I : ℝ) (m : ι → ℝ) (q v : ι → Space) : Coord ι → ℝ
  | grav => G
  | target => I
  | mass i => m i
  | pos i k => q i k
  | vel i k => v i k
  | invDist i j => ‖q i - q j‖⁻¹

def field : Coord ι → Poly (Coord ι)
  | grav => 0
  | target => 0
  | mass _ => 0
  | pos i k => X (vel i k)
  | vel i k => ∑ j, (-(X grav * X (mass j)) * X (invDist i j)^3) *
        (X (pos i k) - X (pos j k))
  | invDist i j => -(∑ k : Fin 3, (X (vel i k) - X (vel j k)) *
        (X (pos i k) - X (pos j k))) * X (invDist i j)^3

def observable : Poly (Coord ι) :=
  (∑ i, X (mass i) * ∑ k : Fin 3, X (pos i k)^2) - X target

omit [Fintype ι] in
private theorem inner_formula (x y : Space) : ⟪x,y⟫ = ∑ i, y i * x i := by
  rw [PiLp.inner_apply]
  rfl

omit [Fintype ι] in
private lemma axis (k : Fin 3) (x : Space) :
    ⟪EuclideanSpace.single k (1:ℝ), x⟫ = x k := by
  simp [EuclideanSpace.inner_single_left]

private theorem moment (G I : ℝ) (m : ι → ℝ) (q v : ι → Space) :
    eval (state G I m q v) observable = inertia m q - I := by
  simp only [observable, map_sub, map_sum, map_mul, map_pow, eval_X, state,
    inertia, ← real_inner_self_eq_norm_sq, inner_formula]
  simp only [sq]

variable {G I : ℝ} {m : ι → ℝ} {S : Set ℝ} {q v : ℝ → ι → Space} {t : ℝ}

omit [Fintype ι] in
private theorem coordinate {f : ℝ → Space} {w : Space}
    (h : HasDerivWithinAt f w S t) (k : Fin 3) :
    HasDerivWithinAt (fun r => f r k) (w k) S t := by
  simpa only [axis, inner_zero_left, add_zero] using
    (hasDerivWithinAt_const t S (EuclideanSpace.single k (1:ℝ))).inner ℝ h

private theorem acc_coord (m : ι → ℝ) (q : ι → Space) (G : ℝ) (i : ι) (k : Fin 3) :
    acceleration G m q i k =
      ∑ j, (-(G*m j)* (‖q i - q j‖⁻¹)^3) * (q i k - q j k) := by
  rw [← axis k (acceleration G m q i), acceleration, inner_sum]
  simp only [real_inner_smul_right, inner_sub_right, axis, div_eq_mul_inv, inv_pow]

theorem lifted (sol : SolutionOn G m S q v) (I : ℝ) :
    Follows field S (fun r => state G I m (q r) (v r)) := by
  intro t ht j
  cases j with
  | grav => simpa only [state, field, map_zero] using hasDerivWithinAt_const t S G
  | target => simpa only [state, field, map_zero] using hasDerivWithinAt_const t S I
  | mass i => simpa only [state, field, map_zero] using hasDerivWithinAt_const t S (m i)
  | pos i k =>
    simpa only [state, field, eval_X] using coordinate (sol.dq t ht i) k
  | vel i k =>
    simpa only [state, field, map_sum, map_mul, map_neg, map_pow, map_sub, eval_X, acc_coord]
      using coordinate (sol.dv t ht i) k
  | invDist i j =>
    by_cases he : i = j
    · subst j
      simpa [state, field] using hasDerivWithinAt_const t S (0 : ℝ)
    have hn : q t i - q t j ≠ 0 := sub_ne_zero.mpr ((sol.free t ht).ne he)
    have hd := inverse_norm_deriv ((sol.dq t ht i).sub (sol.dq t ht j)) hn
    simpa only [state, field, map_neg, map_mul, map_pow, map_sub, map_sum, eval_X,
      inv_pow, div_eq_mul_inv, inner_formula, PiLp.sub_apply] using hd

/-- Evaluate each polynomial in the finite criterion at the centered data. -/
def coefficient (G I : ℝ) (m : ι → ℝ) (q v : ℝ → ι → Space) (n : ℕ) (r : ℝ) : ℝ :=
  eval (state G I m (centered m (q r)) (centered m (v r))) (jet field observable n)

theorem zeroth (r : ℝ) : coefficient G I m q v 0 r = inertia m (centered m (q r)) - I :=
  moment G I m _ _

theorem next_derivative (sol : SolutionOn G m S q v) (I : ℝ) (n : ℕ) (ht : t ∈ S) :
    HasDerivWithinAt (coefficient G I m q v n) (coefficient G I m q v (n+1) t) S t :=
  (lifted sol.toCentered I).jet_deriv observable n ht

/-- The cutoff depends only on the finite label type. At every positive order
the tested coefficient is an actual derivative, with no extraneous data. -/
theorem common_cutoff (ι : Type*) [Fintype ι] :
    ∃ n : ℕ, ∀ {G I : ℝ} {m : ι → ℝ} {S : Set ℝ} {q v : ℝ → ι → Space},
      SolutionOn G m S q v → ∀ t ∈ S,
      ((∀ j ≤ n, coefficient G I m q v j t = 0) ↔
       (∀ r ∈ S, inertia m (centered m (q r)) = I)) := by
  obtain ⟨n,hn⟩ := finite_test (field (ι := ι)) observable
  refine ⟨n, fun {G I m S q v} sol t ht => ⟨fun hz r hr => ?_, fun hc => ?_⟩⟩
  · apply sub_eq_zero.mp
    rw [← zeroth (G := G) (v := v)]
    exact hn S _ (lifted sol.toCentered I) sol.interval t ht hz r hr
  · have h (j : ℕ) : ∀ r ∈ S, coefficient G I m q v j r = 0 := by
      induction j with
      | zero =>
        intro r hr
        rw [zeroth, hc r hr, sub_self]
      | succ j ih =>
        intro r hr
        exact zero_derivative_of_constant sol.interval sol.nondegenerate ih hr
          (next_derivative sol I j hr)
    exact fun j _ => h j t ht

/-- The same cutoff works for any tower of genuine successive derivatives
of centered inertia, independently of how the derivatives are calculated. -/
theorem derivatives_suffice (ι : Type*) [Fintype ι] :
    ∃ n : ℕ, ∀ {G : ℝ} {m : ι → ℝ} {S : Set ℝ} {q v : ℝ → ι → Space},
      SolutionOn G m S q v → ∀ t ∈ S, ∀ d : ℕ → ℝ → ℝ,
       (∀ r ∈ S, d 0 r = inertia m (centered m (q r))) →
       (∀ i, ∀ r ∈ S, HasDerivWithinAt (d i) (d (i+1) r) S r) →
       ((∀ i < n, d (i+1) t = 0) ↔
       (∀ r ∈ S, inertia m (centered m (q r)) = d 0 t)) := by
  obtain ⟨n, hn⟩ := common_cutoff ι
  refine ⟨n, fun {G m S q v} sol t ht d h0 hd => ?_⟩
  have hc (i : ℕ) : ∀ r ∈ S,
      coefficient G (d 0 t) m q v (i+1) r = d (i+1) r := by
    induction i with
    | zero =>
      intro r hr
      have h := (hd 0 r hr).sub_const (d 0 t)
      have hh : HasDerivWithinAt (coefficient G (d 0 t) m q v 0) (d 1 r) S r :=
        h.congr_of_mem (fun w hw => by rw [zeroth, h0 w hw]) hr
      have hu := uniqueDiffOn_convex sol.interval sol.nondegenerate r hr
      exact ((next_derivative sol (d 0 t) 0 hr).derivWithin hu).symm.trans (hh.derivWithin hu)
    | succ i ih =>
      intro r hr
      have hh := (hd (i+1) r hr).congr_of_mem ih hr
      have hu := uniqueDiffOn_convex sol.interval sol.nondegenerate r hr
      exact ((next_derivative sol (d 0 t) (i+1) hr).derivWithin hu).symm.trans (hh.derivWithin hu)
  rw [← hn (I := d 0 t) sol t ht]
  constructor
  · intro h i hi
    cases i with
    | zero => rw [zeroth, ← h0 t ht, sub_self]
    | succ i => exact (hc i t ht).trans (h i hi)
  · intro h i hi
    exact (hc i t ht).symm.trans (h (i+1) hi)

end Saari.NewtonContact
