import Saari.Oscillator
import Saari.Odd
import Saari.Residual

/-!
# Exclusion of the shell [1,1237/1000] for four Newtonian bodies

Positions and velocities satisfy the unscaled Newtonian system.
Gravity and total mass are one. Neither inertia nor angular momentum
is prescribed.
-/
noncomputable section
open Finset Set Real
namespace Saari.Shell
open Mechanics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma combine_smul (c : Fin 4 → ℝ) (x : Fin 4 → E) (b : ℝ) :
    combine c (fun i => b • x i) = b • combine c x := by
  rw [combine, combine, smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

private lemma combine_deriv {x : ℝ → Fin 4 → E} {v : Fin 4 → E} {s : ℝ} {S : Set ℝ}
    (c : Fin 4 → ℝ) (hd : ∀ i, HasDerivWithinAt (fun u => x u i) (v i) S s) :
    HasDerivWithinAt (fun u => combine c (x u)) (combine c v) S s := by
  unfold combine
  exact HasDerivWithinAt.sum fun i _ => (hd i).const_smul (c i)

/-- The instant a is the midpoint and b is the inverse angular frequency.
The conclusion gives an actual instant and a pair outside the shell. -/
theorem escape [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    {m : Fin 4 → ℝ} {S : Set ℝ} {q v : ℝ → Fin 4 → E}
    (sol : SolutionOn 1 m S q v) (hm : ∑ i, m i = 1)
    (a b : ℝ) (hb : b^2 = freqSq⁻¹)
    (htime : ∀ t ∈ Icc (-(π/2)) (π/2), a + b*t ∈ S) :
    ∃ t ∈ Icc (-(π/2)) (π/2), ∃ i j, i ≠ j ∧
      (‖q (a+b*t) i - q (a+b*t) j‖ < 1 ∨ h < ‖q (a+b*t) i - q (a+b*t) j‖) := by
  by_contra! hinside
  have hshell (t : ℝ) (ht : t ∈ Icc (-(π/2)) (π/2)) : InShell (q (a+b*t)) := by
    exact fun i j hij => hinside t ht i j hij
  obtain ⟨c, hc, s, T, hs, hT, hπ, hz⟩ :=
    quarter_zero hdim (q a) (fun i => b • v a i)
  rw [combine_smul] at hz
  let φ : ℝ → ℝ := fun u => a + b * (s*u)
  have hr (u : ℝ) (hu : u ∈ Icc 0 T) : s*u ∈ Icc (-(π/2)) (π/2) := by
    have h' : s = 1 ∨ s = -1 := by
      have hh : (s-1)*(s+1) = 0 := by linarith
      rcases mul_eq_zero.mp hh with h1 | h1
      · left; linarith
      · right; linarith
    rcases h' with h1 | h1 <;> rw [h1] <;> constructor <;>
      linarith [hu.1, hu.2, Real.pi_pos]
  have hmap : MapsTo φ (Icc 0 T) S := fun u hu => htime _ (hr u hu)
  have hp (u : ℝ) : HasDerivWithinAt φ (b*s) (Icc 0 T) u := by
    have hd := (((hasDerivAt_id' u).const_mul s).const_mul b).const_add a
    simpa only [φ, mul_one] using hd.hasDerivWithinAt (s := Icc 0 T)
  let Y := fun u => combine c (q (φ u))
  let V := fun u => (b*s) • combine c (v (φ u))
  let F := fun u => freqSq⁻¹ • combine c (acceleration 1 m (q (φ u)))
  have hdY : ∀ u ∈ Icc 0 T, HasDerivWithinAt Y (V u) (Icc 0 T) u := by
    intro u hu
    exact (combine_deriv c (sol.dq (φ u) (hmap hu))).scomp u (hp u) hmap
  have hdV : ∀ u ∈ Icc 0 T, HasDerivWithinAt V (F u) (Icc 0 T) u := by
    intro u hu
    have hd := ((combine_deriv c (sol.dv (φ u) (hmap hu))).scomp u (hp u) hmap).const_smul (b*s)
    rw [smul_smul, ← sq, mul_pow, hb, hs, mul_one] at hd
    exact hd
  apply oscillator_test hT hπ Y V F hdY hdV
  · simpa only [Y, V, φ, mul_zero, add_zero, smul_smul, mul_comm s b, mul_assoc] using hz
  · intro u hu
    exact residual_lt hm sol.mass hc (hshell _ (hr u hu)) (hshell _ (hr T (right_mem_Icc.mpr hT)))

end Saari.Shell
