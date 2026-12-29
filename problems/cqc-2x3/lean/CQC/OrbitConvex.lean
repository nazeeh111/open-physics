import CQC.OrbitTurn
import CQC.OrbitPath
import Mathlib.Analysis.Convex.Deriv

/-! Convexity on a closed chord of the Bloch ball. The derivative
test is confined to the relative interior of a nondegenerate chord. -/
noncomputable section
namespace CQC.Orbit
open CQC.MomentLift CQC.Hidden Set Finset
set_option maxHeartbeats 2400000
variable {ι : Type*} [Fintype ι] {w c s : ι → ℝ} {d x z : ℝ}

theorem slope_deriv (h : x^2+z^2 < 1) :
    HasDerivAt (slope z) (curve x z) x := by
  by_cases hz : z = 0
  · subst z
    unfold slope curve
    simp only [if_true]
    exact signed_deriv (by simpa using h)
  have v : 0 < x^2+z^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
  have hf : HasDerivAt f (fp (x^2+z^2)) (x^2+z^2) := deriv_f v h
  have he := hf.comp x (((hasDerivAt_id' x).pow 2).add_const (z^2))
  unfold slope curve
  simp only [hz,if_false]
  apply ((hasDerivAt_id' x).mul he).congr_deriv
  dsimp only [Function.comp_apply]
  ring

theorem View.speed_deriv (m : View w c s d) (h : x^2+z^2 < 1) :
    HasDerivAt (speed w c s z) (along w c s x z) x := by
  unfold speed along avg
  refine HasDerivAt.sum fun i _ => ?_
  have hu := (m.mass_pos h i).ne'
  have p := ((mass_deriv c s z x i).log hu).add_const 1
  apply ((p.const_mul (c i)).const_mul (w i)).congr_deriv
  dsimp only [mass]
  ring

def objective (w c s : ι → ℝ) (d z x : ℝ) :=
  2*d*qubit z x - (1+d)*classical w c s z x

def interval (z : ℝ) := Icc (-Real.sqrt (1-z^2)) (Real.sqrt (1-z^2))

theorem on_chord (h : x^2+z^2 ≤ 1) : x ∈ interval z := by
  have hz : 0 ≤ 1-z^2 := by linarith only [h,sq_nonneg x]
  have h₁ := Real.sq_sqrt hz
  have h₂ := Real.sqrt_nonneg (1-z^2)
  constructor <;> nlinarith only [h,h₁,h₂]

theorem chord_interior (h : x ∈ interior (interval z)) : x^2+z^2 < 1 := by
  rw [interval,interior_Icc] at h
  have hz : 0 < Real.sqrt (1-z^2) := by linarith only [h.1,h.2]
  have he := Real.sq_sqrt (Real.sqrt_pos.mp hz).le
  have hv := mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)
  linarith only [he,hv]

theorem View.convex (m : View w c s d) (hd : 0 ≤ d) (he : d ≤ 1) (z : ℝ) :
    ConvexOn ℝ (interval z) (objective w c s d z) := by
  have k : Continuous (objective w c s d z) :=
    (continuous_const.mul (qubit_cont z)).sub (continuous_const.mul (classical_cont w c s z))
  apply convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x => 2*d*slope z x - (1+d)*speed w c s z x)
    (f'' := fun x => 2*d*curve x z - (1+d)*along w c s x z)
    (convex_Icc _ _) k.continuousOn
  · intro t ht
    have h := chord_interior ht
    exact (((qubit_deriv h).const_mul (2*d)).sub
      ((m.classical_deriv h).const_mul (1+d))).hasDerivWithinAt
  · intro t ht
    have h := chord_interior ht
    exact (((slope_deriv h).const_mul (2*d)).sub
      ((m.speed_deriv h).const_mul (1+d))).hasDerivWithinAt
  exact fun x hx => sub_nonneg.mpr (m.line_bound hd he (chord_interior hx))

end CQC.Orbit
#print axioms CQC.Orbit.slope_deriv
#print axioms CQC.Orbit.View.speed_deriv
#print axioms CQC.Orbit.on_chord
#print axioms CQC.Orbit.chord_interior
#print axioms CQC.Orbit.View.convex
