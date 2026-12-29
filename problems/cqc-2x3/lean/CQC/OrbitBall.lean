import CQC.OrbitConvex
import CQC.OrbitLine
import Mathlib.Analysis.Convex.Jensen

/-! Combine the chord estimates. Coordinates are the ordinary real
Bloch vectors in the application, and can lie in a real inner product
space of arbitrary dimension for this geometric statement. -/
noncomputable section
namespace CQC.Orbit
open CQC.Hidden Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 2800000

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {w : ι → ℝ} {n : ι → E} {d : ℝ} {e v : E}

def input (v : E) := energy (‖v‖^2)/2

def factor (n : ι → E) (v : E) (i : ι) := 1+⟪n i,v⟫

def output (w : ι → ℝ) (n : ι → E) (v : E) :=
  avg w (fun i => factor n v i*Real.log (factor n v i))

def difference (w : ι → ℝ) (n : ι → E) (d : ℝ) (v : E) :=
  2*d*input v-(1+d)*output w n v

theorem chord_eq (w : ι → ℝ) (n : ι → E) (d : ℝ) (he : ‖e‖ = 1)
    (ho : ⟪e,v⟫ = 0) (u : ℝ) :
    difference w n d (u • e + v) =
      objective w (fun i => ⟪n i,e⟫) (fun i => ⟪n i,unitVec v⟫) d ‖v‖ u := by
  have m : factor n (u • e + v) =
      mass (fun i => ⟪n i,e⟫) (fun i => ⟪n i,unitVec v⟫) ‖v‖ u := by
    funext i
    rw [factor,mass,inner_add_right,real_inner_smul_right,← real_inner_smul_right _ (unitVec v),
      unitVec_mul]
    ring
  rw [difference,input,norm_chord he ho,objective,qubit,output,m]
  rfl

theorem Measurement.convex (m : Measurement w n d) (hd : 0 ≤ d) (he : d ≤ 1) :
    ConvexOn ℝ (Metric.closedBall (0:E) 1) (difference w n d) := by
  refine ⟨convex_closedBall (0:E) 1, ?_⟩
  intro x hx y hy p q hp hq h
  by_cases hxy : x = y
  · subst y
    rw [← add_smul, h, one_smul, ← add_smul, h, one_smul]
  obtain ⟨e,v,a,b,hn,ho,ha,hb⟩ := decompose hxy
  have frame := m.view hd hn (unit_perp ho) (unit_short v)
  have la : a ∈ interval ‖v‖ := by
    apply on_chord
    rw [← norm_chord hn ho,← ha]
    have h₁ : ‖x‖ ≤ 1 := by simpa using hx
    nlinarith only [norm_nonneg x,h₁]
  have lb : b ∈ interval ‖v‖ := by
    apply on_chord
    rw [← norm_chord hn ho,← hb]
    have h₁ : ‖y‖ ≤ 1 := by simpa using hy
    nlinarith only [norm_nonneg y,h₁]
  rw [ha,hb,chord_mix h,chord_eq w n d hn ho,chord_eq w n d hn ho,chord_eq w n d hn ho]
  exact (frame.convex hd he ‖v‖).2 la lb hp hq h

variable {J : Type*} [Fintype J]

theorem Measurement.increments (m : Measurement w n d) (hd : 0 ≤ d) (he : d ≤ 1)
    {p : J → ℝ} {r : J → E} (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hr : ∀ j, ‖r j‖ ≤ 1) :
    (1+d) * (avg p (fun j => output w n (r j)) - output w n (∑ j, p j • r j)) ≤
    2*d * (avg p (fun j => input (r j)) - input (∑ j, p j • r j)) := by
  have h := (m.convex hd he).map_sum_le (t := univ) (p := r)
    (fun j _ => hp j) ht (fun j _ => by simpa using hr j)
  have ident : (∑ j, p j • difference w n d (r j)) =
      2*d*avg p (fun j => input (r j)) - (1+d)*avg p (fun j => output w n (r j)) := by
    unfold avg
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [smul_eq_mul,difference]
    ring
  rw [ident,difference] at h
  linarith only [h]

end CQC.Orbit
#print axioms CQC.Orbit.chord_eq
#print axioms CQC.Orbit.Measurement.convex
#print axioms CQC.Orbit.Measurement.increments
