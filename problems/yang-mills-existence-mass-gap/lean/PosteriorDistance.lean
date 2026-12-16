import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Positive activations, finite exchanges and the path estimate used in
"Spatial decay of conditional information across a gauge blocking step".
The construction of the exchange and the geometric probability bounds
on the Wilson law are external to these finite calculations.
-/

namespace PosteriorDistance

/-- The active weight is nonnegative, its conditional probability is
small, and summing the two choices restores the exact pair density. -/
theorem activation {e x y : ℝ} (hx : |x| ≤ e) (hy : |y| ≤ e) :
    let u := Real.exp (2*e+x+y)-1
    0 ≤ u ∧ u / (1+u) ≤ 4*e ∧ Real.exp (-2*e) * (1+u) = Real.exp (x+y) := by
  let t := 2*e+x+y
  have ht : 0 ≤ t := by
    unfold t
    linarith only [(abs_le.mp hx).1, (abs_le.mp hy).1]
  have hu : t ≤ 4*e := by
    unfold t
    linarith only [(abs_le.mp hx).2, (abs_le.mp hy).2]
  have he : 1+(Real.exp t-1) = Real.exp t := by ring
  change 0 ≤ Real.exp t - 1 ∧ (Real.exp t - 1) / (1+(Real.exp t-1)) ≤ 4*e ∧
    Real.exp (-2*e) * (1+(Real.exp t-1)) = Real.exp (x+y)
  rw [he]
  refine ⟨by linarith only [Real.add_one_le_exp t, ht], ?_, ?_⟩
  · rw [sub_div, div_self (Real.exp_pos t).ne', one_div, ← Real.exp_neg]
    linarith only [Real.add_one_le_exp (-t), hu]
  · rw [← Real.exp_add]
    congr 1
    unfold t
    ring

/-- Conditional exchange bounds every event difference by the omitted
mass. The target can be included in the value of f or g. -/
theorem variation {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z)
    (swap : Ω → Ω) (inv : Function.Involutive swap)
    (hs : ∀ z, w (swap z) = w z)
    (bad f g : Ω → Bool) (hm : ∀ z, bad z = false → f (swap z) = g z) :
    |(∑ z, if f z then w z else 0) - (∑ z, if g z then w z else 0)| ≤
      ∑ z, if bad z then w z else 0 := by
  have hp : (∑ z, if f (swap z) then w z else 0) =
      ∑ z, if f z then w z else 0 := by
    simpa only [hs] using inv.bijective.sum_comp (fun z => if f z then w z else 0)
  rw [← hp, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro z _
  cases hb : bad z
  · simp [hm z hb]
  · cases f (swap z) <;> cases g z <;> simp [abs_of_nonneg (hw z), hw z]

/-- After extracting disjoint balls the sum of square roots pays the
square root of the distance. Radii here are already scaled by ρ. -/
theorem chain {ι : Type*} (s : Finset ι) (l : ι → ℝ)
    (hl : ∀ i ∈ s, 0 ≤ l i) (d : ℝ) (hd : d ≤ ∑ i ∈ s, l i) :
    Real.sqrt d ≤ ∑ i ∈ s, Real.sqrt (l i) := by
  have hh : (∑ i ∈ s, (Real.sqrt (l i))^2) ≤ (∑ i ∈ s, Real.sqrt (l i))^2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => Real.sqrt_nonneg _)
  have he : (∑ i ∈ s, (Real.sqrt (l i))^2) = ∑ i ∈ s, l i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hl i hi))
  rw [he] at hh
  exact Real.sqrt_le_iff.mpr
    ⟨Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _), hd.trans hh⟩

#print axioms activation
#print axioms variation
#print axioms chain
end PosteriorDistance
