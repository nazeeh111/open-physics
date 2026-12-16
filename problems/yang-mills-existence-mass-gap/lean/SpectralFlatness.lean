import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Set
open scoped Topology

/-!
The local maximum argument and the passage to every order in
"A spectral alternative at the light cone with a gapped stress trace".
For the first two theorems take f = log(max(1, exp(λt) u(exp(-t))))
plus the nonnegative exponential correction in the paper. Above its
threshold the corrected function has strictly positive second derivative.
In the last theorem P is the asserted decay rate for all filtered words.
The Lorentz and spectral estimates are analytic inputs.
-/
noncomputable section
namespace SpectralFlatness

/-- A twice differentiable function cannot cross a common endpoint ceiling
inside an interval where it has strictly positive curvature above that ceiling.
No differentiability at or below the ceiling is required. -/
theorem ceiling {a b K : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (ha : f a ≤ K) (hb : f b ≤ K)
    (hcurv : ∀ y ∈ Ioo a b, K < f y → 0 < deriv (deriv f) y)
    {x : ℝ} (hx : x ∈ Icc a b) : f x ≤ K := by
  by_contra! h
  obtain ⟨y, hy, top⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hc
  have big : K < f y := lt_of_lt_of_le h (top hx)
  have ay : a < y := lt_of_le_of_ne hy.1 (by
    intro e
    exact not_le.mpr big (by rwa [← e]))
  have yb : y < b := lt_of_le_of_ne hy.2 (by
    intro e
    exact not_le.mpr big (by rwa [e]))
  have ym : IsLocalMax f y := top.isLocalMax (Icc_mem_nhds ay yb)
  have h2 := hcurv y ⟨ay, yb⟩ big
  have lim := hasDerivAt_iff_tendsto_slope.mp
    (differentiableAt_of_deriv_ne_zero (ne_of_gt h2)).hasDerivAt
  have ev : ∀ᶠ z in 𝓝[>] y, 0 < slope (deriv f) y z :=
    (lim.eventually (lt_mem_nhds h2)).filter_mono
      (nhdsWithin_mono _ (fun _ hgt => ne_of_gt hgt))
  obtain ⟨c, cy, sc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  obtain ⟨d, yd, dc⟩ := exists_between (lt_min (show y < c from cy) yb)
  have db : d < b := (lt_min_iff.mp dc).2
  have sub : Icc y d ⊆ Icc a b := Icc_subset_Icc ay.le db.le
  have pos : ∀ z ∈ interior (Icc y d), 0 < deriv f z := by
    rw [interior_Icc]
    intro z hz
    have hs : 0 < slope (deriv f) y z :=
      sc ⟨hz.1, hz.2.trans (lt_min_iff.mp dc).1⟩
    rw [slope_def_field, ym.deriv_eq_zero, sub_zero] at hs
    exact pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hs)
      (inv_nonneg.mpr (sub_nonneg.mpr hz.1.le))
  have mono := strictMonoOn_of_deriv_pos (convex_Icc y d) (hc.mono sub) pos
  have inc : f y < f d := mono ⟨le_rfl, yd.le⟩ ⟨yd.le, le_rfl⟩ yd
  exact not_le.mpr inc (top (sub ⟨yd.le, le_rfl⟩))

/-- Arbitrarily late bounded samples of the corrected logarithm give
one ceiling on the entire ray. -/
theorem ray {a K L : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ici a))
    (curv : ∀ t > a, K < f t → 0 < deriv (deriv f) t)
    (sample : ∀ t ≥ a, ∃ b ≥ t, f b ≤ L) :
    ∀ x ≥ a, f x ≤ max (f a) (max K L) := by
  intro x ax
  obtain ⟨b, xb, hb⟩ := sample x ax
  apply ceiling (a := a) (b := b)
      (hc.mono (fun _ h => h.1)) (le_max_left _ _)
      (hb.trans ((le_max_right K L).trans (le_max_right _ _))) _ ⟨ax, xb⟩
  intro y hy big
  exact curv y hy.1 (lt_of_le_of_lt
    ((le_max_left K L).trans (le_max_right _ _)) big)

/-- The strict gain suffices for every nonnegative real exponent.
The step is used finitely many times for each target. -/
theorem all_orders (P : ℝ → Prop) (base : P 0)
    (step : ∀ a ≥ (0 : ℝ), P a → ∀ l ≥ (0 : ℝ), l < 1+a → P l)
    {q : ℝ} (hq : 0 ≤ q) : P q := by
  have go : ∀ n : ℕ, ∀ l : ℝ, 0 ≤ l → l ≤ (n : ℝ)/2 → P l := by
    intro n
    induction n with
    | zero =>
      intro l hl hu
      have : l = 0 := le_antisymm (by simpa using hu) hl
      exact this.symm ▸ base
    | succ n ih =>
      intro l hl hu
      have hn : 0 ≤ (n : ℝ)/2 := div_nonneg (Nat.cast_nonneg n) (by norm_num)
      have add := Nat.cast_succ (R := ℝ) n
      exact step _ hn (ih _ hn le_rfl) l hl (by rw [add] at hu; linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (2*q)
  exact go n q hq (by linarith)

#print axioms ceiling
#print axioms ray
#print axioms all_orders

end SpectralFlatness
