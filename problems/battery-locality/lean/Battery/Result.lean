import Battery.Problem
import Battery.Upper
import Mathlib.Analysis.Asymptotics.Theta

/-! # The order of the optimal ratio, without any assumed scaling law -/

noncomputable section
open Finset Filter Asymptotics
open scoped Matrix.L2OpNorm

namespace Battery.Qubit

/-- Uniform in both dimensions, the two decomposition sizes and the effective
charging locality. The input positivity is exactly positivity of the denominator. -/
theorem Attains.upper {k : ℕ} {r : ℝ} (h : Attains k r) (hk : 1 ≤ k) :
    r ≤ 30720 * Real.sqrt k := by
  classical
  cases h with
  | instance_of U H C hsize hb hh hc hp =>
    rw [denominator] at hp
    have hqg := pos_of_mul_pos_left hp (norm_nonneg _)
    have hg := pos_of_mul_pos_right hqg (Nat.cast_nonneg _)
    have hn := pos_of_mul_pos_right hp hqg.le
    have hq : 0 < (effective C : ℝ) := pos_of_mul_pos_left hqg hg.le
    have hq' : 1 ≤ effective C := Nat.succ_le_of_lt (by exact_mod_cast hq)
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    exact uniform_bound U H C hk' hg hq' hn (fun j => Nat.cast_le.mpr (hsize j))
      (load_le U H) hb hh (active_size C) hc

theorem realizable {k : ℕ} (hk : 1 ≤ k) :
    ∃ r, Attains k r ∧ max 2 (Real.sqrt k) ≤ r := by
  rcases le_total (Real.sqrt k) 2 with h | h
  · exact ⟨2, Witness.attains Witness.singleton_family hk, max_le le_rfl h⟩
  · have h2 : 2 ≤ k := by
      by_contra hn
      have he : k = 1 := by omega
      rw [he, Nat.cast_one, Real.sqrt_one] at h
      norm_num at h
    exact ⟨_, Witness.attains (Witness.family k h2) le_rfl, max_le h le_rfl⟩

theorem pointwise {k : ℕ} (hk : 1 ≤ k) :
    max 2 (Real.sqrt k) ≤ F k ∧ F k ≤ 30720 * Real.sqrt k := by
  obtain ⟨r, hr, hl⟩ := realizable hk
  have hu : ∀ x ∈ {x | Attains k x}, x ≤ 30720 * Real.sqrt k :=
    fun _ h => Attains.upper h hk
  have hne : {x | Attains k x}.Nonempty := ⟨r, hr⟩
  have hb : BddAbove {x | Attains k x} := ⟨_, fun _ h => hu _ h⟩
  exact ⟨hl.trans (le_csSup hb hr), csSup_le hne hu⟩

/-- Matching bounds for the supremum over all finite batteries and auxiliaries. -/
theorem order : F =Θ[atTop] (fun k : ℕ => Real.sqrt k) := by
  constructor
  · refine isBigO_iff.mpr ⟨30720, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h := pointwise hk
    have hp : 0 ≤ F k := (Real.sqrt_nonneg _).trans ((le_max_right _ _).trans h.1)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (Real.sqrt_nonneg _)] using h.2
  · refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h : Real.sqrt k ≤ F k := (le_max_right _ _).trans (pointwise hk).1
    have hp := (Real.sqrt_nonneg _).trans h
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg hp,
      abs_of_nonneg (Real.sqrt_nonneg _)] using h

end Battery.Qubit
