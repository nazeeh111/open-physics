import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The one-end envelope

Coordinates are zero-based. The integral score below is twice the sum
of the manuscript's unnormalized maxima, or 2k times the normalized
sum. All differences of scores are taken in the integers.
-/

open Finset
namespace Frontier

/-- At stage r the threshold c is available exactly when c ≤ r. -/
def step (c r : ℕ) : ℤ := if c ≤ r then 2 * (c : ℤ) else 0

def term (c r : ℕ) : ℤ := max (r : ℤ) (step c r)

/-- The score in units of 1/(2k). -/
def one (k c : ℕ) : ℤ := ∑ r ∈ range k, term c r

/-- A zero-based threshold realizing the leftmost maximum for k ≥ 2. -/
def cut (k : ℕ) : ℕ := (2*k) / 3

/-- Integer numerator for the upper portion of the one-end score. -/
def quadratic (k c : ℕ) : ℤ := (c:ℤ)*(c-1) + 4*c*((k:ℤ)-c)

theorem doubled_ramp (m : ℕ) : 2 * ∑ r ∈ range m, (r:ℤ) = (m:ℤ)*(m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith

theorem initial_ramp (c : ℕ) : one c c = ∑ r ∈ range c, (r:ℤ) := by
  refine sum_congr rfl ?_
  intro r hr
  have h := mem_range.mp hr
  unfold term step
  rw [if_neg (not_le.mpr h), max_eq_left (Int.natCast_nonneg _)]

theorem saturated (k c : ℕ) (hck : c ≤ k) (h : k ≤ 2*c+1) :
    2 * one k c = quadratic k c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hck
  have e : ∀ r ∈ range m, term c (c+r) = 2*(c:ℤ) := by
    intro r hr
    have hr' := mem_range.mp hr
    unfold term step
    rw [if_pos (by omega), max_eq_right (by omega)]
  have t : one (c+m) c = one c c + (m:ℤ)*(2*c) := by
    unfold one
    rw [sum_range_add, sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]
  rw [t, initial_ramp]
  unfold quadratic
  rw [Nat.cast_add]
  linarith [doubled_ramp c]

theorem unsaturated (k c : ℕ) (h : 2*c ≤ k) :
    2 * one k c = (k:ℤ)*(k-1) + c*(c+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have t : one (2*c+m) c = one (2*c) c + ∑ r ∈ range m, ((2*c+r:ℕ):ℤ) := by
    unfold one
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    unfold term step
    rw [if_pos (by omega), max_eq_left (by omega)]
  have ramp := doubled_ramp (2*c+m)
  rw [sum_range_add] at ramp
  have a := saturated (2*c) c (by omega) (by omega)
  unfold quadratic at a
  push_cast at a
  have b := doubled_ramp (2*c)
  push_cast at b
  rw [t]
  push_cast at ramp ⊢
  linarith

/-- The quotient is the ceiling of 2(k−1)/3, including the divisible case. -/
theorem cut_ceiling (k : ℕ) : cut k = (2*(k-1)+2)/3 := by
  unfold cut
  omega

theorem cut_spec (k : ℕ) :
    2*(k-1) ≤ 3*cut k ∧ ∀ a : ℕ, 2*(k-1) ≤ 3*a → cut k ≤ a := by
  unfold cut
  constructor
  · omega
  · intro a ha
    omega

theorem cut_range {k : ℕ} (hk : 0 < k) : cut k < k := by
  unfold cut
  omega

theorem cut_large (k : ℕ) : k ≤ 2*cut k+1 := by
  unfold cut
  omega

theorem cut_value (k : ℕ) : 2 * one k (cut k) = quadratic k (cut k) :=
  saturated _ _ (by unfold cut; omega) (cut_large k)

theorem above_change {k c : ℕ} (hc : c < k) (h : k ≤ 2*c+1) :
    2 * (one k (c+1) - one k c) = 4*((k:ℤ)-1) - 6*c := by
  rw [mul_sub, saturated _ _ hc (by omega), saturated _ _ hc.le h]
  unfold quadratic
  push_cast
  ring

theorem below_change {k c : ℕ} (h : 2*c+1 < k) :
    one k (c+1) - one k c = (c:ℤ)+1 := by
  have a := unsaturated k c (by omega)
  have b := unsaturated k (c+1) (by omega)
  push_cast at b
  linarith

theorem rising {k c : ℕ} (h : c < cut k) : one k c < one k (c+1) := by
  by_cases e : k ≤ 2*c+1
  · have t := above_change (k:=k) (c:=c) (by unfold cut at h; omega) e
    unfold cut at h
    omega
  · have t := below_change (lt_of_not_ge e)
    omega

theorem falling {k c : ℕ} (h : cut k ≤ c) (hc : c < k) :
    one k (c+1) ≤ one k c := by
  unfold cut at h
  have t := above_change hc (by omega)
  omega

theorem strict_falling {k c : ℕ} (h : cut k < c) (hc : c < k) :
    one k (c+1) < one k c := by
  unfold cut at h
  have t := above_change hc (by omega)
  omega

theorem before {k c : ℕ} (h : c < cut k) : one k c < one k (cut k) := by
  have rise : StrictMonoOn (one k) (Set.Iic (cut k)) := by
    intro a ha b hb ab
    change b ≤ cut k at hb
    clear ha
    induction b, ab using Nat.le_induction with
    | base => exact rising hb
    | succ b hb' ih =>
      exact lt_trans (ih (by omega)) (rising hb)
  exact rise (Set.mem_Iic.mpr h.le) (Set.mem_Iic.mpr le_rfl) h

theorem after {k c : ℕ} (h : cut k ≤ c) (hc : c ≤ k) : one k c ≤ one k (cut k) := by
  induction c, h using Nat.le_induction with
  | base => exact le_rfl
  | succ c h ih =>
    exact le_trans (falling h hc) (ih (by omega))

/-- This comparison also permits the full prefix, a second copy of zero. -/
theorem one_le {k c : ℕ} (h : c ≤ k) : one k c ≤ one k (cut k) := by
  rcases lt_or_ge c (cut k) with e|e
  · exact (before e).le
  · exact after e h

theorem maximizers {k c : ℕ} (hc : c < k) :
    one k c = one k (cut k) ↔
      c = cut k ∨ (c = cut k + 1 ∧ 3*cut k + 2 = 2*k) := by
  by_cases lt : c < cut k
  · have t := before lt
    omega
  by_cases gt : cut k + 1 < c
  · have e : one k (c-1+1) < one k (c-1) :=
      strict_falling (by omega) (by omega)
    have f : one k (c-1) ≤ one k (cut k) := one_le (by omega)
    rw [Nat.sub_add_cancel (by omega)] at e
    omega
  by_cases eq : c = cut k
  · simp [eq]
  · have t : c = cut k + 1 := by omega
    rw [t]
    have e := above_change (k:=k) (c:=cut k) (by omega) (cut_large k)
    omega

theorem one_maximum {k : ℕ} (hk : 0 < k) :
    2 * (range k).sup' (nonempty_range_iff.mpr hk.ne') (one k) = quadratic k (cut k) := by
  have e : (range k).sup' (nonempty_range_iff.mpr hk.ne') (one k) = one k (cut k) :=
    le_antisymm (sup'_le _ _ fun _ h => one_le (mem_range.mp h).le)
      (le_sup' _ (mem_range.mpr (cut_range hk)))
  rw [e, cut_value]

/-- Exactly one additional maximizer occurs when k has residue one and k ≥ 4. -/
theorem tie {k : ℕ} (hk : 2 ≤ k) :
    (cut k + 1 < k ∧ one k (cut k+1) = one k (cut k)) ↔ k%3 = 1 := by
  by_cases e : cut k + 1 < k
  · rw [maximizers e]
    unfold cut at *
    omega
  · unfold cut at *
    omega

/-- Exact correction depending on k modulo three. -/
theorem correction (k : ℕ) :
    3 * quadratic k (cut k) = 4*(k:ℤ)^2 - 2*k - if k%3 = 1 then 2 else 0 := by
  let z : ℤ := 2*(k:ℤ)-3*cut k
  have e : 3 * quadratic k (cut k) = 4*(k:ℤ)^2 - 2*k - z*(z-1) := by
    unfold quadratic z
    ring
  rw [e]
  have hz : z = 0 ∨ z = 1 ∨ z = 2 := by unfold z cut; omega
  have f : z = 2 ↔ k%3 = 1 := by unfold z cut; omega
  rcases hz with h | h | h
  · rw [if_neg (by omega), h]
    ring
  · rw [if_neg (by omega), h]
    ring
  · rw [if_pos (by omega), h]
    ring

end Frontier
