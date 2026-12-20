import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Ring.Real

/-!
Topological consequences of a common single-scale obstruction.
Use F k x = 3 exp(4) F_k(x) + a_k^(2n-10) T_n in ordered-fields.tex.
The uniform Ward bound and the continuous heat correlations are
hypotheses. No continuity of the gap itself is assumed.
-/
noncomputable section
namespace PhaseOpenness
open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- The hypotheses of the compactness argument, with all phases using the
same tests and thresholds. The set of characters need not yet be compact. -/
structure Test (m : X → ℝ) where
  a : ℕ → ℝ
  c : ℝ
  F : ℕ → X → ℝ
  positive : ∀ k, 0 < a k
  floor_pos : 0 < c
  continuous : ∀ k, Continuous (F k)
  lower : ∀ k x, m x < a k → c ≤ F k x
  decay : ∀ x, 0 < m x → Tendsto (fun k => F k x) atTop (𝓝 0)

namespace Test
variable {m : X → ℝ} (t : Test m)

theorem witness (x : X) : 0 < m x ↔ ∃ k, t.F k x < t.c := by
  constructor
  · intro hx
    exact ((t.decay x hx).eventually_lt_const t.floor_pos).exists
  · rintro ⟨k,h⟩
    exact lt_of_lt_of_le (t.positive k) (le_of_not_gt fun h' => (not_le.mpr h) (t.lower k x h'))

theorem local_bound (x : X) (hx : 0 < m x) :
    ∃ k, ∀ᶠ y in 𝓝 x, t.a k ≤ m y := by
  obtain ⟨k,hk⟩ := (t.witness x).mp hx
  have h : ∀ᶠ y in 𝓝 x, t.F k y < t.c :=
    ((t.continuous k).tendsto x).eventually_lt_const hk
  exact ⟨k,h.mono fun y hy => le_of_not_gt fun h' => (not_le.mpr hy) (t.lower k y h')⟩

include t in
theorem gapped_open : IsOpen {x : X | 0 < m x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  obtain ⟨k,h⟩ := t.local_bound x hx
  exact h.mono fun _ hy => lt_of_lt_of_le (t.positive k) hy

include t in
theorem compact_common {K : Set X} (hc : IsCompact K) (hg : ∀ x ∈ K, 0 < m x) :
    ∃ g : ℝ, 0 < g ∧ ∀ x ∈ K, g ≤ m x := by
  refine hc.induction_on (p := fun A => ∃ g : ℝ, 0 < g ∧ ∀ x ∈ A, g ≤ m x)
    ⟨1, zero_lt_one, fun _ h => (Set.not_mem_empty _ h).elim⟩ ?_ ?_ ?_
  · intro A B hab h
    obtain ⟨g,hg',hl⟩ := h
    exact ⟨g,hg',fun x hx => hl x (hab hx)⟩
  · intro A B ha hb
    obtain ⟨a,ha',hl⟩ := ha
    obtain ⟨b,hb',hr⟩ := hb
    refine ⟨min a b, lt_min ha' hb', ?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact le_trans (min_le_left _ _) (hl x hx)
    · exact le_trans (min_le_right _ _) (hr x hx)
  · intro x hx
    obtain ⟨k,hk⟩ := t.local_bound x (hg x hx)
    exact ⟨{y | t.a k ≤ m y}, mem_nhdsWithin_of_mem_nhds hk,
      t.a k, t.positive k, fun _ hy => hy⟩

include t in
theorem arbitrarily_small {K : Set X} (hc : IsCompact K) (hm : ∀ x ∈ K, 0 ≤ m x) :
    (∀ g : ℝ, 0 < g → ∃ x ∈ K, m x < g) ↔ ∃ x ∈ K, m x = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp : ∀ x ∈ K, 0 < m x :=
      fun x hx => lt_of_le_of_ne (hm x hx) (fun hh => hn ⟨x,hx,hh.symm⟩)
    obtain ⟨g,hg,hb⟩ := t.compact_common hc hp
    obtain ⟨x,hx,hu⟩ := h g hg
    exact (not_le.mpr hu) (hb x hx)
  · rintro ⟨x,hx,he⟩ g hg
    exact ⟨x,hx,by rw [he]; exact hg⟩

#print axioms witness
#print axioms local_bound
#print axioms gapped_open
#print axioms compact_common
#print axioms arbitrarily_small
end Test
end PhaseOpenness
