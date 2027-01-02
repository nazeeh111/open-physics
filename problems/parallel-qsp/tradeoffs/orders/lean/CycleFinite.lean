import CycleGrouping

/-!
# Exact maxima on finite nonempty test types

For infinite test types the pointwise statements in CycleGrouping
need only upper bounds. For finite types all maxima below are attained.
-/

noncomputable section
open Finset
namespace Cycle

variable {X G : Type*} [Fintype X] [Nonempty X] {n : ℕ}

/-- Largest directed difference on an edge. -/
def edgeMax (n : ℕ) (F : ℕ → X → ℝ) (t : ℕ) : ℝ :=
  univ.sup' univ_nonempty (contrast n F t)

/-- The sum of directed maxima. -/
def cost (n : ℕ) (F : ℕ → X → ℝ) : ℝ :=
  ∑ t ∈ range n, edgeMax n F t

/-- Maximum over tests of a group's log sum. -/
def peak (F : ℕ → X → ℝ) (A : Finset ℕ) : ℝ :=
  univ.sup' univ_nonempty (groupLog F A)

/-- Maximum over tests of the combined log sum. -/
def fullPeak (n : ℕ) (F : ℕ → X → ℝ) : ℝ :=
  peak F (range n)

theorem edge_caps (F : ℕ → X → ℝ) : Caps n F (edgeMax n F) :=
  fun t _ x => le_sup' (contrast n F t) (mem_univ x)

theorem cost_nonneg (n : ℕ) (F : ℕ → X → ℝ) :
    0 ≤ cost n F := total_nonneg (edge_caps F)

theorem cost_simplex (hn : 0 < n) (F : ℕ → X → ℝ) :
    InSimplex n F (cost n F) := caps_simplex hn (edge_caps F)

/-- No representation of this form has smaller scale than the cyclic cost. -/
theorem cost_minimal (hn : 0 < n) {F : ℕ → X → ℝ} {L : ℝ}
    (h : InSimplex n F L) : cost n F ≤ L := by
  obtain ⟨M, hc, hM⟩ := simplex_caps hn h
  rw [← hM]
  exact sum_le_sum fun t ht => sup'_le _ _ fun x _ => hc t ht x

theorem peak_attained (F : ℕ → X → ℝ) (A : Finset ℕ) :
    ∃ x, peak F A = groupLog F A x := by
  obtain ⟨x, _, hx⟩ := exists_mem_eq_sup' univ_nonempty (groupLog F A)
  exact ⟨x, hx⟩

theorem full_bound (n : ℕ) (F : ℕ → X → ℝ) (x : X) :
    ∑ i ∈ range n, F i x ≤ fullPeak n F :=
  le_sup' (groupLog F (range n)) (mem_univ x)

/-- One finite field, any grouping, with distinct maximizing tests allowed. -/
theorem price_of_grouping [Fintype G] [DecidableEq G] (hn : 0 < n)
    (F : ℕ → X → ℝ) (g : ℕ → G) :
    (∑ b, peak F (fiber n g b)) - fullPeak n F ≤
      cost n F * ∑ b, price hn (fiber n g b) := by
  rw [sub_le_iff_le_add']
  apply majorized hn (edge_caps F) (full_bound n F) g
  intro b
  obtain ⟨x, hx⟩ := peak_attained F (fiber n g b)
  exact ⟨x, hx.le⟩

end Cycle
