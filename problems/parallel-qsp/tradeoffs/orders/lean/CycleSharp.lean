import CycleFinite

/-!
# Sharpness of the finite comparison

At the prefix vertices the common grouping bound is attained by every
partition. This gives a sharp statement for real arrays. These arrays
are not asserted to be evaluations of polynomial factors.
-/

noncomputable section
open Finset
namespace Cycle

variable {n : ℕ} [NeZero n]

/-- A test for every prefix vertex. -/
def model (n i : ℕ) (x : Fin n) : ℝ :=
  vertex n x.val i

theorem model_full : fullPeak n (model n) = 0 := by
  obtain ⟨x, he⟩ := peak_attained (model n) (range n)
  exact he.trans (vertex_zero (NeZero.pos n) (mem_range.mpr x.isLt))

theorem model_peak (hn : 0 < n) (A : Finset ℕ) :
    peak (model n) A = price hn A := by
  apply le_antisymm
  · refine sup'_le _ _ fun x _ => ?_
    exact vertex_group_le hn A x.val (mem_range.mpr x.isLt)
  · refine price_le hn A fun t ht => ?_
    rw [← vertex_group]
    let x : Fin n := ⟨t, mem_range.mp ht⟩
    have h := le_sup' (groupLog (model n) A) (mem_univ x)
    change groupLog (model n) A x ≤ peak (model n) A
    exact h

theorem model_edge {i : ℕ} (hi : i ∈ range n) (hn : 2 ≤ n) :
    edgeMax n (model n) i = if i+1 = n then 1 else 0 := by
  apply le_antisymm
  · refine sup'_le _ _ fun x _ => ?_
    exact vertex_edge hi x.val
  · by_cases e : i+1 = n
    · have ni : 0 < i := by omega
      let x : Fin n := ⟨0, by omega⟩
      have v := le_sup' (contrast n (model n) i) (mem_univ x)
      have vv : contrast n (model n) i x = 1 := by
        simp only [contrast, model, x, vertex, e, Nat.mod_self, Nat.zero_le, if_true,
          if_neg (not_le_of_gt ni)]
        ring
      rw [if_pos e]
      exact vv.symm.le.trans v
    · have ii := mem_range.mp hi
      let x : Fin n := ⟨n-1, by omega⟩
      have v := le_sup' (contrast n (model n) i) (mem_univ x)
      have vv : contrast n (model n) i x = 0 := by
        have a : i ≤ n-1 := by omega
        have b : (i+1)%n ≤ n-1 := by
          have lt := Nat.mod_lt (i+1) (NeZero.pos n)
          omega
        simp [contrast, model, vertex, x, a, b]
      rw [if_neg e]
      exact vv.symm.le.trans v

theorem model_cost (hn : 2 ≤ n) : cost n (model n) = 1 := by
  unfold cost
  rw [sum_congr rfl (fun i hi => model_edge hi hn)]
  obtain _ | n := n
  · omega
  simp [Nat.succ_eq_add_one]

/-- All partitions attain the price bound for this one table. -/
theorem all_tight {G : Type*} [Fintype G] [DecidableEq G]
    (hn : 2 ≤ n) (g : ℕ → G) :
    (∑ b, peak (model n) (fiber n g b)) - fullPeak n (model n) =
      cost n (model n) * ∑ b, price (NeZero.pos n) (fiber n g b) := by
  simp_rw [model_peak (NeZero.pos n), model_full, model_cost hn, sub_zero, one_mul]

end Cycle
