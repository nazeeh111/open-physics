import CQC.CoverThree
import CQC.CoverCommute

/-! Rank-free proof of the dimension-three step in Section 9. The
common matrix T need not be positive, normalized, or invertible. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix Finset
open scoped Matrix ComplexOrder

variable {T C E : Mat B}

theorem rotate_obstruction (h : Obstruction T C E) (U : Frame B) :
    Obstruction (view U T) (view U C) (view U E) := by
  constructor
  · change view U T * view U C = view U C * view U T
    rw [← view_mul,h.first.eq,view_mul]
  · change view U T * view U E = view U E * view U T
    rw [← view_mul,h.second.eq,view_mul]
  · rw [← view_mul, ← view_mul, ← view_add, ← view_mul]
    exact (view_zero _ _).mpr h.anti
  · rw [← view_mul]
    exact mt (view_zero _ _).mp h.nonzeroC
  · rw [← view_mul]
    exact mt (view_zero _ _).mp h.nonzeroE

theorem forced_trace {c : B → ℝ} (h : Obstruction T (diagR c) E)
    (hh : E.IsHermitian) (hf : Flat E) (hs : Flat (E*E)) :
    trace (diagR c) ≠ 0 ∧ trace E = 0 := by
  have edge := all_edges hh hf hs (not_scalar (switch_order h))
  obtain ⟨i,hi⟩ := anti_row h
  have opposite (j : B) (hj : j ≠ i) : c j = -c i := by
    have b := (mul_eq_zero.mp (hi j)).resolve_right (edge i j (Ne.symm hj))
    have e := Complex.ofReal_eq_zero.mp b
    linarith
  have hn : c i ≠ 0 := by
    intro hv
    apply not_scalar h 0
    ext k l : 1
    have hk : c k = 0 := by
      by_cases he : k = i
      · rw [he,hv]
      · rw [opposite k he,hv,neg_zero]
    simp [diagR,diagonal_apply,hk]
  have hz : E i i = 0 := by
    have a : c i + c i ≠ 0 := by intro e; apply hn; linarith
    exact (mul_eq_zero.mp (hi i)).resolve_left (Complex.ofReal_ne_zero.mpr a)
  have val (j : B) :
      (c j : ℂ) = (if j = i then 2 * (c i : ℂ) else 0) - (c i : ℂ) := by
    by_cases hj : j = i
    · rw [if_pos hj,hj]
      ring
    · rw [if_neg hj,opposite j hj,Complex.ofReal_neg,zero_sub]
  constructor
  · rw [diagR,trace_diagonal]
    have eq : ∑ j, (c j : ℂ) = -(c i : ℂ) := by
      calc
        _ = ∑ j : B, ((if j = i then 2 * (c i : ℂ) else 0) - (c i : ℂ)) :=
          sum_congr rfl fun j _ => val j
        _ = _ := by
          rw [sum_sub_distrib]
          simp [B]
          ring
    exact ne_of_eq_of_ne eq (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hn))
  · rw [trace]
    exact sum_eq_zero fun j _ => (hf j i).trans hz

theorem trace_conflict {U V : Frame B} {c e : B → ℝ}
    (hp : unbiased U V) (hc : Resolves C U c) (he : Resolves E V e)
    (h : Obstruction T C E) : trace C ≠ 0 ∧ trace E = 0 := by
  have a := rotate_obstruction h U
  change view U C = diagR c at hc
  rw [hc] at a
  have p := forced_trace a (view_hermitian he U) (view_flat he hp) (view_square_flat he hp)
  rw [← hc,view_trace,view_trace] at p
  exact p

/-- This implication fails in dimension two for the two Pauli axes. -/
theorem qutrit_anticommutation {U V : Frame B} {c e : B → ℝ}
    (hp : unbiased U V) (hc : Resolves C U c) (he : Resolves E V e)
    (h1 : Commute T C) (h2 : Commute T E) (ha : T * (C * E + E * C) = 0) :
    T * C = 0 ∨ T * E = 0 := by
  by_contra! h
  have b : Obstruction T C E := ⟨h1,h2,ha,h.1,h.2⟩
  exact (trace_conflict hp hc he b).1
    (trace_conflict (unbiased_reverse hp) he hc (switch_order b)).2

end CQC.Cover.Physical
