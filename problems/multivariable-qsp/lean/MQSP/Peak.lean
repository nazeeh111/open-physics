import MQSP.Blocks
import Mathlib.Algebra.Order.Group.PiLex

/-! A lexicographic leading coefficient detects the last phase up to
a fourth root of unity even when several signals commute. -/
noncomputable section
namespace MQSP
open ComplexConjugate
open scoped Classical

variable {m : ℕ}

def bounded (r : Row m) (w : Lattice m) : Prop :=
  ∀ k, toLex w < toLex k → r.1 k = 0 ∧ r.2 k = 0

def ready (r : Row m) : Prop :=
  ∃ w, bounded r w ∧ r.1 w + r.2 w ≠ 0 ∧ r.1 w - r.2 w ≠ 0

def peak (r : Row m) : Prop :=
  ∃ w, bounded r w ∧ r.1 w ≠ 0 ∧ (r.2 w = r.1 w ∨ r.2 w = -r.1 w)

def detects (r : Row m) (u : ℂ) : Prop :=
  ∃ w, r.2 w ≠ 0 ∧ (r.1 w = u^2 * r.2 w ∨ r.1 w = -(u^2) * r.2 w)

theorem scalar_eval (u : ℂ) (f : Laurent m) (w : Lattice m) :
    (scalar u * f : Laurent m) w = u * f w := AddMonoidAlgebra.single_zero_mul_apply f u w

theorem mon_eval (f : Laurent m) (v w : Lattice m) :
    (f * mon v) w = f (w-v) := by
  rw [mon, AddMonoidAlgebra.mul_single_apply, mul_one]

theorem add_eval (f g : Laurent m) (w : Lattice m) :
    (f+g) w = f w + g w := rfl

theorem sub_eval (f g : Laurent m) (w : Lattice m) :
    (f-g) w = f w - g w := rfl

theorem push_at (r : Row m) (v w : Lattice m) :
    ((push v r).1 w, (push v r).2 w) =
      ((1/2) * ((r.1 (w-v)+r.2 (w-v)) + (r.1 (w- -v)-r.2 (w- -v))),
       (1/2) * ((r.1 (w-v)+r.2 (w-v)) - (r.1 (w- -v)-r.2 (w- -v)))) := by
  simp only [push, mix, scalar_eval, add_eval, sub_eval, mon_eval]

theorem push_at_zero (r : Row m) (v w : Lattice m)
    (h₁ : r.1 (w-v) = 0 ∧ r.2 (w-v) = 0) (h₂ : r.1 (w- -v) = 0 ∧ r.2 (w- -v) = 0) :
    (push v r).1 w = 0 ∧ (push v r).2 w = 0 := by
  have h := push_at r v w
  simpa only [h₁.1, h₁.2, h₂.1, h₂.2, sub_zero, add_zero, mul_zero, Prod.mk.injEq] using h

theorem single_ready {u : ℂ} (h : unitPhase u) : ready ((scalar u, 0) : Row m) := by
  refine ⟨0, ?_, ?_, ?_⟩
  · intro k hk
    have hn : (0 : Lattice m) ≠ k := fun he => hk.ne (congrArg toLex he)
    simp [scalar, AddMonoidAlgebra.single_apply, hn]
  · simpa [scalar, AddMonoidAlgebra.single_apply] using h.ne_zero
  · simpa [scalar, AddMonoidAlgebra.single_apply] using h.ne_zero

variable {r : Row m} {v : Lattice m} {z : ℂ}

theorem ready.peak_push (h : ready r) (hv : v ≠ 0) : peak (push v r) := by
  obtain ⟨w, hb, ha, hd⟩ := h
  have hne : toLex v ≠ toLex (-v) := by
    intro e
    have he : v = -v := toLex.injective e
    apply hv
    funext i
    have hi := congrFun he i
    simp only [Pi.neg_apply] at hi
    change v i = 0
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have small := add_lt_add_left hlt (toLex w)
    refine ⟨w+ -v, ?_, ?_⟩
    · intro k hk
      rw [toLex_add] at hk
      exact push_at_zero _ _ _ (hb _ (by rw [toLex_sub, lt_sub_iff_add_lt]; exact small.trans hk))
        (hb _ (by rw [toLex_sub, lt_sub_iff_add_lt]; exact hk))
    · have low := hb (w+ -v-v) (by rw [toLex_sub, lt_sub_iff_add_lt, toLex_add]; exact small)
      have eq := push_at r v (w+ -v)
      simp only [add_sub_cancel_right, low.1, low.2, add_zero, zero_add, zero_sub,
        Prod.mk.injEq] at eq
      rw [eq.1, eq.2]
      exact ⟨mul_ne_zero (by norm_num) hd, Or.inr (mul_neg _ _)⟩
  · have small := add_lt_add_left hgt (toLex w)
    refine ⟨w+v, ?_, ?_⟩
    · intro k hk
      rw [toLex_add] at hk
      exact push_at_zero _ _ _ (hb _ (by rw [toLex_sub, lt_sub_iff_add_lt]; exact hk))
        (hb _ (by rw [toLex_sub, lt_sub_iff_add_lt]; exact small.trans hk))
    · have low := hb (w+v- -v) (by rw [toLex_sub, lt_sub_iff_add_lt, toLex_add]; exact small)
      have eq := push_at r v (w+v)
      simp only [add_sub_cancel_right, low.1, low.2, add_zero, sub_zero, Prod.mk.injEq] at eq
      rw [eq.1, eq.2]
      exact ⟨mul_ne_zero (by norm_num) ha, Or.inl rfl⟩

theorem peak.ready_turn (h : peak r) (h₁ : conj z ≠ z) (h₂ : conj z ≠ -z) :
    ready (turn z r) := by
  obtain ⟨w, hb, ha, hd⟩ := h
  have hs : z + conj z ≠ 0 := fun e => h₂ (eq_neg_of_add_eq_zero_right e)
  have ht : z - conj z ≠ 0 := sub_ne_zero.mpr (Ne.symm h₁)
  refine ⟨w, ?_, ?_⟩
  · intro k hk
    obtain ⟨a,b⟩ := hb k hk
    simp [turn, scalar_eval, a, b]
  · simp only [turn, scalar_eval]
    rcases hd with hd | hd
    · rw [hd, ← add_mul, ← sub_mul]
      exact ⟨mul_ne_zero hs ha, mul_ne_zero ht ha⟩
    · rw [hd, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, ← sub_mul, ← add_mul]
      exact ⟨mul_ne_zero ht ha, mul_ne_zero hs ha⟩

theorem peak.detects_turn (h : peak r) (hz : unitPhase z) : detects (turn z r) z := by
  obtain ⟨w, _, ha, hd⟩ := h
  have he : z^2 * conj z = z := by
    rw [sq, mul_assoc, show z * conj z = 1 from hz, mul_one]
  refine ⟨w, ?_⟩
  simp only [turn, scalar_eval]
  rcases hd with hd | hd
  · rw [hd]
    refine ⟨mul_ne_zero hz.bar.ne_zero ha, Or.inl ?_⟩
    rw [← mul_assoc, he]
  · rw [hd]
    refine ⟨mul_ne_zero hz.bar.ne_zero (neg_ne_zero.mpr ha), Or.inr ?_⟩
    rw [neg_mul, mul_neg, mul_neg, neg_neg, ← mul_assoc, he]

end MQSP
