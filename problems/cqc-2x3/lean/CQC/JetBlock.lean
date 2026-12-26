import CQC.JetMoment

/-! Two signed moment tests for interval or exact rational inputs.
The real matrix evaluated here has dimension five. The entries in
the first three rows are data, the last two come from the prescribed
weight. -/
namespace CQC.Cover.MomentBlock
open CQC.Cover.Grid CQC.Cover.Elimination Finset

structure Data (α : Type) where
  h : α
  j : Triple α
  l : Triple α
  U : Three α
  V : Three α

def Data.map {α β : Type} (t : Data α) (f : α → β) : Data β where
  h := f t.h
  j i := f (t.j i)
  l i := f (t.l i)
  U i k := f (t.U i k)
  V i k := f (t.V i k)

def sign (positive : Bool) : ℤ := if positive then 1 else -1

def ranges (p : Data I) (b : Bool) : Enclosure (Fin 5) :=
  let r := sign b
  extend (fun i k => p.U i k+I.rat r 1*p.V i k) p.j p.l
    (p.h*I.rat 45 11) (p.h*I.rat (-r*45) 11) (p.h*I.rat 675 44)

abbrev Steps := List (Elimination.Pivot (Fin 5))

def certifies (p : Data I) (l : Bool → Steps) : Bool :=
  decide (0 < p.h.lo) &&
  decide (∀ b, indices (l b) = univ ∧ check (ranges p b) (l b) = true)

noncomputable section

def Contains (p : Data I) (t : Data ℝ) :=
  p.h.Has t.h ∧ (∀ i, (p.j i).Has (t.j i)) ∧ (∀ i, (p.l i).Has (t.l i)) ∧
    Covers p.U t.U ∧ Covers p.V t.V

def Data.Moments (t : Data ℝ) :=
  Price.Moments (fun i k => t.U i k/t.h) (fun i k => t.V i k/t.h)
    (fun i => t.j i/t.h) (fun i => t.l i/t.h)

theorem extend_covers {M : Three I} {N : Three ℝ} {j l : Triple I} {u v : Triple ℝ}
    {a b c : I} {x y z : ℝ} (hm : Covers M N) (hj : ∀ i, (j i).Has (u i))
    (hl : ∀ i, (l i).Has (v i)) (ha : a.Has x) (hb : b.Has y) (hc : c.Has z) :
    Covers (extend M j l a b c) (extend N u v x y z) := by
  intro i k
  fin_cases i <;> fin_cases k
  · exact hm 0 0
  · exact hm 0 1
  · exact hm 0 2
  · exact hj 0
  · exact hl 0
  · exact hm 1 0
  · exact hm 1 1
  · exact hm 1 2
  · exact hj 1
  · exact hl 1
  · exact hm 2 0
  · exact hm 2 1
  · exact hm 2 2
  · exact hj 2
  · exact hl 2
  · exact hj 0
  · exact hj 1
  · exact hj 2
  · exact ha
  · exact hb
  · exact hl 0
  · exact hl 1
  · exact hl 2
  · exact hb
  · exact hc

variable {p : Data I} {t : Data ℝ}

theorem Contains.ranges (h : Contains p t) (b : Bool) :
    Covers (MomentBlock.ranges p b) (block t.h (sign b:ℝ) t.U t.V t.j t.l) := by
  obtain ⟨hh,hj,hl,hu,hv⟩ := h
  have hs : (I.rat (sign b) 1).Has (sign b:ℝ) := by
    simpa using I.exact_rat (sign b) (by decide : (0:ℤ)<1)
  refine extend_covers (fun i k => (hu i k).add (hs.mul (hv i k))) hj hl
    (hh.mul ?_) (hh.mul ?_) (hh.mul ?_)
  · simpa using I.exact_rat 45 (by decide : (0:ℤ)<11)
  · simpa only [Int.cast_neg,Int.cast_mul,Int.cast_ofNat] using
      I.exact_rat (-sign b*45) (by decide : (0:ℤ)<11)
  simpa using I.exact_rat 675 (by decide : (0:ℤ)<44)

theorem verify (h : Contains p t) (hu : Symmetric t.U) (hv : Symmetric t.V)
    {l : Bool → Steps} (ht : certifies p l = true) : t.Moments := by
  rw [certifies,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ht
  have he (b : Bool) := all_entries (l b) (block_symmetric hu hv t.h (sign b) t.j t.l)
    (h.ranges b) (ht.2 b).1 (ht.2 b).2
  apply signed ((val_pos ht.1).trans_le h.1.1)
  · simpa only [sign,if_true,Int.cast_one] using he true
  simpa only [sign,Bool.false_eq_true,if_false,Int.cast_neg,Int.cast_one] using he false

theorem rational (t : Data ℤ) {d : ℤ} (hd : 0 < d) :
    Contains (t.map (fun a => I.rat a d)) (t.map (fun a => (a:ℝ)/d)) :=
  ⟨I.exact_rat _ hd,fun _ => I.exact_rat _ hd,fun _ => I.exact_rat _ hd,
    fun _ _ => I.exact_rat _ hd,fun _ _ => I.exact_rat _ hd⟩

end
end CQC.Cover.MomentBlock
