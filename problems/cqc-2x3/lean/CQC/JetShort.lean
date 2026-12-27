import CQC.JetSums

/-! Eliminate exact zeros and units before rounding a product.
This includes the exact constants in the sparse matrix layout. -/
namespace CQC.Cover.Grid.J

def times (p q : J) : J :=
  if p = 0 ∨ q = 0 then 0
  else if p = integer 1 then q
  else if q = integer 1 then p else p*q

noncomputable section
variable {w : Point} {p q : J} {x y : ℝ}

theorem Has.at_constant {k : ℤ} (h : (point k).Has w x) : x = val k := by
  simp only [Has,point,I.Has,I.point,Quad.eval_point,val_zero] at h
  exact sub_eq_zero.mp (le_antisymm h.2 h.1)

theorem Has.at_zero (h : (0:J).Has w x) : x = 0 := by
  change (point 0).Has w x at h
  exact h.at_constant.trans val_zero

theorem Has.at_one (h : (integer 1).Has w x) : x = 1 := by
  rw [integer,one_mul] at h
  exact h.at_constant.trans val_unit

theorem Has.times (hw : w.Inside) (hp : p.Has w x) (hq : q.Has w y) :
    (p.times q).Has w (x*y) := by
  rw [J.times]
  split
  next h =>
    rcases h with h|h
    · subst p; rw [hp.at_zero,zero_mul]; exact zero_ok w
    subst q; rw [hq.at_zero,mul_zero]; exact zero_ok w
  split
  next h =>
    subst p; rw [hp.at_one,one_mul]; exact hq
  split
  next h =>
    subst q; rw [hq.at_one,mul_one]; exact hp
  exact hp.mul hw hq

end
end CQC.Cover.Grid.J
