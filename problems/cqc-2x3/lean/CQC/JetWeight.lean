import CQC.JetPatch

/-! A separate enclosure for each of the three coordinates of
a signed weight. The determinant condition belongs to the exact
weights, not to arbitrary choices within these three intervals. -/
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.Grid CQC.Cover.Packed

def middle (p : ℕ) : ℤ :=
  if negative p then -((magnitude p 1 : ℕ) : ℤ) else (magnitude p 1 : ℤ)

def component (p : ℕ) (k : Fin 3) : ℤ :=
  if k = 1 then middle p else (magnitude p k.val : ℤ)

def Entry.signedJets (r : Entry) (X Y : J) (i : ℕ) (k : Fin 3) : J :=
  patch X Y (fun n => I.rat (component (word 128 r.bank n) k) 100000000000) i

noncomputable section

def part (p : Weight) (k : Fin 3) : ℝ := if k = 0 then p.a else if k = 1 then p.b else p.d

theorem part_read (p : ℕ) (k : Fin 3) :
    (I.rat (component p k) 100000000000).Has (part (readWeight p) k) := by
  have h := coefficient_ok (component p k)
  fin_cases k
  · simpa only [part,readWeight,component,if_true,show (0 : Fin 3) ≠ 1 by decide,if_false,
      Fin.val_zero,Int.cast_natCast] using h
  · change (I.rat (middle p) 100000000000).Has
      ((if negative p then -(magnitude p 1:ℝ) else (magnitude p 1:ℝ))/100000000000)
    simpa only [middle,apply_ite Int.cast,Int.cast_neg,Int.cast_natCast] using coefficient_ok (middle p)
  change (I.rat (magnitude p 2) 100000000000).Has ((magnitude p 2:ℝ)/100000000000)
  simpa only [Int.cast_natCast] using coefficient_ok (magnitude p 2)

theorem part_blend (x z : ℝ) (p q t s : Weight) (k : Fin 3) :
    part (Weight.blend x z p q t s) k =
      interpolate x z (part p k) (part q k) (part t k) (part s k) := by
  fin_cases k <;> rfl

theorem Entry.signed_ok (r : Entry) {w : Point} {X Y : J} {u v : ℝ}
    (hw : w.Inside) (hu : X.Has w u) (hv : Y.Has w v) (i : ℕ) (k : Fin 3) :
    (r.signedJets X Y i k).Has w (part (triple r.bank i u v) k) := by
  rw [triple,part_blend]
  exact bilinear_ok hw hu hv (part_read _ _) (part_read _ _) (part_read _ _) (part_read _ _)

end
end CQC.Cover.Boxes.Recorded
