import CQC.DiskStrip

/-! Positive and deliberately failing tests of the horizontal enclosure.
The first assertion is a continuous conclusion, including both endpoints. -/
namespace CQC.Cover.Vertical.Horizontal
open CQC.Cover.Grid

def firstStrip : Strip := ⟨0,unit,0,0,1,unit / 16,0,0,0⟩

theorem first_valid : firstStrip.valid = true := by decide +kernel

theorem first_bound {w : ℝ} (ha : 0 ≤ w) (hb : w ≤ 1) :
    Minorant w (val (unit/16)) 0 := by
  have h := firstStrip.sound first_valid
    (show val firstStrip.lo ≤ w from val_zero.trans_le ha)
    (show w ≤ val firstStrip.hi from hb.trans_eq val_unit.symm)
  simpa only [firstStrip,Strip.lower,Strip.upper,val_zero,zero_mul,add_zero] using h

theorem outside_pivot :
    (Strip.mk 0 unit unit (2*unit) 1 (unit/16) 0 (unit/1000) 0).valid = true := by decide +kernel

theorem single :
    (Strip.mk unit unit unit 0 2 (unit/8) 0 0 0).valid = true := by decide +kernel

theorem negative_control :
    (Strip.mk 0 unit 0 0 1 (unit/8) 0 0 0).valid = false ∧
    (Strip.mk 0 unit 0 0 1 0 0 (-1) 0).valid = false ∧
    (Strip.mk 0 unit 0 (-1) 1 0 0 0 0).valid = false := by decide +kernel

#print axioms first_valid
#print axioms first_bound
#print axioms outside_pivot
#print axioms single
#print axioms negative_control

end CQC.Cover.Vertical.Horizontal
