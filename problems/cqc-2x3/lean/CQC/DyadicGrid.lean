import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact integer bounds for the 43-bit fractional grid used in
the rectangle verification. The integers are unbounded. A proof
depends on the inequalities themselves, not on the host word size. -/
namespace CQC.Cover.Grid

def unit : ℤ := 8796093022208
def lower (a b : ℤ) := a*unit/b
def upper (a b : ℤ) := -lower (-a) b
def down (a : ℤ) := a/unit
def up (a : ℤ) := -down (-a)
def nearest (a : ℤ) := (a+4398046511104)/unit

noncomputable section

def val (a : ℤ) : ℝ := (a:ℝ)/(unit:ℝ)

theorem unit_pos : 0 < unit := by decide
theorem pos : (0:ℝ) < (unit:ℝ) := by exact_mod_cast unit_pos

theorem val_add (a b : ℤ) : val (a+b) = val a+val b := by
  rw [val,val,val,Int.cast_add,add_div]

theorem val_neg (a : ℤ) : val (-a) = -val a := by
  rw [val,val,Int.cast_neg,neg_div]

theorem val_sub (a b : ℤ) : val (a-b) = val a-val b := by
  rw [sub_eq_add_neg,val_add,val_neg,sub_eq_add_neg]

theorem val_zero : val 0 = 0 := by simp [val]
theorem val_unit : val unit = 1 := div_self pos.ne'

theorem val_le {a b : ℤ} : val a ≤ val b ↔ a ≤ b := by
  rw [val,val,div_le_div_iff_of_pos_right pos,Int.cast_le]

theorem val_pos {a : ℤ} (ha : 0 < a) : 0 < val a :=
  div_pos (by exact_mod_cast ha) pos

theorem val_nonneg {a : ℤ} (ha : 0 ≤ a) : 0 ≤ val a := by
  simpa only [val_zero] using val_le.mpr ha

theorem val_abs (a : ℤ) : val |a| = |val a| := by
  rw [val,val,Int.cast_abs,abs_div,abs_of_pos pos]

theorem val_div (a b : ℤ) : val a / val b = (a:ℝ) / (b:ℝ) := by
  have h := pos.ne'
  rw [val,val,div_div_div_cancel_right₀ h]

theorem lower_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    val (lower a b) ≤ (a:ℝ)/(b:ℝ) := by
  have he : lower a b*b ≤ a*unit := Int.ediv_mul_le _ hb.ne'
  rw [val,div_le_div_iff₀ pos (by exact_mod_cast hb)]
  exact_mod_cast he

theorem upper_ge (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a:ℝ)/(b:ℝ) ≤ val (upper a b) := by
  have he := lower_le (-a) hb
  rw [Int.cast_neg,neg_div] at he
  rw [upper,val_neg]
  exact le_neg.mp he

theorem down_le (a b : ℤ) : val (down (a*b)) ≤ val a*val b := by
  have h : down (a*b)*unit ≤ a*b := Int.ediv_mul_le _ unit_pos.ne'
  have he : ((down (a*b)):ℝ)*(unit:ℝ) ≤ (a:ℝ)*b := by exact_mod_cast h
  rw [val,val,val,div_mul_div_comm]
  rw [← div_div,div_le_div_iff_of_pos_right pos,le_div_iff₀ pos]
  exact he

theorem up_ge (a b : ℤ) : val a*val b ≤ val (up (a*b)) := by
  have h := down_le (-a) b
  rw [neg_mul,val_neg,neg_mul] at h
  rw [up,val_neg]
  exact le_neg.mp h

theorem nearest_bounds (a : ℤ) :
    -(unit:ℤ) ≤ 2*(nearest a*unit-a) ∧ 2*(nearest a*unit-a) ≤ unit := by
  have hu := Int.ediv_mul_le (a+4398046511104) unit_pos.ne'
  have hl := (Int.ediv_le_iff_le_mul unit_pos).mp
    (show (a+4398046511104)/unit ≤ nearest a from le_rfl)
  change nearest a*unit ≤ a+4398046511104 at hu
  have he : unit = 8796093022208 := rfl
  omega

end
end CQC.Cover.Grid
