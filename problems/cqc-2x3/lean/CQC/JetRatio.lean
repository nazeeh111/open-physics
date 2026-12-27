import CQC.JetInverse
import CQC.ScalePivot
import CQC.TileEntry

/-! The scale factor around a rounded spectral pivot. The
triple of integers records the center and the two factors of the
cost. Their product is the numerator in units 10^(-16). -/
namespace CQC.Cover.Boxes.Recorded

open CQC.Cover.Grid

structure Switch where
  center : ℕ
  width : ℕ
  shrink : ℕ

namespace Switch

def numerator (p : Switch) (right : Bool) :=
  let m : ℤ := 100000000
  let c : ℤ := p.center
  I.rat ((p.width:ℤ)*p.shrink*(if right then m+c else m-c)) (m^3)

def safe (p : Switch) (l h : ℕ) (Y : J) : Bool :=
  if p.center ≤ l then (J.integer 1+Y).Safe else
    decide (h ≤ p.center) && (J.integer 1-Y).Safe

def jet (p : Switch) (l : ℕ) (Y : J) :=
  if p.center ≤ l then J.fromInterval (p.numerator true)/(J.integer 1+Y)
  else J.fromInterval (p.numerator false)/(J.integer 1-Y)

noncomputable section
variable {p : Switch} {d e : ℝ} {q : Pivot d e} {l h : ℕ} {w : Point} {y : ℝ} {Y : J}

structure Realizes (p : Switch) {d e : ℝ} (q : Pivot d e) : Prop where
  center : q.p = Geometry.coord p.center
  cost : q.cost = Geometry.coord p.width*Geometry.coord p.shrink

theorem Realizes.numer (hp : p.Realizes q) (right : Bool) :
    (p.numerator right).Has (q.cost*(if right then 1+q.p else 1-q.p)) := by
  rw [hp.cost,hp.center]
  have hc := I.exact_rat ((p.width:ℤ)*p.shrink*
    (if right then (100000000:ℤ)+p.center else (100000000:ℤ)-p.center))
    (b := (100000000:ℤ)^3) (by decide)
  cases right <;> simp only [Geometry.coord,Bool.false_eq_true,if_true,if_false,Int.cast_add,
    Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,Int.cast_mul] at hc ⊢
  · convert hc using 1
    ring
  convert hc using 1
  ring

theorem mono {a b : ℕ} (ha : a ≤ b) : Geometry.coord a ≤ Geometry.coord b :=
  div_le_div_of_nonneg_right (by exact_mod_cast ha) (by norm_num)

theorem at_right (hq : q.p ≤ y) : q.factor y = q.cost*(1+q.p)/(1+y) := by
  rw [Pivot.factor]
  split
  next h =>
    rw [le_antisymm h hq,mul_div_cancel_right₀ _ (sub_pos.mpr q.hi).ne',
      mul_div_cancel_right₀ _ (add_pos_of_pos_of_nonneg one_pos q.lo).ne']
  rfl

theorem enclosure (hp : p.Realizes q) (hw : w.Inside) (hy : Y.Has w y)
    (hl : Geometry.coord l ≤ y) (hh : y ≤ Geometry.coord h)
    (ht : p.safe l h Y = true) : (p.jet l Y).Has w (q.factor y) := by
  have hi : (J.integer 1).Has w 1 := by simpa using J.integer_ok w 1
  rw [safe] at ht
  rw [jet]
  by_cases he : p.center ≤ l
  · rw [if_pos he] at ht
    rw [if_pos he,at_right (hp.center.trans_le ((mono he).trans hl))]
    exact (J.interval_ok w (hp.numer true)).div (hi.add hy) hw ht
  rw [if_neg he,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hq : y ≤ q.p := by rw [hp.center]; exact hh.trans (mono ht.1)
  rw [if_neg he,Pivot.factor,if_pos hq]
  exact (J.interval_ok w (hp.numer false)).div (hi.sub hy) hw ht.2

end
end Switch
end CQC.Cover.Boxes.Recorded
