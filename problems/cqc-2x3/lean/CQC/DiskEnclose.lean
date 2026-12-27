import CQC.DiskTable
import CQC.VerticalDivided

/-! From a finite table to enclosures of all three analytic costs. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

def power (x : I) : ℕ → I
  | 0 => I.point unit
  | n+1 => x*power x n

def tail (a : ℤ) (n : ℕ) := power (I.point a) n / I.point (unit-a)

def slopeTail (a : ℤ) (n : ℕ) :=
  let d := I.point (unit-a)
  power (I.point a) (n-1) * (I.point ((n:ℤ)*unit) + I.point unit / d) / d

def widen (x : J) (e : I) := x.attach ⟨0,e.hi⟩

structure Table where
  k : J
  d : J
  w : J

def table (x y : J) (a : ℤ) (n : ℕ) : Table :=
  let v := eval x y n
  let e := tail a n
  ⟨widen v.k e,widen v.d e,widen v.w e⟩

variable {v : Point} {p q : J} {a : ℤ} {s t : ℝ}

theorem power_ok {x : I} (h : x.Has s) (n : ℕ) : (power x n).Has (s^n) := by
  induction n with
  | zero => rw [power,pow_zero]; exact I.has_one
  | succ n ih => rw [power,pow_succ']; exact h.mul ih

theorem denom_ok (a : ℤ) : (I.point (unit-a)).Has (1-val a) := by
  simpa only [val_sub,val_unit] using I.exact_point (unit-a)

theorem tail_ok (ha : a < unit) (n : ℕ) : (tail a n).Has ((val a)^n/(1-val a)) :=
  (power_ok (I.exact_point a) n).div (denom_ok a) (sub_pos.mpr ha)

theorem slope_tail_ok (ha : a < unit) (n : ℕ) :
    (slopeTail a n).Has (truncError n (val a)) := by
  have hn : (I.point ((n:ℤ)*unit)).Has (n:ℝ) := by
    have h : val ((n:ℤ)*unit) = (n:ℝ) := by
      rw [val,Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ pos.ne']
    exact h ▸ I.exact_point _
  have h := I.has_one.div (denom_ok a) (sub_pos.mpr ha)
  exact ((power_ok (I.exact_point a) _).mul (hn.add h)).div (denom_ok a) (sub_pos.mpr ha)

theorem widen_ok {e : I} {l x b : ℝ} (h : p.Has v l) (he : e.Has b)
    (hb : l ≤ x ∧ x ≤ l+b) : (widen p e).Has v x := by
  have d : (I.mk 0 e.hi).Has (x-l) :=
    ⟨val_zero.trans_le (sub_nonneg.mpr hb.1),(sub_le_iff_le_add'.mpr hb.2).trans he.2⟩
  simpa only [add_sub_cancel] using h.attach d

structure Table.Has (q : Table) (w : Point) (s t : ℝ) : Prop where
  k : q.k.Has w (K s t)
  d : q.d.Has w (D s t)
  w' : q.w.Has w (W s t)

theorem table_ok (hv : v.Inside) (hp : p.Has v s) (hq : q.Has v t)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : s+t ≤ val a) (ha : a < unit) (n : ℕ) :
    (table p q a n).Has v s t := by
  have h := contains (quadratic hv) hp hq n
  have hd : val a < 1 := by rw [← val_unit]; exact lt_of_not_ge (fun h => (not_le.mpr ha) (val_le.mp h))
  obtain ⟨hk,hw⟩ := enclosures hs ht hr hd n
  have he := tail_ok ha n
  exact ⟨widen_ok h.k he hk,widen_ok h.d he (d_enclosure hs ht hr hd n),widen_ok h.w he hw⟩

theorem table_from_range (hv : v.Inside) (hp : p.Has v s) (hq : q.Has v t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : (p+q).range.hi < unit) (n : ℕ) :
    (table p q (p+q).range.hi n).Has v s t :=
  table_ok hv hp hq hs ht ((hp.add hq).range hv).2 ha n

end CQC.Cover.Vertical.Arithmetic
