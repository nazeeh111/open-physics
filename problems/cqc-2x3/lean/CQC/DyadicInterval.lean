import CQC.DyadicGrid

/-! Sound interval operations on the integer grid. The division
rule includes a proof that the lower endpoint is strictly positive.
No assertion about floating-point approximations is needed. -/
namespace CQC.Cover.Grid

structure I where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

namespace I

def point (a : ℤ) : I := ⟨a,a⟩
def sym (a : ℤ) : I := ⟨-a,a⟩
def rat (a b : ℤ) : I := ⟨lower a b,upper a b⟩
def mag (q : I) := max q.hi (-q.lo)
def hull (p q : I) : I := ⟨min p.lo q.lo,max p.hi q.hi⟩
def mulPt (a b : ℤ) : I := ⟨down (a*b), up (a*b)⟩
def mulSide (a : ℤ) (q : I) : I := hull (mulPt a q.lo) (mulPt a q.hi)

instance : Neg I := ⟨fun p => ⟨-p.hi,-p.lo⟩⟩
instance : Add I := ⟨fun p q => ⟨p.lo+q.lo,p.hi+q.hi⟩⟩
instance : Sub I := ⟨fun p q => p + -q⟩
instance : Mul I := ⟨fun p q => hull (mulSide p.lo q) (mulSide p.hi q)⟩
instance : Div I := ⟨fun p q =>
  ⟨lower p.lo (if 0 ≤ p.lo then q.hi else q.lo),
   upper p.hi (if p.hi ≤ 0 then q.hi else q.lo)⟩⟩

noncomputable section

def Has (p : I) (x : ℝ) : Prop := val p.lo ≤ x ∧ x ≤ val p.hi

theorem exact_point (a : ℤ) : (point a).Has (val a) := ⟨le_rfl,le_rfl⟩

theorem exact_rat (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (rat a b).Has ((a:ℝ)/b) := ⟨lower_le a hb,upper_ge a hb⟩

variable {p q : I} {x y : ℝ}

theorem Has.neg (h : p.Has x) : (-p).Has (-x) := by
  change val (-p.hi) ≤ -x ∧ -x ≤ val (-p.lo)
  rw [val_neg,val_neg]
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

theorem Has.add (h : p.Has x) (k : q.Has y) : (p+q).Has (x+y) := by
  change val (p.lo+q.lo) ≤ x+y ∧ x+y ≤ val (p.hi+q.hi)
  rw [val_add,val_add]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem Has.sub (h : p.Has x) (k : q.Has y) : (p-q).Has (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Has.hull_left (h : p.Has x) (q : I) : (hull p q).Has x :=
  ⟨(val_le.mpr (min_le_left _ _)).trans h.1,h.2.trans (val_le.mpr (le_max_left _ _))⟩

theorem Has.hull_right (h : q.Has y) (p : I) : (hull p q).Has y :=
  ⟨(val_le.mpr (min_le_right _ _)).trans h.1,h.2.trans (val_le.mpr (le_max_right _ _))⟩

theorem Has.mag (h : p.Has x) : |x| ≤ val p.mag := by
  rw [abs_le]
  constructor
  · have he := val_le.mpr (le_max_right p.hi (-p.lo))
    rw [val_neg] at he
    exact (neg_le.mp he).trans h.1
  exact h.2.trans (val_le.mpr (le_max_left _ _))

theorem has_sym {k : ℤ} (he : |x| ≤ val k) : (sym k).Has x := by
  change val (-k) ≤ x ∧ x ≤ val k
  rw [val_neg]
  exact abs_le.mp he

theorem interval_mul {r : ℝ} (h : p.Has x) (hl : q.Has (val p.lo*r))
    (hu : q.Has (val p.hi*r)) : q.Has (x*r) := by
  rcases le_total 0 r with hr|hr
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right h.1 hr),
      (mul_le_mul_of_nonneg_right h.2 hr).trans hu.2⟩
  exact ⟨hu.1.trans (mul_le_mul_of_nonpos_right h.2 hr),
    (mul_le_mul_of_nonpos_right h.1 hr).trans hl.2⟩

theorem product_pt (a b : ℤ) : (mulPt a b).Has (val a*val b) :=
  ⟨down_le a b,up_ge a b⟩

theorem product_side (a : ℤ) (h : q.Has y) : (mulSide a q).Has (val a*y) := by
  rw [mul_comm]
  apply interval_mul h
  · rw [mul_comm]
    exact (product_pt _ _).hull_left _
  rw [mul_comm]
  exact (product_pt _ _).hull_right _

theorem Has.mul (h : p.Has x) (k : q.Has y) : (p*q).Has (x*y) :=
  interval_mul h ((product_side _ k).hull_left _) ((product_side _ k).hull_right _)

theorem lower_ratio (a : ℤ) (k : q.Has y) (hq : 0 < q.lo) :
    val (lower a (if 0 ≤ a then q.hi else q.lo)) ≤ val a/y := by
  have hy := (val_pos hq).trans_le k.1
  have hu := hq.trans_le (val_le.mp (k.1.trans k.2))
  split
  next h =>
    apply (lower_le a hu).trans
    rw [← val_div]
    exact div_le_div_of_nonneg_left (val_nonneg h) hy k.2
  next h =>
    apply (lower_le a hq).trans
    rw [← val_div,div_le_div_iff₀ (val_pos hq) hy]
    have hl : val a ≤ 0 := by rw [← val_zero]; exact val_le.mpr (le_of_not_ge h)
    exact mul_le_mul_of_nonpos_left k.1 hl

theorem upper_ratio (a : ℤ) (k : q.Has y) (hq : 0 < q.lo) :
    val a/y ≤ val (upper a (if a ≤ 0 then q.hi else q.lo)) := by
  have h := lower_ratio (-a) k hq
  simp only [val_neg,neg_div,neg_nonneg] at h
  rw [upper,val_neg]
  exact le_neg.mp h

theorem Has.div (h : p.Has x) (k : q.Has y) (hq : 0 < q.lo) : (p/q).Has (x/y) := by
  have hy := (val_pos hq).le.trans k.1
  exact ⟨(lower_ratio _ k hq).trans (div_le_div_of_nonneg_right h.1 hy),
    (div_le_div_of_nonneg_right h.2 hy).trans (upper_ratio _ k hq)⟩

end
end I
end CQC.Cover.Grid
