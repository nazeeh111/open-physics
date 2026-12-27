import CQC.DiskChord
import CQC.DiskTable

/-! Affine lower bounds on a horizontal interval. The same finite
certificate can be used for every contact and every vertical argument.
Both endpoint comparisons are meaningful even on a singleton. -/

namespace CQC.Cover.Vertical.Horizontal
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic

structure Strip where
  lo : ℤ
  hi : ℤ
  center : ℤ
  pivot : ℤ
  order : ℕ
  base : ℤ
  gain : ℤ
  cost : ℤ
  extra : ℤ

namespace Strip

variable (d : Strip)

def lowerI (a : I) := I.point d.base + I.point d.gain * a
def upperI (a : I) := I.point d.cost + I.point d.extra * a

def endpoint (center : Acc I) (a : ℤ) :=
  let x := I.point a
  let t := I.point d.pivot
  let r := eval x t d.order
  let slope := center.w + (x-I.point d.center)*center.dx
  decide (0 ≤ (slope-d.lowerI x).lo) &&
    decide (0 ≤ (d.upperI x-t*(r.w-r.k)).lo)

def valid :=
  let r := eval (I.point d.center) (I.point d.pivot) d.order
  decide (0 ≤ d.lo) && decide (0 ≤ d.center) && decide (0 ≤ d.pivot) &&
    d.endpoint r d.lo && d.endpoint r d.hi

noncomputable def lower (w : ℝ) := val d.base + val d.gain * w
noncomputable def upper (w : ℝ) := val d.cost + val d.extra * w

private theorem interval_sign {x : I} {v : ℝ} (h : x.Has v) (hl : 0 ≤ x.lo) :
    0 ≤ v := (val_nonneg hl).trans h.1

theorem endpoint_ok (a : ℤ)
    (h : d.endpoint (eval (I.point d.center) (I.point d.pivot) d.order) a = true) :
    d.lower (val a) ≤ tangent (val d.center) (val d.pivot) (val a) d.order ∧
    val d.pivot * penalty (val a) (val d.pivot) d.order ≤ d.upper (val a) := by
  simp only [endpoint,Bool.and_eq_true,decide_eq_true_eq] at h
  have x := I.exact_point a
  have m := I.exact_point d.center
  have t := I.exact_point d.pivot
  have mid := contains interval m t d.order
  have endpt := contains interval x t d.order
  have l := (I.exact_point d.base).add ((I.exact_point d.gain).mul x)
  have u := (I.exact_point d.cost).add ((I.exact_point d.extra).mul x)
  exact ⟨sub_nonneg.mp (interval_sign ((mid.w.add ((x.sub m).mul mid.dx)).sub l) h.1),
    sub_nonneg.mp (interval_sign (u.sub (t.mul (endpt.w.sub endpt.k))) h.2)⟩

private theorem inside_segment {a b w : ℝ} (h : a ≤ w) (k : w ≤ b) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ w = blend r a b := by
  rcases (h.trans k).eq_or_lt with e|e
  · exact ⟨0,le_rfl,zero_le_one,by simp [blend,le_antisymm (k.trans_eq e.symm) h]⟩
  have h₀ := sub_pos.mpr e
  refine ⟨(w-a)/(b-a),div_nonneg (sub_nonneg.mpr h) h₀.le,?_,?_⟩
  · rw [div_le_iff₀ h₀,one_mul]
    exact sub_le_sub k le_rfl
  unfold blend
  field_simp
  ring

private theorem blend_mono {a b c d r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1)
    (ha : a ≤ c) (hb : b ≤ d) : blend r a b ≤ blend r c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1)) (mul_le_mul_of_nonneg_left hb hr)

set_option maxHeartbeats 800000 in
theorem sound (h : d.valid = true) {w : ℝ} (ha : val d.lo ≤ w) (hb : w ≤ val d.hi) :
    Minorant w (d.lower w) (d.upper w) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlo,hm⟩,hp⟩,hl⟩,hu⟩ := h
  have left := d.endpoint_ok d.lo hl
  have right := d.endpoint_ok d.hi hu
  obtain ⟨r,hr,h1,e⟩ := inside_segment ha hb
  have hab := ha.trans hb
  subst w
  refine (horizontal_minorant (val_nonneg hm) (val_nonneg hp) (val_nonneg hlo)
    hab hr h1 d.order).weaken ?_ ?_
  · have m := blend_mono hr h1 left.1 right.1
    unfold blend lower tangent at m ⊢
    linarith only [m]
  have m := blend_mono hr h1 left.2 right.2
  unfold blend upper at m ⊢
  linarith only [m]

end Strip
end CQC.Cover.Vertical.Horizontal
