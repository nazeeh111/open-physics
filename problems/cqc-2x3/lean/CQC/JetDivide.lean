import CQC.JetInputs

/-! Division by a positive interval. The narrow-denominator branch
rounds each coefficient independently, and retains the signed
quotient of the old remainder. -/
namespace CQC.Cover.Grid

def Quad.divPoint (r : I) (a : ℤ) := (I.point a/r).mid

def Quad.divError (r : I) (a : ℤ) :=
  (I.point a/r-I.point (divPoint r a)).mag

def Quad.total (p : Quad) :=
  p.a+p.dx+p.dy+p.dz+p.xx+p.xy+p.yy+p.xz+p.yz+p.zz

def J.narrow (p : J) (r : I) : J :=
  ⟨p.poly.map (Quad.divPoint r),p.rem/r+I.sym (p.poly.map (Quad.divError r)).total⟩

def J.divide (p : J) (r : I) : J :=
  if unit/1000 < r.lo then p * J.fromInterval (I.point unit/r) else p.narrow r

noncomputable section
variable {x y : ℝ} {p : J} {r : I} {w : Point}

theorem I.Has.rounded (h : r.Has y) (hr : 0 < r.lo) (a : ℤ) :
    |val a/y-val (Quad.divPoint r a)| ≤ val (Quad.divError r a) :=
  (((I.exact_point a).div h hr).sub (I.exact_point _)).mag

theorem I.Has.rounded_term (h : r.Has y) (hr : 0 < r.lo) (a : ℤ)
    {u : ℝ} (hu : |u| ≤ 1) :
    |val a*u/y-val (Quad.divPoint r a)*u| ≤ val (Quad.divError r a) := by
  rw [mul_div_right_comm,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (h.rounded hr _)

theorem Quad.div_bound (p : Quad) (hw : w.Inside) (h : r.Has y) (hr : 0 < r.lo) :
    |p.eval w/y - (p.map (divPoint r)).eval w| ≤ val (p.map (divError r)).total := by
  obtain ⟨hx,hy,hz⟩ := hw
  have h₀ := h.rounded hr p.a
  have h₁ := abs_add (abs_add (h.rounded_term hr p.dx hx) (h.rounded_term hr p.dy hy))
    (h.rounded_term hr p.dz hz)
  have h₂ := abs_add (abs_add (abs_add (abs_add
    (abs_add (h.rounded_term hr p.xx (unit_mul hx hx))
      (h.rounded_term hr p.xy (unit_mul hx hy))) (h.rounded_term hr p.yy (unit_mul hy hy)))
      (h.rounded_term hr p.xz (unit_mul hx hz))) (h.rounded_term hr p.yz (unit_mul hy hz)))
      (h.rounded_term hr p.zz (unit_mul hz hz))
  have he := abs_add (abs_add h₀ h₁) h₂
  refine le_trans (le_of_eq (congrArg abs ?_)) (he.trans_eq ?_)
  · simp only [eval,linear,square,map]
    ring
  simp only [total,map,add_assoc]

theorem J.Has.narrow (h : p.Has w x) (k : r.Has y) (hr : 0 < r.lo) (hw : w.Inside) :
    (p.narrow r).Has w (x/y) := by
  have he := (I.Has.div h k hr).add (I.has_sym (p.poly.div_bound hw k hr))
  rw [sub_div,sub_add_sub_cancel] at he
  exact he

theorem J.Has.divide (h : p.Has w x) (k : r.Has y) (hr : 0 < r.lo) (hw : w.Inside) :
    (p.divide r).Has w (x/y) := by
  rw [J.divide]
  split
  · have he := h.mul hw (J.interval_ok w (I.has_one.div k hr))
    rwa [← mul_div_assoc,mul_one] at he
  exact h.narrow k hr hw

end
end CQC.Cover.Grid
