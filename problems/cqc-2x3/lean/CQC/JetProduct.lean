import CQC.JetRounding

/-! Sound multiplication of quadratic polynomials with an interval
remainder. The discarded cubic and quartic terms, both input errors
and all ten roundings are accounted for. -/
namespace CQC.Cover.Grid

structure J where
  poly : Quad
  rem : I
  deriving DecidableEq, Repr

namespace J

def point (a : ℤ) : J := ⟨Quad.point a,I.point 0⟩
instance : Add J := ⟨fun a b => ⟨a.poly+b.poly,a.rem+b.rem⟩⟩
instance : Neg J := ⟨fun a => ⟨-a.poly,-a.rem⟩⟩
instance : Sub J := ⟨fun a b => a + -b⟩

def loss (p q : Quad) :=
  p.linearSize*q.squareSize + p.squareSize*(q.linearSize+q.squareSize)

def error (p q : J) :=
  loss p.poly q.poly + p.poly.size*q.rem.mag +
    (q.poly.size+q.rem.mag)*p.rem.mag + 5*unit

instance : Mul J := ⟨fun p q => ⟨p.poly*q.poly, I.sym (up (error p q))⟩⟩

noncomputable section

def Has (p : J) (w : Point) (x : ℝ) := p.rem.Has (x-p.poly.eval w)

theorem exact_point (a : ℤ) (w : Point) : (point a).Has w (val a) := by
  simp only [Has,point,Quad.eval_point,sub_self]
  simpa only [val_zero] using I.exact_point 0

variable {w : Point} {p q : J} {x y : ℝ}

theorem Has.add (h : p.Has w x) (k : q.Has w y) : (p+q).Has w (x+y) := by
  change (p.rem+q.rem).Has (x+y-(p.poly+q.poly).eval w)
  rw [Quad.eval_add,add_sub_add_comm]
  exact I.Has.add h k

theorem Has.neg (h : p.Has w x) : (-p).Has w (-x) := by
  change (-p.rem).Has (-x-(-p.poly).eval w)
  rw [Quad.eval_neg,show -x - -p.poly.eval w = -(x-p.poly.eval w) by ring]
  exact I.Has.neg h

theorem Has.sub (h : p.Has w x) (k : q.Has w y) : (p-q).Has w (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Has.size (h : p.Has w x) (hw : w.Inside) :
    |x| ≤ val (p.poly.size+p.rem.mag) := by
  have he := Quad.abs_add (p.poly.eval_bound hw) (I.Has.mag h)
  rwa [add_sub_cancel] at he

theorem scale_product {a b : ℤ} {u v : ℝ} (ha : |u| ≤ val a) (hb : |v| ≤ val b) :
    |(unit:ℝ)*(u*v)| ≤ val (a*b) := by
  rw [abs_mul,abs_of_pos pos,abs_mul,val_times,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)) pos.le

set_option maxHeartbeats 500000 in
theorem raw_value (p q : Quad) (w : Point) :
    (unit:ℝ)*(p.eval w*q.eval w) - (p.raw q).eval w =
    (unit:ℝ)*(p.linear w*q.square w) +
      (unit:ℝ)*(p.square w*(q.linear w+q.square w)) := by
  simp only [Quad.eval,Quad.linear,Quad.square,Quad.raw,val_add,val_times]
  ring

theorem raw_error (p q : Quad) (h : w.Inside) :
    |(unit:ℝ)*(p.eval w*q.eval w) - (p.raw q).eval w| ≤ val (loss p q) := by
  rw [raw_value]
  exact Quad.abs_add (scale_product (p.linear_bound h) (q.square_bound h))
    (scale_product (p.square_bound h) (Quad.abs_add (q.linear_bound h) (q.square_bound h)))

theorem product_error (hw : w.Inside) (h : p.Has w x) (k : q.Has w y) :
    |(unit:ℝ)*(x*y-(p.poly*q.poly).eval w)| ≤ val (error p q) := by
  have h₀ := raw_error p.poly q.poly hw
  have h₁ := scale_product (p.poly.eval_bound hw) (I.Has.mag k)
  have h₂ := scale_product (k.size hw) (I.Has.mag h)
  have h₃ := (p.poly.raw q.poly).round_bound hw
  rw [abs_sub_comm] at h₃
  have h₄ := Quad.abs_add (Quad.abs_add (Quad.abs_add h₀ h₁) h₂)
    (h₃.trans_eq val_five.symm)
  refine le_trans (le_of_eq (congrArg abs ?_)) h₄
  change (unit:ℝ)*(x*y-((p.poly.raw q.poly).map nearest).eval w) = _
  ring

theorem Has.mul (hw : w.Inside) (h : p.Has w x) (k : q.Has w y) : (p*q).Has w (x*y) := by
  apply I.has_sym
  have he := (product_error hw h k).trans (upper_product _)
  rw [abs_mul,abs_of_pos pos] at he
  exact le_of_mul_le_mul_left he pos

end
end J
end CQC.Cover.Grid
