import CQC.JetBounds
import CQC.JetProduct

/-! Constants, independent coordinates, range extraction and
addition of an error interval. Even intervals of width zero have
a normalized coordinate. -/
namespace CQC.Cover.Grid.J

def range (p : J) := p.poly.range+p.rem

def fromInterval (r : I) : J := ⟨Quad.point r.mid,r-I.point r.mid⟩
def integer (a : ℤ) : J := point (a*unit)
def attach (p : J) (r : I) : J := ⟨p.poly,p.rem+r⟩

def xVar (r : I) : J :=
  ⟨⟨r.mid,r.radius,0,0,0,0,0,0,0,0⟩,I.point 0⟩
def yVar (r : I) : J :=
  ⟨⟨r.mid,0,r.radius,0,0,0,0,0,0,0⟩,I.point 0⟩
def zVar (r : I) : J :=
  ⟨⟨r.mid,0,0,r.radius,0,0,0,0,0,0⟩,I.point 0⟩

noncomputable section

variable {w : Point} {x y z : ℝ} {p : J} {r : I}

theorem Has.range (h : p.Has w x) (hw : w.Inside) : p.range.Has x := by
  have he := (p.poly.range_ok hw).add h
  rwa [add_sub_cancel] at he

theorem interval_ok (w : Point) (h : r.Has x) : (fromInterval r).Has w x := by
  simp only [Has,fromInterval,Quad.eval_point]
  exact h.sub (I.exact_point _)

theorem integer_ok (w : Point) (a : ℤ) : (integer a).Has w a := by
  have he : val (a*unit) = (a:ℝ) := by
    rw [val,Int.cast_mul,mul_div_cancel_right₀ _ pos.ne']
  exact he ▸ exact_point (a*unit) w

theorem Has.attach (h : p.Has w x) (hr : r.Has y) : (p.attach r).Has w (x+y) := by
  change (p.rem+r).Has (x+y-p.poly.eval w)
  rw [show x+y-p.poly.eval w = x-p.poly.eval w+y by ring]
  exact I.Has.add h hr

theorem Has.attach_sub (h : p.Has w x) (hr : r.Has y) : (p.attach (-r)).Has w (x-y) := by
  rw [sub_eq_add_neg]
  exact h.attach hr.neg

theorem coordinates {a b c : I} (hx : a.Has x) (hy : b.Has y) (hz : c.Has z) :
    ∃ w : Point, w.Inside ∧ (xVar a).Has w x ∧ (yVar b).Has w y ∧ (zVar c).Has w z := by
  obtain ⟨u,hu,ha⟩ := hx.normalized
  obtain ⟨v,hv,hb⟩ := hy.normalized
  obtain ⟨t,ht,hc⟩ := hz.normalized
  refine ⟨⟨u,v,t⟩,⟨hu,hv,ht⟩,?_,?_,?_⟩
  · simpa [Has,xVar,Quad.eval,Quad.linear,Quad.square,val_zero,ha] using I.has_zero
  · simpa [Has,yVar,Quad.eval,Quad.linear,Quad.square,val_zero,hb] using I.has_zero
  simpa [Has,zVar,Quad.eval,Quad.linear,Quad.square,val_zero,hc] using I.has_zero

theorem Has.nonnegative (h : p.Has w x) (hw : w.Inside) (hc : 0 ≤ p.range.lo) :
    0 ≤ x := (val_nonneg hc).trans (h.range hw).1

theorem Has.positive (h : p.Has w x) (hw : w.Inside) (hc : 0 < p.range.lo) :
    0 < x := (val_pos hc).trans_le (h.range hw).1

end
end CQC.Cover.Grid.J
