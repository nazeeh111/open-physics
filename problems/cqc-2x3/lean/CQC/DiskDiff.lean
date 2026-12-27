import CQC.DiskEnclose
import CQC.VerticalMoved

/-! Simultaneous polynomial enclosures of the divided differences. In
the first order the varying coordinate is horizontal. Interchanging
the coordinates gives the data for a moving vertical tangent. The
recurrences do not divide by the distance between the arguments. -/

namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

structure Differences where
  base : Acc J
  one : J
  two : J
  second : J
  dx : J
  dy : J
  f : J
  g : J
  m : J
  n : J

def advance (s t b : J) (i : ℕ) (a : Differences) : Differences :=
  let x := b*a.one+a.base.left
  let y := b*a.two+ratio (i+1) 1*a.base.left
  let e : J := ratio 1 (2*i+3)
  let l := a.second * ratio 1 (i+2)
  let v := b+t
  ⟨step s t i a.base,x,y,v*a.second+ratio (i+2) 1*a.base.q+y,
    v*a.dx+a.base.p,(t+b)*a.dy+a.base.q+x,
    a.f+l*e,a.g+(l-ratio 79 100*a.two)*e,
    a.m+a.dx*e,a.n+(a.dy-ratio 79 100*ratio (i+1) 1*a.one)*e⟩

def diff (s t b : J) : ℕ → Differences
  | 0 =>
    let z : J := ratio 0 1
    ⟨eval s t 0,z,z,z,z,z,z,z,z,z⟩
  | i+1 => advance s t b i (diff s t b i)

structure Differences.Has (a : Differences) (w : Point) (s t b : ℝ) (i : ℕ) : Prop where
  base : Contains (fun p : J => p.Has w) a.base s t i
  one : a.one.Has w (powerFirst s b i)
  two : a.two.Has w (powerSecond s b i)
  second : a.second.Has w (baseSecond s t b i)
  dx : a.dx.Has w (firstX s t b i)
  dy : a.dy.Has w (firstY t s b i)
  f : a.f.Has w (partialSum (horizontal s t b) i)
  g : a.g.Has w (partialSum (verticalSecond t s b) i)
  m : a.m.Has w (partialSum (deltaX s t b) i)
  n : a.n.Has w (partialSum (deltaY t s b) i)

variable {w : Point} {s t b : ℝ} {x y z : J}

private theorem add_term (a : ℕ → ℝ) (i : ℕ) :
    partialSum a (i+1) = partialSum a i+a i := Finset.sum_range_succ _ _

set_option maxHeartbeats 950000 in
theorem advance_ok (hw : w.Inside) (hs : x.Has w s) (ht : y.Has w t)
    (hb : z.Has w b) {a : Differences} {i : ℕ} (h : a.Has w s t b i) :
    (advance x y z i a).Has w s t b (i+1) := by
  have e := quadratic hw
  have c₀ : (ratio 79 100 : J).Has w c := by
    simpa only [c,Nat.cast_ofNat] using e.rat 79 100 (by decide)
  have α := e.rat (i+1) 1 (by decide)
  have β := e.rat (i+2) 1 (by decide)
  have γ := e.rat 1 (i+2) (by omega)
  have ε := e.rat 1 (2*i+3) (by omega)
  push_cast at α β γ ε
  rw [div_one] at α β
  have p := (h.base).left
  have l := (hb.mul hw h.one).add p
  have r := (hb.mul hw h.two).add (e.mul α p)
  have f := h.second.mul hw γ
  have v := hb.add ht
  refine ⟨contains_step e hs ht h.base,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [powerFirst]; exact l
  · rw [powerSecond]; exact r
  · rw [baseSecond,powerSecond]
    exact ((v.mul hw h.second).add (e.mul β h.base.q)).add r
  · rw [firstX]; exact (v.mul hw h.dx).add h.base.p
  · rw [firstY,powerFirst]; exact (((ht.add hb).mul hw h.dy).add h.base.q).add l
  · rw [add_term,horizontal]
    simpa only [div_eq_mul_inv,one_mul] using h.f.add (f.mul hw ε)
  · rw [add_term,verticalSecond]
    simpa only [div_eq_mul_inv,one_mul] using h.g.add ((f.sub (c₀.mul hw h.two)).mul hw ε)
  · rw [add_term,deltaX]
    simpa only [div_eq_mul_inv,one_mul] using h.m.add (h.dx.mul hw ε)
  rw [add_term,deltaY]
  simpa only [div_eq_mul_inv,one_mul] using
    h.n.add ((h.dy.sub ((c₀.mul hw α).mul hw h.one)).mul hw ε)

theorem diff_ok (hw : w.Inside) (hs : x.Has w s) (ht : y.Has w t)
    (hb : z.Has w b) (i : ℕ) :
    (diff x y z i).Has w s t b i := by
  induction i with
  | zero =>
    have zero : (ratio 0 1 : J).Has w 0 := by simpa using (quadratic hw).rat 0 1 (by decide)
    refine ⟨contains (quadratic hw) hs ht 0,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [diff,powerFirst,powerSecond,baseSecond,firstX,firstY,partialSum,
        Finset.range_zero,Finset.sum_empty] <;> exact zero
  | succ i ih => exact advance_ok hw hs ht hb ih

end CQC.Cover.Vertical.Arithmetic
