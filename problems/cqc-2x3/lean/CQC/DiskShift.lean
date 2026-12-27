import CQC.DiskNear

/-! A moving vertical tangent, retaining the common displacement
factor through the last determinant. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

def pivot (f : Frame) (u d : J) := J.point unit+d*(u-f.X)
def shifted (f : Frame) (u d : J) := square f.Z*square (pivot f u d)

def moving (f : Frame) (u : J) (a : ℤ) (n k : ℕ) (b : ℤ) :=
  let p := contact f u a n
  let d := J.point b
  let r := shifted f u d
  let t := square f.Z
  let z := square u
  let g := grad f u p
  let q := two+d*(u-f.X)
  let j := diff t z r k
  let m := table z r a k
  let h := f.h*z
  let v := p.lower+two*d*g+h*square d*(p.costs.w+t*square q*j.g)
  let l := g+h*d*(m.w+t*q*widen j.n (slopeTail a k))
  admissible f u a && decide ((z+r).range.hi ≤ a) && certified v &&
    certified (v*(h*m.w)-square l)

variable {f : Frame} {S : Shape} {w : Point} {u d : J} {x y t : ℝ} {a b : ℤ} {n k : ℕ}

theorem shifted_ok (e : f.Has w S) (hu : u.Has w x) (hd : d.Has w t) :
    (shifted f u d).Has w (S.newSquare x t) := by
  have i : (J.point unit).Has w 1 := by simpa only [val_unit] using J.exact_point unit w
  exact (square_ok e.inside e.Z).mul e.inside
    (square_ok e.inside (i.add (hd.mul e.inside (hu.sub e.X))))

set_option maxHeartbeats 1500000 in
theorem moving_ok (e : f.Has w S) (hu : u.Has w x) (hz : 0 < S.Z)
    (hy : x^2+S.Z^2*y^2 < 1) (h : moving f u a n k b = true) : 0 ≤ S.E x y := by
  simp only [moving,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ok,hs⟩,hl⟩,hc⟩ := h
  have hw := e.inside
  have hd := conditions e hu ok
  have hx := square_ok hw hu
  have ht := square_ok hw e.Z
  have d := J.exact_point b w
  have hr := shifted_ok e hu d
  have ha := ((hx.add hr).range hw).2.trans (val_le.mpr hs)
  have p := contact_ok e hu hd n
  have j := diff_ok hw ht hx hr k
  have m := table_ok hw hx hr (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ha hd.lt k
  have q := (two_ok _).add (d.mul hw (hu.sub e.X))
  have l := e.h.mul hw hx
  have v := (l.mul hw (square_ok hw d)).mul hw
    (p.costs.w'.add ((ht.mul hw (square_ok hw q)).mul hw j.g))
  apply Shape.truncated_shift hd.pos hz hd.source hd.dest ha (radius_lt hd.lt) hy n k
  · intro z hm
    have g := (hu.mul hw (p.cross hm)).add e.mismatch
    exact nn hw ((p.lower.add (((two_ok _).mul hw d).mul hw g)).add v) hl
  intro z r hm hq
  have g := (hu.mul hw (p.cross hm)).add e.mismatch
  have slope := widen_ok (x := r) j.n (slope_tail_ok hd.lt k) hq
  have f₁ := (p.lower.add (((two_ok _).mul hw d).mul hw g)).add v
  have f₂ := g.add ((l.mul hw d).mul hw (m.w'.add ((ht.mul hw q).mul hw slope)))
  exact compare hw (square_ok hw f₂) (f₁.mul hw (l.mul hw m.w')) hc

end CQC.Cover.Vertical.Arithmetic
