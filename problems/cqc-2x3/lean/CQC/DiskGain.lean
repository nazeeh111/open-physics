import CQC.DiskNear

/-! Restricting the minimizing vertical coordinate permits a stronger
contact determinant. The restriction is certified by a separate slope
inequality at the proposed dyadic ratio. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

def gain (f : Frame) (u : J) (a : ℤ) (n : ℕ) (b : ℤ) :=
  let p := contact f u a n
  let r := J.point b
  let c := table (square u) (square f.Z*square r) a n
  let v := p.costs.w+square (J.point unit+r)*(p.costs.w-p.costs.k)
  admissible f u a && decide (0 ≤ b) && decide (b ≤ unit) && certified p.lower &&
    certified (f.target u-f.h*square u*r*c.w) && enough f u p v

variable {f : Frame} {S : Shape} {w : Point} {u : J} {x y : ℝ} {a b : ℤ} {n : ℕ}

set_option maxHeartbeats 720000 in
theorem gain_ok (e : f.Has w S) (hu : u.Has w x) (hz : 0 < S.Z)
    (hy : x^2+S.Z^2*y^2 < 1) (h : gain f u a n b = true) : 0 ≤ S.E x y := by
  simp only [gain,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ok,h₀⟩,h₁⟩,hl⟩,hs⟩,hc⟩ := h
  have hw := e.inside
  have hd := conditions e hu ok
  have hr := val_nonneg h₀
  have hr' : val b ≤ 1 := (val_le.mpr h₁).trans_eq val_unit
  have hx := square_ok hw hu
  have ht := square_ok hw e.Z
  have r := J.exact_point b w
  have ha : x^2+S.Z^2*(val b)^2 ≤ val a :=
    le_trans (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _)
      (by nlinarith only [hr,hr']))) hd.dest
  have c := table_ok hw hx (ht.mul hw (square_ok hw r)) (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ha hd.lt n
  have cut := compare hw (((e.h.mul hw hx).mul hw r).mul hw c.w') (e.target hu) hs
  have k := contact_ok e hu hd n
  have i : (J.point unit).Has w 1 := by simpa only [val_unit] using J.exact_point unit w
  have v := k.costs.w'.add ((square_ok hw (i.add r)).mul hw (k.costs.w'.sub k.costs.k))
  exact Shape.enhanced_truncated hd.pos hz hd.source hd.dest (radius_lt hd.lt)
    hr hr' cut hy n (nn hw k.lower hl) (enough_ok e hu k v hc)

end CQC.Cover.Vertical.Arithmetic
