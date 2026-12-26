import CQC.JetPolynomial

/-! Uniform enclosures on the cube. A square coordinate is in
[0,1], whereas a mixed coordinate is enclosed symmetrically. -/
namespace CQC.Cover.Grid
namespace I

def zeroOne : I := ⟨0,unit⟩
def signed (a : ℤ) : I := sym |a|
def oneSide (a : ℤ) : I := hull (point 0) (point a)
def mid (r : I) := (r.lo+r.hi)/2
def radius (r : I) := max (mid r-r.lo) (r.hi-mid r)
def centered (r : I) := sym r.mag

noncomputable section
variable {w : ℝ} {r : I}

theorem has_zero : (point 0).Has 0 := by simpa only [val_zero] using exact_point 0
theorem has_one : (point unit).Has 1 := by simpa only [val_unit] using exact_point unit
theorem Has.centered (h : r.Has w) : r.centered.Has w := has_sym h.mag

theorem square_coord (h : |w| ≤ 1) : zeroOne.Has (w*w) := by
  change val 0 ≤ w*w ∧ w*w ≤ val unit
  rw [val_zero,val_unit]
  exact ⟨mul_self_nonneg _,(le_abs_self _).trans (Quad.unit_mul h h)⟩

theorem diagonal (a : ℤ) (h : |w| ≤ 1) : (oneSide a).Has (val a*(w*w)) := by
  rw [mul_comm]
  apply interval_mul (square_coord h)
  · change (oneSide a).Has (val 0*val a)
    rw [val_zero,zero_mul]
    exact has_zero.hull_left _
  change (oneSide a).Has (val unit*val a)
  rw [val_unit,one_mul]
  exact (exact_point _).hull_right _

theorem Has.normalized (h : r.Has w) :
    ∃ t : ℝ, |t| ≤ 1 ∧ w = val r.mid+val r.radius*t := by
  have hu : |w-val r.mid| ≤ val r.radius := by
    have hl : val (r.mid-r.lo) ≤ val r.radius := val_le.mpr (le_max_left _ _)
    have hr : val (r.hi-r.mid) ≤ val r.radius := val_le.mpr (le_max_right _ _)
    rw [val_sub] at hl hr
    exact abs_le.mpr ⟨by linarith only [h.1,hl],by linarith only [h.2,hr]⟩
  rcases ((abs_nonneg _).trans hu).eq_or_lt with h₀|h₀
  · exact ⟨0,by norm_num,by
      have he := sub_eq_zero.mp (abs_nonpos_iff.mp (hu.trans h₀.ge))
      rwa [mul_zero,add_zero]⟩
  refine ⟨(w-val r.mid)/val r.radius,?_,?_⟩
  · rwa [abs_div,abs_of_pos h₀,div_le_iff₀ h₀,one_mul]
  rw [mul_div_cancel₀ _ h₀.ne']
  ring

end
end I

namespace Quad

def range (p : Quad) :=
  I.point p.a + I.sym p.linearSize +
    (I.oneSide p.xx + I.signed p.xy + I.oneSide p.yy +
      I.signed p.xz + I.signed p.yz + I.oneSide p.zz)

noncomputable section
variable {w : Point}

theorem range_ok (p : Quad) (h : w.Inside) : p.range.Has (p.eval w) := by
  have hl := I.has_sym (p.linear_bound h)
  obtain ⟨hx,hy,hz⟩ := h
  have hq := (((((I.diagonal p.xx hx).add (I.has_sym (scaled p.xy (unit_mul hx hy)))).add
    (I.diagonal p.yy hy)).add (I.has_sym (scaled p.xz (unit_mul hx hz)))).add
    (I.has_sym (scaled p.yz (unit_mul hy hz)))).add (I.diagonal p.zz hz)
  exact ((I.exact_point p.a).add hl).add hq

end
end Quad
end CQC.Cover.Grid
