import CQC.DiskFar
import CQC.DiskSeed

/-! The vertical scale can tend to zero in the tail and unrestricted
systems. A tangent at zero has no intercept. Retain the determinant
before multiplying by the square of this scale or the square of the
horizontal probe. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid CQC.Cover.Vertical.Horizontal

def relative (d : Strip) (f : Frame) (i : I) : Bool :=
  let u := J.zVar i
  let a := line (square u) d.base d.gain
  let v := f.rhs u
  fits d i && decide (d.cost = 0 ∧ d.extra = 0) &&
    decide (0 < f.h.range.lo) && f.forced && certified a && certified v &&
    certified (f.h*a*v-square (f.head u))

set_option maxHeartbeats 600000 in
theorem relative_correct (d : Strip) : Correct (relative d) := by
  intro f i h w S x y e hi hu hz hy
  simp only [relative,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfit,⟨hc,he⟩⟩,hh⟩,hf⟩,ha⟩,hv⟩,hd⟩ := h
  have m := fits_ok hfit hi
  have ma : Minorant (x^2) (d.lower (x^2)) (S.Z^2*0) := by
    simpa only [Strip.upper,hc,he,val_zero,zero_mul,add_zero,mul_zero] using m
  have hw := e.inside
  have a := line_ok hw (square_ok hw hu) d.base d.gain
  have v := e.rhs hu
  have hs := e.positive hh
  have k := compare hw (square_ok hw (e.head hu)) ((e.h.mul hw a).mul hw v) hd
  apply Shape.far_scaled hs hz hy ma
  · exact mul_nonneg (mul_nonneg hs.le (sq_nonneg _)) (nn hw a ha)
  · rw [mul_zero,sub_zero]
    exact nn hw v hv
  rw [mul_zero,sub_zero,Shape.T,e.forced hf,zero_mul,sub_zero,mul_pow]
  exact (mul_le_mul_of_nonneg_left k (sq_nonneg _)).trans_eq (by unfold Strip.lower; ring)

end CQC.Cover.Vertical.Arithmetic
