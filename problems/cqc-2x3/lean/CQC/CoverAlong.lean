import CQC.CoverSurface

/-! Derivative of the height of a tangent at a fixed evaluation point. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

def segment (x a t : ℝ) := x + t*(a-x)

theorem segment_at (x a t : ℝ) : HasDerivAt (segment x a) (a-x) t := by
  simpa only [segment,one_mul] using
    (((hasDerivAt_id' t).mul_const (a-x)).const_add x)

theorem segment_inside {x z a b t : ℝ} (hd : x^2+z^2 < 1) (he : a^2+b^2 ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) :
    segment x a t ^ 2 + segment z b t ^ 2 < 1 := by
  unfold segment
  have h := sub_pos.mpr ht'
  linarith only [mul_lt_mul_of_pos_left hd h, mul_le_mul_of_nonneg_left he ht,
    mul_nonneg (mul_nonneg ht h.le) (add_nonneg (sq_nonneg (x-a)) (sq_nonneg (z-b)))]

theorem segment_range {x a t e : ℝ} (hx : 1/200 < x) (hx' : x ≤ 1) (ha : -1 ≤ a)
    (ht : 0 ≤ t) (he : t ≤ e) (he' : e ≤ 1/100000000) :
    x-2*e ≤ segment x a t ∧ (99/100)*x ≤ segment x a t := by
  unfold segment
  have h : 0 ≤ t*(a-x+2) :=
    mul_nonneg ht (by linarith only [hx',ha])
  constructor <;> linarith only [hx,he,he',h]

def affine (a b x z : ℝ) :=
  surface x z + slope (x^2+z^2) x*(a-x) + slope (x^2+z^2) z*(b-z)

theorem tangent_along {x z : ℝ → ℝ} {a b t c d : ℝ}
    (hx : HasDerivAt x c t) (hz : HasDerivAt z d t)
    (ha : a-x t = (1-t)*c) (hb : b-z t = (1-t)*d)
    (h1 : 0 < x t) (h2 : 0 < z t) (hd : x t^2+z t^2 < 1) :
    HasDerivAt (fun r => affine a b (x r) (z r))
      ((1-t)*form (x t) (z t) c d) t := by
  have hs : 0 < x t^2+z t^2 := by positivity
  have hr := (deriv_H hs hd).comp t ((hx.pow 2).add (hz.pow 2))
  have hu := (hx.mul hr).sub ((hasDeriv_A h1.le
    (by nlinarith only [hd,sq_nonneg (z t)])).comp t hx)
  have hv := (hz.mul hr).sub ((hasDeriv_A h2.le
    (by nlinarith only [hd,sq_nonneg (x t)])).comp t hz)
  have hvv := ((surface_along hx hz hs hd).add
    (hu.mul (hx.const_sub a))).add (hv.mul (hz.const_sub b))
  convert hvv using 1
  simp only [Function.comp_apply,ha,hb,form,slope,axisCost]
  norm_num
  ring

theorem tangent_segment {x z a b t : ℝ}
    (h1 : 0 < segment x a t) (h2 : 0 < segment z b t)
    (hd : segment x a t^2+segment z b t^2 < 1) :
    HasDerivAt (fun r => affine a b (segment x a r) (segment z b r))
      ((1-t)*form (segment x a t) (segment z b t) (a-x) (b-z)) t := by
  exact tangent_along (segment_at x a t) (segment_at z b t)
    (by unfold segment; ring) (by unfold segment;ring) h1 h2 hd

end CQC.Cover.Support
