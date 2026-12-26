import CQC.PlaneDelta
import CQC.PlaneHessian
import CQC.CoverMargin

/-! Quantitative margin along a short straight segment. The step size
and the lower bound for the curvature come from the same corner test. -/
noncomputable section
namespace CQC.Cover.Plane
open CQC.Hidden CQC.MomentLift

def line (x u t : ℝ) := x + t*(u-x)

structure Window (x z t m : ℝ) : Prop where
  small : 1/200 < x
  large : 1/200 < z
  step : 0 < t
  tiny : t ≤ 1/100000000
  slack : 2/100000000000000 ≤ t*m
  reaches : ∀ X Z : ℝ, x-2*t ≤ X → z-2*t ≤ Z → X^2+Z^2 < 1 →
    Geometry.positive X Z ∧ 1/2+m ≤ delta (X^2+Z^2)

theorem window_of_margin {a b x z : ℝ} (h : Margin.margin a b) (hx : a ≤ x) (hz : b ≤ z) :
    ∃ t m, Window x z t m := by
  obtain ⟨h1,h2,t,r,ht,ht',ha,hb,hd,hp,hr,hr',hA,he⟩ := h
  let s := (a-2*t)^2+(b-2*t)^2
  have hs : 0 < s := by unfold s; positivity
  let m := (1-r/A r)/s-1/2
  have hf : 1/2 + m ≤ delta s := by
    have hl := f_mono (sq_nonneg r) hr' hd
    rw [f,Real.sqrt_sq hr.le,H,if_neg hr.ne'] at hl
    have ha0 : 0 < A r := hA
    have hh : 1/f s ≤ r/A r := by
      have hle : A r / r ≤ f s := hl
      have hu := one_div_le_one_div_of_le (div_pos ha0 hr) hle
      rwa [one_div (A r/r),inv_div] at hu
    have e := div_le_div_of_nonneg_right (sub_le_sub_left hh 1) hs.le
    unfold m delta
    linarith only [e]
  refine ⟨t,m, h1.trans_le hx,(h1.trans h2).trans_le hz,ht,ht',he,?_⟩
  intro X Z hX hZ hD
  have a1 : a-2*t ≤ X := (sub_le_sub_right hx _).trans hX
  have b1 : b-2*t ≤ Z := (sub_le_sub_right hz _).trans hZ
  have hB := ha.trans hb
  have ho : s ≤ X^2+Z^2 := add_le_add
    (pow_le_pow_left₀ ha.le a1 2) (pow_le_pow_left₀ hB.le b1 2)
  exact ⟨supporting_region ha.le hB.le a1 b1 hD hp,
    hf.trans (delta_mono hs ho hD (delta_le_one hs hd))⟩

theorem segment_disk {x z u v t : ℝ} (h1 : x^2+z^2 < 1) (h2 : u^2+v^2 ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) : line x u t ^ 2 + line z v t ^ 2 < 1 := by
  have h := mul_nonneg (mul_nonneg ht (sub_pos.mpr ht').le)
    (add_nonneg (sq_nonneg (u-x)) (sq_nonneg (v-z)))
  unfold line
  linarith only [h,mul_lt_mul_of_pos_left h1 (sub_pos.mpr ht'),mul_le_mul_of_nonneg_left h2 ht]

theorem segment_lower {x u t r : ℝ} (hx : 1/200 < x) (hx' : x^2 ≤ 1) (hu : u^2 ≤ 1)
    (ht : 0 ≤ t) (hr : t ≤ r) (hr' : r ≤ 1/100000000) :
    x - 2*r ≤ line x u t ∧ 99/100*x ≤ line x u t ∧ 0 < line x u t := by
  have h : -2 ≤ u-x := by nlinarith [show u ≥ -1 by nlinarith,show x ≤ 1 by nlinarith]
  have hl : x - 2*r ≤ line x u t := by
    unfold line
    linarith only [hr,mul_le_mul_of_nonneg_left h ht]
  exact ⟨hl,by linarith only [hx,hr',hl],by linarith only [hx,hr',hl]⟩

theorem Window.along {x z u v t r m : ℝ} (h : Window x z r m)
    (hd : x^2+z^2 < 1) (hu : u^2+v^2 ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ r) :
    0 < line x u t ∧ 0 < line z v t ∧ line x u t ^ 2 + line z v t ^ 2 < 1 ∧
    Geometry.positive (line x u t) (line z v t) ∧
    1/2+m ≤ delta (line x u t ^ 2 + line z v t ^ 2) ∧
    (99/100)^2*mixed x z (u-x) (v-z) ≤ mixed (line x u t) (line z v t) (u-x) (v-z) := by
  have e := segment_disk hd hu ht (by linarith only [ht',h.tiny])
  obtain ⟨a,a',a0⟩ := segment_lower (u := u) h.small (by linarith only [hd,sq_nonneg z])
    (by linarith only [hu,sq_nonneg v]) ht ht' h.tiny
  obtain ⟨b,b',b0⟩ := segment_lower (u := v) h.large (by linarith only [hd,sq_nonneg x])
    (by linarith only [hu,sq_nonneg u]) ht ht' h.tiny
  obtain ⟨hs,hm⟩ := h.reaches _ _ a b e
  refine ⟨a0,b0,e,hs,hm,?_⟩
  have i := pow_le_pow_left₀ (by linarith only [h.small]) a' 2
  have j := pow_le_pow_left₀ (by linarith only [h.large]) b' 2
  unfold mixed
  linarith only [mul_le_mul_of_nonneg_right i (sq_nonneg (v-z)),
    mul_le_mul_of_nonneg_right j (sq_nonneg (u-x))]

end CQC.Cover.Plane
