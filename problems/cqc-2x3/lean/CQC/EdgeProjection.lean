import CQC.EdgeOuter
import CQC.EdgeRates

/-! Elementary projection estimates for points outside the high triangle. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

def Tall (x z : ℝ) := 1999/2000 ≤ x ∧ x^2+z^2 < 1

variable {x z u v j w : ℝ}

theorem Tall.near (p : Tall x z) : Near (x^2) (z^2) :=
  ⟨by nlinarith only [p.1],sq_nonneg _,p.2⟩

theorem Tall.abs_bound (p : Tall x z) : |z| ≤ 32/1000 := by
  rw [abs_le]
  constructor <;> nlinarith only [p.1,p.2]

theorem Tall.lt (p : Tall x z) : x < 1 := by nlinarith only [p.2,sq_nonneg z]

/-- Eliminating the transverse coordinate uses only squared comparisons. -/
theorem transverse {X M : ℝ} (hx : 0 < X) (hz : |z| ≤ X) (hw : 0 ≤ w)
    (hm : 0 ≤ M) (ht : 2*X^2 ≤ M^2*w) (hm' : M ≤ 1)
    (hv : v^2 ≤ 2*w) : z*v-z^2 ≤ M*w-X^2 ∧ 0 ≤ M*w-X^2 := by
  have hm1 : 2*X^2 ≤ M*w := by
    linarith only [ht,mul_nonneg (mul_nonneg hm hw) (sub_nonneg.mpr hm')]
  have he : X*|v| ≤ M*w := by
    apply le_of_sq_le_sq _ (mul_nonneg hm hw)
    rw [mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg X),
      mul_le_mul_of_nonneg_right ht hw]
  have ht' : 0 ≤ M*w-X*(X+|z|) := by
    linarith only [hm1,mul_le_mul_of_nonneg_left hz hx.le]
  have hv' := mul_le_mul_of_nonneg_left he (abs_nonneg z)
  have hh := mul_nonneg (sub_nonneg.mpr hz) ht'
  have h1 : X*(z*v) ≤ X*(|z| *|v|) := by
    rw [← abs_mul];exact mul_le_mul_of_nonneg_left (le_abs_self _) hx.le
  refine ⟨le_of_mul_le_mul_left ?_ hx,by linarith only [hm1,sq_nonneg X]⟩
  have e : X*z^2 = X*|z|^2 := by rw [sq_abs]
  linarith only [h1,hv',hh,e]

theorem geometry (p : Tall x z) (h : u^2+v^2 < 1) (hw : 1/100 ≤ 1-u)
    (hj0 : 54/100 ≤ j) (hj : j ≤ 8/10) (hm : 2*(32/1000)^2 ≤ (1999/2000-j)^2*(1-u)) :
    let L := leftSlope (x^2) (z^2)
    let N := rightSlope (x^2) (z^2)
    L*(j*(1-u)) ≤ L*(x*(x-u)) + N*(z*(z-v)) := by
  dsimp only
  have hv : v^2 ≤ 2*(1-u) := by linarith only [h,sq_nonneg (u-1)]
  obtain ⟨e,f⟩ := transverse (by norm_num) p.abs_bound (by linarith only [hw])
    (by linarith only [hj]) hm (by linarith) hv
  have he : 1999/2000*(1-u)-1/2000 ≤ x*(x-u) := by
    have h1 : x*(1-x) ≤ 1/2000 := by
      linarith only [mul_le_of_le_one_left (sub_nonneg.mpr p.lt.le) p.lt.le,p.1]
    linarith only [h1,mul_nonneg (sub_nonneg.mpr p.1) (show 0 ≤ 1-u by linarith only [hw])]
  obtain ⟨hl,hn,hb,_⟩ := p.near.slopes
  have hL := hn.trans hb
  have h2 := mul_le_mul_of_nonneg_right hb f
  have h3 := mul_le_mul_of_nonneg_left e hn
  linarith only [h2,h3,mul_le_mul_of_nonneg_left he hL,hL]

theorem window_bound (p : Tall x z) (hw : 1/100 ≤ w) (hj : 54/100 ≤ j) :
    26/100+110*j*w ≤ reciprocal (x^2) (z^2) +
      2*leftSlope (x^2) (z^2)*(j*w) := by
  have hp := mul_le_mul hj hw (by norm_num : (0:ℝ) ≤ 1/100) (by linarith only [hj])
  have h0 : 0 ≤ j*w := by linarith only [hp]
  rcases le_total (1/2000) (1-x^2) with d|d
  · linarith only [low_width p.near d,mul_le_mul_of_nonneg_right p.near.slopes.1 h0]
  have hl := p.near.slopes.2.2.2 d
  have e := reciprocal_nonnegative (sq_nonneg x) (sq_nonneg z) p.2
  linarith only [e,hp,mul_le_mul_of_nonneg_right hl h0]

end CQC.Cover.Edge
