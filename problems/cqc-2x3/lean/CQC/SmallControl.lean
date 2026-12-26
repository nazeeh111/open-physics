import CQC.SmallIntegrals
import CQC.SmallBounds
import CQC.SmallQuadratic

/-! Uniform quantitative control of the affine support slopes on
the square, obtained by averaging their pointwise bounds. -/
noncomputable section
namespace CQC.Small
open CQC.Hidden Kernel

variable {x z u : ℝ}

theorem lower_base (hx : 0 ≤ x) (hz : 0 ≤ z) (hd : x^2+z^2 < 1) :
    3/20+(x^2+3/20*z^2)/3 ≤ M (17/20) x z := by
  have h := ((mean_const (3/20)).add (mean_one.times (x^2+3/20*z^2))).mono
    (mean_net hd) (fun _ hs => net_lower hs hx hz hd)
  linarith only [h]

theorem estimates (hx : 0 ≤ x) (hz : 0 ≤ z) (hx1 : x ≤ 1/5) (hz1 : z ≤ 1/5)
    (hu : 0 ≤ u) : Estimates (P u) x z (m x z) (n x z) (cross x z) := by
  have ax : x^2 ≤ 1/25 := by linarith only [pow_le_pow_left₀ hx hx1 2]
  have az : z^2 ≤ 1/25 := by linarith only [pow_le_pow_left₀ hz hz1 2]
  have h0 : x^2+z^2 ≤ 2/25 := by linarith only [ax,az]
  have hd : x^2+z^2 < 1 := by linarith
  have ma := ((mean_one.scale 2).scale x).mono (mean_m hd)
    (fun _ hs => (slope_u hs hx ax az).1)
  have mb := (mean_m hd).mono ((((mean_one.scale 2).add
    (mean_two.scale (4*(2/25)))).add (mean_three.scale (7*(2/25)^2))).scale x)
    (fun _ hs => (slope_u hs hx ax az).2)
  have na := ((mean_one.scale (3/10)).scale z).mono (mean_n hd)
    (fun _ hs => (slope_v hs hz ax az).1)
  have nb := (mean_n hd).mono ((((mean_one.scale (3/10)).add
    (mean_two.scale (4*(23/500)))).add (mean_three.scale (7*(2/25)^2))).scale z)
    (fun _ hs => (slope_v hs hz ax az).2)
  have ca := (mean_cross hd).mono (mean_two.scale (21/10*x))
    (fun _ hs => mixed_rate hs hx hz1 h0)
  have cb := (mean_cross hd).mono (mean_two.scale (21/10*z))
    (fun _ hs => mixed_rate' hs hz hx1 h0)
  refine ⟨P_lower hu,hx,hz,hx1,hz1,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [ma]
  · linarith only [mb,hx]
  · linarith only [na]
  · linarith only [nb,hz]
  · exact (mean_const 0).mono (mean_cross hd) (fun _ hs => mixed_nonnegative hs hx hz hd)
  · linarith only [ca]
  · linarith only [cb]

end CQC.Small
