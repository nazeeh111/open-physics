import CQC.Radial
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Entropy comparison for the binary phase argument, including
coincident states and a pure endpoint. Use natural logarithms. -/

noncomputable section
namespace CQC.Phase
open Set

def radial (r : ℝ) : ℝ :=
  ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2

theorem radial_quadratic {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ 1) :
    (t^2-r^2)/2 ≤ radial t - radial r := by
  have h : MonotoneOn (fun x => radial x - x^2/2) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => A x - x) (convex_Icc _ _)
    · have hp : Continuous (fun t : ℝ => (1+t)*Real.log (1+t)) :=
        Real.continuous_mul_log.comp (continuous_const.add continuous_id')
      have hm : Continuous (fun t : ℝ => (1-t)*Real.log (1-t)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
      exact (((hp.add hm).div_const 2).sub ((continuous_id'.pow 2).div_const 2)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have i := hasDerivAt_id' x
      have hp := (Real.hasDerivAt_mul_log (show 1+x ≠ 0 by linarith [hx.1])).comp x
        (i.const_add 1)
      have hm := (Real.hasDerivAt_mul_log (show 1-x ≠ 0 by linarith [hx.2])).comp x
        (i.const_sub 1)
      have he : HasDerivAt (fun s => radial s - s^2/2) (A x - x) x := by
        convert (((hp.add hm).div_const 2).sub ((i.pow 2).div_const 2)) using 1
        unfold A
        ring
      exact he.hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact sub_nonneg.mpr (A_gt hx.1 hx.2).le
  linarith only [h ⟨hr,hrt.trans ht⟩ ⟨hr.trans hrt,ht⟩ hrt]

/-- Four times the sum of squared minors containing either scalar
coordinate i and the transverse pair. The arguments a,b are the
corresponding coordinates, l,m the transverse lengths. -/
def wedge (a b l m s : ℝ) : ℝ :=
  a^2*m^2+b^2*l^2-2*a*b*l*m*s+l^2*m^2*(1-s^2)

theorem wedge_increase {a b l m s A₀ B₀ : ℝ}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hs : s ≤ 1) (hab : a*b+l*m ≤ 2*A₀*B₀) :
    wedge a b l m s - wedge a b l m 1 ≤ 4*A₀*B₀*l*m*(1-s) := by
  have ht := sub_nonneg.mpr hs
  unfold wedge
  linarith only [mul_le_mul_of_nonneg_right hab (mul_nonneg (mul_nonneg hl hm) ht),
    sq_nonneg (l*m*(1-s))]

theorem phase_loss {a b l m s A₀ B₀ r t p q L : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hA : 0 ≤ A₀) (hB : 0 ≤ B₀) (hs : s ≤ 1) (hab : a*b+l*m ≤ 2*A₀*B₀)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsq : t^2-r^2 = 8*p*q*A₀*B₀*l*m*(1-s))
    (hL : p*q*wedge a b l m 1 ≤ L) :
    p*q*wedge a b l m s ≤ L + (radial t - radial r) := by
  have h : r ≤ t := by
    have h1 := sub_nonneg.mpr hs
    have h2 : 0 ≤ t^2-r^2 := hsq.symm ▸ (by positivity : 0 ≤ 8*p*q*A₀*B₀*l*m*(1-s))
    nlinarith
  have he := radial_quadratic hr h ht'
  rw [hsq] at he
  linarith only [he,hL,mul_le_mul_of_nonneg_left
    (wedge_increase hl hm hs hab) (mul_nonneg hp hq)]

end CQC.Phase
