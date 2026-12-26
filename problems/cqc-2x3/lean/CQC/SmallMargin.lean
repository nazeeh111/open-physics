import CQC.SmallCells
import CQC.SmallQuadratic

/-! Transfer the exact checks to the whole disk, then compare the
quadratic multiplier to the denominator of the supporting reciprocal. -/
noncomputable section
namespace CQC.Small

def risk (x z u v : ℝ) :=
  (74/100)*x*u + (145/1000)*z*v +
  ((74/100)^2/P u-1)*x^2 + (43/100-3/20)*z^2

theorem max_risk {x z u v : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1/5) (hz : 0 ≤ z)
    (hz1 : z ≤ 1/5) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    risk x z u v ≤ risk (1/5) (1/5) u v := by
  let a := (74/100:ℝ)^2/P u
  have hp : 0 < P u := lt_of_lt_of_le (by norm_num) (P_lower hu)
  have ha : 0 ≤ (74/100)*u + (a-1)*(1/5+x) := by
    rcases le_total u (11/20) with h|h
    · have he : 1 ≤ a := (one_le_div hp).mpr (P_half hu h)
      exact add_nonneg (by positivity)
        (mul_nonneg (sub_nonneg.mpr he) (by positivity))
    have he : 0 ≤ a := by unfold a; positivity
    linarith only [h,hx1,mul_nonneg he (show 0 ≤ 1/5+x by positivity)]
  have hb := mul_nonneg (sub_nonneg.mpr hx1) ha
  dsimp only [a] at hb
  unfold risk
  linarith only [hb,mul_le_mul_of_nonneg_right hz1 hv,pow_le_pow_left₀ hz hz1 2]

theorem cell_risk {u v : ℝ} (hu : 0 ≤ u) (hd : u^2+v^2 < 1) :
    risk (1/5) (1/5) u v < 3/20 := by
  let i := ⌊64*u⌋₊
  let p : ℝ := i/64
  let q : ℝ := (i+1)/64
  have hh : 0 ≤ 64*u := by positivity
  have hi : i < 64 := by
    apply (Nat.floor_lt hh).mpr
    norm_num
    nlinarith
  have hp : 0 ≤ p := by unfold p; positivity
  have ha : p ≤ u := by
    dsimp [p,i]
    linarith only [Nat.floor_le hh]
  have hb : u ≤ q := by
    dsimp [q,i]
    linarith only [Nat.lt_floor_add_one (64*u)]
  obtain ⟨hc,hq⟩ := cell hi
  change 0 < margin p q at hc
  change (145/1000/5)^2*(1-p^2) < (margin p q)^2 at hq
  have hx : (145/1000/5*v)^2 < (margin p q)^2 := by
    linarith only [hd,hq,pow_le_pow_left₀ hp ha 2]
  have he : 145/1000/5*v < margin p q := by nlinarith only [hx,hc]
  have hP := div_le_div_of_nonneg_left (sq_nonneg (74/100:ℝ))
    (lt_of_lt_of_le (by norm_num) (P_lower hp)) (P_mono hp ha)
  unfold margin at he
  change (74/100:ℝ)^2/poly u 10 ≤ (74/100)^2/poly p 10 at hP
  unfold risk P
  linarith only [hb,he,hP]

theorem strict_margin {x z m n C u v M : ℝ}
    (h : Estimates (P u) x z m n C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : u^2+v^2 < 1) (hm : 3/20+(x^2+3/20*z^2)/3 ≤ M) :
    multiplier (P u) x z < M-(m*(u-x)+n*(v-z)) := by
  have he := (max_risk h.x0 h.x1 h.z0 h.z1 hu hv).trans_lt (cell_risk hu hd)
  unfold risk at he
  unfold multiplier
  rw [show (74/100:ℝ)^2*x^2/P u = (74/100)^2/P u*x^2 by ring]
  linarith only [he,hm,mul_le_mul_of_nonneg_right h.loX h.x0,
    mul_le_mul_of_nonneg_right h.hiX hu,mul_le_mul_of_nonneg_right h.loZ h.z0,
    mul_le_mul_of_nonneg_right h.hiZ hv]

end CQC.Small
