import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Numerical implications of the near-equality estimates, with all
constants rational. The coefficient lists are evaluated outside Lean. -/
namespace Q733.ShellMargins
noncomputable section
set_option maxHeartbeats 1600000

def δ : ℝ := 1/10^9
def h : ℝ := 32/10^6

theorem tolerances :
    δ < h^2 ∧ 129*δ < (12*h)^2 ∧ 5/4*129*δ < (13*h)^2 ∧
    7/4*129*δ < (16*h)^2 := by
  norm_num [δ,h]

theorem mass_identities (w a b c d q u : ℝ)
    (total : w+a+b+c+d+q+u=1)
    (mean : w+2*a+3*b+4*c+5*d+6*q+7*u=7/2)
    (pairs : 2*a+6*b+12*c+20*d+30*q+42*u=21/2) :
    c=12*q+8*u+3*(a-3*q)+8*w-1 ∧
    d=3/4-6*q-6*u-(a-3*q)-3*w ∧
    c+2*d+4*u=1/2+(a-3*q)+2*w := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem mass_error (s m q w d u : ℝ)
    (hs : 0 ≤ s ∧ s ≤ 1) (hm : 0 ≤ m) (hq : q ≤ 1)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (five : d=3/4-6*q-6*u-(s^2-3*q)-3*w)
    (change : |s-m| ≤ 13*h) (gram : |m^2-3*q| ≤ 903*δ*q) :
    |s^2-3*q| ≤ 20*h ∧ q < 126/1000 ∧ s^2 < 38/100 := by
  obtain ⟨s0,sc⟩ := hs
  obtain ⟨sd,ds⟩ := abs_le.mp change
  obtain ⟨md,dm⟩ := abs_le.mp gram
  have hq' : 903*δ*q ≤ 903*δ :=
    mul_le_of_le_one_right (by norm_num [δ]) hq
  have dist : |s^2-3*q| ≤ 13*h*(s+m)+903*δ*q := by
    have a := mul_le_mul_of_nonneg_right sd (add_nonneg s0 hm)
    have b := mul_le_mul_of_nonneg_right ds (add_nonneg s0 hm)
    apply abs_le.mpr
    constructor <;> linarith only [a,b,md,dm]
  have coarse : |s^2-3*q| ≤ 27*h := by
    unfold δ h at *
    linarith only [dist,hq',sc,sd]
  have qcap : q < 126/1000 := by
    have low := (abs_le.mp coarse).1
    unfold h at low
    linarith only [low,five,hd,hu,hw]
  have mcap : m < 616/1000 := by
    by_contra! bad
    have p := pow_le_pow_left₀ (by norm_num) bad 2
    unfold δ at dm hq'
    linarith only [p,dm,hq',qcap]
  have fine : |s^2-3*q| ≤ 20*h := by
    simp only [h, δ] at dist hq' ds ⊢
    linarith only [dist,hq',ds,mcap]
  have high := (abs_le.mp fine).2
  unfold h at high
  exact ⟨fine,qcap,by linarith only [qcap,high]⟩

theorem layer_caps (w c d e u : ℝ)
    (hw : w ≤ 9*h^2) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (he : e ≤ 20*h) (relation : c+2*d+4*u=1/2+e+2*w) :
    c < 501/1000 ∧ d < 251/1000 := by
  unfold h at *
  constructor <;> linarith

theorem opposite (s t : ℝ) (frame : 8*s+2*t ≤ 1)
    (lower : 2 ≤ 12*t+8*s+120*h+144*h^2) :
    s < 101/1000 := by
  unfold h at lower
  linarith

theorem six (w c q e u : ℝ)
    (hc : 0 ≤ c) (hw : w ≤ 9*h^2) (hu : u ≤ 101/1000)
    (he : e ≤ 20*h) (rel : c=12*q+8*u+3*e+8*w-1) :
    1/64 < q ∧ (21/100)^2 < (3-903*δ)*q := by
  unfold h at hw he
  unfold δ
  constructor <;> linarith

theorem five (d d' : ℝ) (tr : 254/1000 < d+d') (cap : d' < 251/1000) :
    3/1000 < d := by linarith

theorem weighted_margin (c q a b : ℝ) (identity : 2^90*c ≤ q+a+b)
    (hq : 10^6*q < -283863*2^90)
    (ha : 10^6*a < 26920*2^90) (hb : 10^6*b < 2338*2^90) :
    c < -254/1000 := by linarith

theorem positive_side (x : ℝ)
    (estimate : 4 - 3612*δ - (110*h/(21/100))^2 ≤ 2*x) :
    199/100 < x := by unfold δ h at estimate; linarith

theorem negative_side (x : ℝ)
    (estimate : x ≤ -2 + 258*δ + 42*(15*h)^2/(3/1000)) :
    x < -(199/100) := by unfold δ h at estimate; linarith

theorem fourth_margin (v n r u a : ℝ)
    (eq : -v = -n + r + u + a) (scale : n ≤ 61*(1000001/10^6))
    (error : |r| ≤ (1000001/10^6)/200)
    (identities : |u| ≤ 1200000*1032*δ*(1000001/10^6))
    (squares : 0 ≤ a) :
    v < 125/2 := by
  have low := (abs_le.mp error).1
  have eps := (abs_le.mp identities).1
  unfold δ at eps
  linarith only [eq,scale,low,eps,squares]

theorem integers :
    200*(2563162127246772345717:ℤ) < 2^79 ∧
    2401*(15344140465176001380352:ℤ) < 61*2^79 := by
  decide +kernel

end
end Q733.ShellMargins
