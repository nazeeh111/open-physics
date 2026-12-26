import CQC.PlaneHessian

/-! A rational lower bound for the fixed-coordinate Hessian test.
We keep the first fourteen terms of atanh, then divide the first
eleven coefficients of the test polynomial by (s-72/125)^2. The
remaining terms are written by their partial sums starting at degree
eleven. The identities below are checked as polynomial identities. -/
noncomputable section
namespace CQC.Cover.Plane.Fixed
open CQC.Hidden CQC.MomentLift

def kappa : ℝ := 107/500
def factor (s : ℝ) := 2*(1+kappa^2*(1-s)^2)
def numerator (s : ℝ) := (1-kappa*(1-s))^2

def series (s : ℝ) :=
    (1/3) +
    (1/5)*s^1 +
    (1/7)*s^2 +
    (1/9)*s^3 +
    (1/11)*s^4 +
    (1/13)*s^5 +
    (1/15)*s^6 +
    (1/17)*s^7 +
    (1/19)*s^8 +
    (1/21)*s^9 +
    (1/23)*s^10 +
    (1/25)*s^11 +
    (1/27)*s^12

def quadraticPart (s : ℝ) :=
    (9920414555525162951577177773/41554285213351249694824218750) +
    (20763235123591393462833773/76715603470802307128906250)*s^1 +
    (2026224234259816995206843/7978422760963439941406250)*s^2 +
    (856188026483859628781/3754551887512207031250)*s^3 +
    (20239434057885977251/102123811340332031250)*s^4 +
    (224088123286896059/1361650817871093750)*s^5 +
    (17858436778277/141470214843750)*s^6 +
    (50498065241/609410156250)*s^7 +
    (181447939/4875281250)*s^8

def endPart (s : ℝ) :=
    (249286337/7169531250) +
    (310518692/4608984375)*s^1 +
    (318607171/12290625000)*s^2 +
    (44316103/2949750000)*s^3

theorem certificate (s : ℝ) :
    (factor s - s*numerator s)*series s - numerator s =
    1013774009973820501604125195019/5194285651668906211853027343750000 + 169315930774936029722511157/1187265291810035705566406250000*s + (s-72/125)^2*quadraticPart s +
      s^11*(1-s)*endPart s + 3931289/294975000*s^15 := by
  unfold factor numerator kappa series quadraticPart endPart
  ring

theorem polynomial {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    0 ≤ (factor s - s*numerator s)*series s - numerator s := by
  rw [certificate]
  have h := sub_nonneg.mpr hu
  have hp : 0 ≤ quadraticPart s := by unfold quadraticPart; positivity
  have hq : 0 ≤ endPart s := by unfold endPart; positivity
  positivity

theorem truncation (x : ℝ) :
    Log.partialSum x 0 14 = x*(1+x^2*series (x^2)) := by
  norm_num [Log.partialSum,series]
  ring

theorem f_lower {s : ℝ} (hs : 0 < s) (hu : s < 1) : 1+s*series s ≤ f s := by
  have hr := Real.sqrt_pos.mpr hs
  have hr' : Real.sqrt s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hu)
  have h := (Log.partial_bounds hr.le hr' 14).1
  rw [truncation,Real.sq_sqrt hs.le] at h
  rw [f,H,if_neg hr.ne',le_div_iff₀ hr,mul_comm]
  exact h

theorem threshold {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    numerator s ≤ factor s * delta s := by
  have hf := f_positive hs.le hu
  have hm : 0 ≤ factor s - s*numerator s := by
    have hn : numerator s ≤ 1 := by
      have h : 0 ≤ 1-kappa*(1-s) := by unfold kappa; linarith
      have h1 : 1-kappa*(1-s) ≤ 1 := by unfold kappa; linarith
      unfold numerator
      nlinarith only [h,h1]
    have h2 : 2 ≤ factor s := by unfold factor; nlinarith [sq_nonneg (kappa*(1-s))]
    linarith only [h2,mul_le_of_le_one_right hs.le hn,hu]
  have hl : factor s ≤ (factor s - s*numerator s)*f s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (f_lower hs hu) hm)
    linarith only [mul_nonneg hs.le (polynomial hs.le hu.le)]
  rw [delta,← mul_div_assoc,le_div_iff₀ hs]
  apply le_of_mul_le_mul_right _ hf
  rw [mul_assoc (factor s),sub_mul,div_mul_cancel₀ _ hf.ne']
  linarith only [hl]

end CQC.Cover.Plane.Fixed
