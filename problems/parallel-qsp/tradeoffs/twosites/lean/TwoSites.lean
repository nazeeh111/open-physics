import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Cost
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact two-site costs in parallel quantum signal processing

For positive multiplicities r and s, the number of rows k and the
common cap q are arbitrary subject to r+s ≤ kq.

The tuning equation, the simultaneous extremal construction and the
integer objective come from the treatment of two root types in
N. Abdul-Hadi, Direct factorization costs in parallel quantum signal
processing. The normalized-distance argument extends the special
cases from PQSP.Six. This file includes the strict finite correction,
the complete cost spectrum of the real witness, the integer recursion,
a monotonicity proof and the full-cap envelope over all multiplicities.

The statements about W and real-point identities use the same
Tradeoffs and PQSP definitions as the companion formalization.
The cost refers to exact factorization, with a separate relative-error
statement. It is not a lower bound for general quantum algorithms.
-/

noncomputable section
namespace ExactPair

/-! ## The scalar equation and two contacts -/
section TuningEquation
open Finset

variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}

def frac (r s : ℕ) : ℝ := (r:ℝ) / (r+s)

def A (a t : ℝ) : ℝ := (1+a)*t-a
def B (b t : ℝ) : ℝ := 1-(1+b)*t

def anchor (a b θ : ℝ) := (a+θ*(1-a*b)/(1+b))/(1+a)
def topA (a b θ : ℝ) := θ*(1-a*b)/(1+b)
def topB (a b θ : ℝ) := (1-θ)*(1-a*b)/(1+a)

theorem frac_mem (hr : 0<r) (hs : 0<s) : frac r s ∈ Set.Ioo (0:ℝ) 1 := by
  unfold frac
  constructor
  · positivity
  apply (div_lt_one (by positivity)).mpr
  linarith only [show (0:ℝ)<s by positivity]

theorem frac_def (hr : 0<r) (s : ℕ) :
    ((r:ℝ)+s) * frac r s = r ∧ ((r:ℝ)+s) * (1-frac r s) = s := by
  have h : (0:ℝ)<r+s := by positivity
  have e : ((r:ℝ)+s) * frac r s = r := mul_div_cancel₀ _ h.ne'
  exact ⟨e,by linarith only [e]⟩

theorem frac_half (hr : 0<r) (hs : r≤s) : frac r s ≤ 1/2 := by
  have he : (r:ℝ) ≤ s := by exact_mod_cast hs
  exact (div_le_iff₀ (by positivity : (0:ℝ)<r+s)).mpr (by linarith)

def rhs (r s : ℕ) (z : ℝ) :=
  (topA (z^s) (z^r) (frac r s))^r * (topB (z^s) (z^r) (frac r s))^s

structure Shape (r s : ℕ) (z : ℝ) : Prop where
  hr : 0<r
  hs : 0<s
  hz : 0<z
  h1 : z<1
  eq : z^(r*s)= rhs r s z

theorem shape_exists (hr : 0<r) (hs : 0<s) : ∃ z, Shape r s z := by
  let f := fun z : ℝ => z^(r*s) - rhs r s z
  have cf : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    intro x hx
    have h0 := hx.1
    have h : ContinuousAt f x := by
      unfold f rhs topA topB
      fun_prop (disch := positivity)
    exact h.continuousWithinAt
  have h0 : f 0 < 0 := by
    have hf := frac_mem hr hs
    have hp := hf.1
    have hn := sub_pos.mpr hf.2
    simp only [f,rhs,topA,topB,zero_pow hr.ne',zero_pow hs.ne',
      zero_pow (Nat.mul_pos hr hs).ne',mul_zero,sub_zero,add_zero,mul_one,div_one]
    exact sub_neg.mpr (by positivity)
  have h1 : 0 < f 1 := by
    simp [f,rhs,topA,topB,zero_pow hr.ne',zero_pow hs.ne']
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) cf
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h0.le,h1.le⟩)
  have hp : 0<z := lt_of_le_of_ne hz.1 fun hu => h0.ne (hu.symm ▸ e)
  have hn : z<1 := lt_of_le_of_ne hz.2 fun hu => h1.ne' (hu ▸ e)
  exact ⟨z,hr,hs,hp,hn,sub_eq_zero.mp e⟩

theorem small_pow (hz : 0<z) (h1 : z<1) (hr : 0<r) :
    z^r ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by positivity,pow_lt_one₀ hz.le h1 hr.ne'⟩

theorem powers (hs : Shape r s z) :
    z^s ∈ Set.Ioo (0:ℝ) 1 ∧ z^r ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨small_pow hs.hz hs.h1 hs.hs,small_pow hs.hz hs.h1 hs.hr⟩

theorem product_lt_one (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    a*b<1 := (mul_le_of_le_one_right ha.1.le hb.2.le).trans_lt ha.2

theorem top_pos (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (ht : θ ∈ Set.Ioo (0:ℝ) 1) :
    0 < topA a b θ ∧ 0 < topB a b θ := by
  have ha' := ha.1
  have hb' := hb.1
  have hp := sub_pos.mpr (product_lt_one ha hb)
  have ht' := ht.1
  have ht'' := sub_pos.mpr ht.2
  unfold topA topB
  constructor <;> positivity

theorem anchor_eval (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) :
    A a (anchor a b θ) = topA a b θ ∧ B b (anchor a b θ) = topB a b θ := by
  have ha' := ha.1
  have hb' := hb.1
  unfold A B anchor topA topB
  constructor <;> field_simp <;> ring

theorem anchor_mem (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (ht : θ ∈ Set.Ioo (0:ℝ) 1) :
    anchor a b θ ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨pa,pb⟩ := top_pos ha hb ht
  obtain ⟨ea,eb⟩ := anchor_eval ha hb θ
  rw [←ea,A] at pa
  rw [←eb,B] at pb
  constructor
  · by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.1.le h.le,ha.1]
  by_contra! h
  nlinarith [mul_pos hb.1 (zero_lt_one.trans h)]

theorem abs_A (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |A a x| ≤ 1 := by
  unfold A
  apply abs_le.mpr
  constructor <;> nlinarith [ha.1,ha.2,hx.1,hx.2]

theorem abs_B (hb : b ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |B b x| ≤ 1 := by
  unfold B
  apply abs_le.mpr
  constructor <;> nlinarith [hb.1,hb.2,hx.1,hx.2]

end TuningEquation

/-! ## The uniform leading constant and interval profile -/
section UniformConstant
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}


/-! The two scalar inequalities for the sharp uniform constant. -/

theorem log_quotient (hx : 0≤x) (hy : x<1) :
    2*x ≤ Real.log (1+x)-Real.log (1-x) := by
  have h0 := sub_pos.mpr hy
  have hv := Real.le_log_one_add_of_nonneg (show 0 ≤ 2*x/(1-x) by positivity)
  have he : 1+2*x/(1-x)=(1+x)/(1-x) := by field_simp;ring
  have hr : 2*(2*x/(1-x))/(2*x/(1-x)+2) = 2*x := by field_simp;ring
  rw [he,Real.log_div (by positivity) h0.ne',hr] at hv
  exact hv

theorem entropy_estimate (hx : 0<x) (hy : x≤1/2) :
    (1-x)*Real.log (1-x) ≤ -x+(2/3)*x^2 := by
  have h0 : 0<1-x := by linarith
  have h1 : 0<2-x := by linarith
  have hg := Real.le_log_one_add_of_nonneg (show 0 ≤ x/(1-x) by positivity)
  have e1 : 1+x/(1-x)=(1-x)⁻¹ := by field_simp
  have e2 : 2*(x/(1-x))/(x/(1-x)+2) = 2*x/(2-x) := by field_simp;ring
  rw [e1,Real.log_inv,e2] at hg
  have e3 : 2*x ≤ -Real.log (1-x)*(2-x) := (div_le_iff₀ h1).mp hg
  apply le_of_mul_le_mul_right _ h1
  linarith only [mul_le_mul_of_nonneg_left e3 h0.le,
    mul_le_mul_of_nonneg_left hy (sq_nonneg x)]

theorem log2_lo : (2:ℝ)/3 ≤ Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
  norm_num at h
  exact h

theorem log2_hi : Real.log 2 ≤ 5/6 := by
  have hg := Real.log_le_sub_one_of_pos (show (0:ℝ)<4/3 by norm_num)
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<3/2 by norm_num)
  have he : (4/3:ℝ)*(3/2)=2 := by norm_num
  have ha := Real.log_mul (show (4/3:ℝ)≠0 by norm_num) (show (3/2:ℝ)≠0 by norm_num)
  rw [he] at ha
  linarith only [hg,hh,ha]

theorem log_half (hb : 0<b) :
    Real.log 2 + Real.log b - Real.log (1+b) ≤ Real.log b / 2 := by
  have h : 0 < 1+b := by positivity
  have e : (2:ℝ)^2*b ≤ (1+b)^2 := by nlinarith only [sq_nonneg (1-b)]
  have h' := Real.log_le_log (show (0:ℝ)<2^2*b by positivity) e
  rw [Real.log_mul (by positivity) hb.ne',Real.log_pow,Real.log_pow] at h'
  norm_num at h'
  linarith

theorem shape_log (h : Shape r s z) :
    frac r s * Real.log (2*z^(r+s)/frac r s) =
      frac r s * (Real.log 2+Real.log (z^r)-Real.log (1+z^r)) +
      (1-frac r s)*Real.log (1-frac r s) + Real.log (1-z^(r+s)) -
      (1-frac r s)*Real.log (1+z^s) := by
  let θ := frac r s
  let y := z^(r+s)
  have h0 := h.hz
  have hr := h.hr
  have hs := h.hs
  have hp := powers h
  have hf := frac_mem hr hs
  have hθ : 0<θ := hf.1
  have hθ' : 0<1-θ := sub_pos.mpr hf.2
  have hy : 0<y := by unfold y;positivity
  have hy' : 0<1-y := sub_pos.mpr (small_pow h0 h.h1 (show 0<r+s by omega)).2
  have eq : z^s*z^r = y := by unfold y;rw [pow_add,mul_comm]
  have e : (z^s)^r = (θ*(1-y)/(1+z^r))^r * ((1-θ)*(1-y)/(1+z^s))^s := by
    rw [←pow_mul,Nat.mul_comm s r,h.eq,rhs,topA,topB,eq]
  have ee := congrArg Real.log e
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow (z^s),Real.log_pow (_/_),Real.log_pow (_/_),
    Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_mul hθ.ne' hy'.ne',Real.log_mul hθ'.ne' hy'.ne'] at ee
  have htotal : (0:ℝ)<r+s := by positivity
  have hl : θ*Real.log (z^s) =
      θ*(Real.log θ + Real.log (1-y)-Real.log (1+z^r)) +
      (1-θ)*(Real.log (1-θ)+Real.log (1-y)-Real.log (1+z^s)) := by
    apply mul_left_cancel₀ htotal.ne'
    have ht := frac_def hr s
    change ((r:ℝ)+s)*θ=r ∧ ((r:ℝ)+s)*(1-θ)=s at ht
    rw [mul_add _ (_ * _),←mul_assoc,←mul_assoc,←mul_assoc,ht.1,ht.2]
    exact ee
  have ey := Real.log_mul hp.1.1.ne' hp.2.1.ne'
  rw [eq] at ey
  rw [Real.log_div (by positivity) hθ.ne',Real.log_mul (by positivity) hy.ne']
  change θ*(Real.log 2+Real.log y-Real.log θ) =
    θ*(Real.log 2+Real.log (z^r)-Real.log (1+z^r))+
    (1-θ)*Real.log (1-θ)+Real.log (1-y)-(1-θ)*Real.log (1+z^s)
  rw [ey]
  linarith only [hl]

theorem averaged_tuning (h : Shape r s z) (hs : r≤s) :
    frac r s * Real.log (2*z^(r+s)/frac r s) + 2*z^(r+s) ≤
    frac r s*(Real.log (z^r)/2) - frac r s + (2/3)*(frac r s)^2 + frac r s*z^(r+s) := by
  let θ := frac r s
  let y := z^(r+s)
  have hf := frac_mem h.hr h.hs
  have hz := h.hz
  have hp := powers h
  have hy : 0<y := by unfold y;positivity
  have hy' : y<1 := (small_pow hz h.h1 (Nat.add_pos_left h.hr _)).2
  have low : y ≤ z^s := pow_le_pow_of_le_one hz.le h.h1.le (by omega)
  have hm := Real.log_le_log (show 0<1+y by positivity) (add_le_add (le_refl 1) low)
  rw [shape_log h]
  change θ*(Real.log 2+Real.log (z^r)-Real.log (1+z^r))+
    (1-θ)*Real.log (1-θ)+Real.log (1-y)-(1-θ)*Real.log (1+z^s) + 2*y ≤
    θ*(Real.log (z^r)/2)-θ+(2/3)*θ^2+θ*y
  have hθ : 0<θ := hf.1
  have h1 : 0<1-θ := sub_pos.mpr hf.2
  linarith only [log_quotient hy.le hy',
    entropy_estimate hθ (frac_half h.hr hs),
    mul_le_mul_of_nonneg_left hm h1.le,
    mul_le_mul_of_nonneg_left (log_half hp.2.1) hθ.le,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0<1+y by positivity)) hθ.le]

theorem crude_tuning (h : Shape r s z) (hs : r≤s) :
    z^(r+s) < frac r s / 4 := by
  let θ := frac r s
  let y := z^(r+s)
  have ht : 0<θ := (frac_mem h.hr h.hs).1
  have hh : θ≤1/2 := frac_half h.hr hs
  have hl := Real.log_nonpos (powers h).2.1.le (powers h).2.2.le
  have e := averaged_tuning h hs
  change θ * Real.log (2*y/θ) + 2*y ≤ θ*(Real.log (z^r)/2) -θ + (2/3)*θ^2 + θ*y at e
  change y<θ/4
  by_contra! hy
  have hratio : 2⁻¹ ≤ 2*y/θ := (le_div_iff₀ ht).mpr (by linarith)
  have hm := Real.log_le_log (by norm_num) hratio
  rw [Real.log_inv] at hm
  have hq : -(5/6:ℝ) ≤ Real.log (2*y/θ) := by linarith only [hm,log2_hi]
  have hy0 : 0 < y := by linarith
  linarith only [e,mul_le_mul_of_nonneg_left hq ht.le,mul_le_mul_of_nonneg_left hl ht.le,
    mul_le_mul_of_nonneg_left hh ht.le,mul_le_mul_of_nonneg_right hh hy0.le,ht,hy]

theorem power_log (h : Shape r s z) :
    Real.log (z^r) = frac r s * Real.log (z^(r+s)) := by
  rw [Real.log_pow,Real.log_pow,Nat.cast_add,←mul_assoc,mul_comm (frac r s),
    (frac_def h.hr s).1]

theorem sharp_tuning (h : Shape r s z) (hs : r ≤ s) :
    Real.log (2*z^(r+s)/frac r s) + 2*z^(r+s)/frac r s < -1 := by
  let θ := frac r s
  let y := z^(r+s)
  have ht : 0<θ := (frac_mem h.hr h.hs).1
  have hh : θ≤1/2 := frac_half h.hr hs
  have hc : y<θ/4 := crude_tuning h hs
  have h0 := h.hz
  have hy : 0 < y := by unfold y;positivity
  have bound := Real.log_le_log hy (show y ≤ (2^3:ℝ)⁻¹ by norm_num;linarith only [hc,hh])
  rw [Real.log_inv,Real.log_pow (2:ℝ),Nat.cast_ofNat] at bound
  have hy' : Real.log y ≤ -2 := by linarith only [bound,log2_lo]
  have e := averaged_tuning h hs
  rw [power_log h] at e
  change θ * Real.log (2*y/θ) + 2*y ≤ θ*(θ*Real.log y/2) -θ + (2/3)*θ^2 + θ*y at e
  change Real.log (2*y/θ) + 2*y/θ < -1
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [mul_add,mul_div_cancel₀ _ ht.ne']
  linarith only [e,mul_le_mul_of_nonneg_left hy' (sq_nonneg θ),
    mul_lt_mul_of_pos_left hc ht,sq_pos_of_pos ht]

/-- The constant often denoted W₀(1/e), defined without a special function. -/
def Omega (ω : ℝ) : Prop := 0 < ω ∧ Real.log ω + ω = -1

theorem omega_exists : ∃ ω, Omega ω := by
  let f := fun x : ℝ => Real.log x + x
  have hp := Real.exp_pos (-2)
  have h0 := Real.exp_le_one_iff.mpr (show (-2:ℝ) ≤ 0 by norm_num)
  have hf : ContinuousOn f (Set.Icc (Real.exp (-2)) 1) := by
    intro x hx
    exact ((Real.continuousAt_log (hp.trans_le hx.1).ne').add continuousAt_id).continuousWithinAt
  have hd : (-1:ℝ) ∈ Set.Icc (f (Real.exp (-2))) (f 1) := by
    unfold f
    rw [Real.log_exp,Real.log_one]
    constructor <;> linarith
  obtain ⟨ω,hω,e⟩ := intermediate_value_Icc h0 hf hd
  exact ⟨ω,hp.trans_le hω.1,e⟩

theorem omega_eq {ω : ℝ} (hω : Omega ω) : ω * Real.exp ω = Real.exp (-1) := by
  rw [←hω.2,Real.exp_add,Real.exp_log hω.1]

theorem omega_lt {ω : ℝ} (hω : Omega ω) (h : Real.log x+x < -1) : x<ω := by
  by_contra! hb
  linarith only [h,hω.2,hb,Real.log_le_log hω.1 hb]

theorem omega_unique {ω : ℝ} (hω : Omega ω) (hx : Omega x) : x=ω := by
  rcases lt_trichotomy x ω with h|h|h
  · linarith only [hx.2,hω.2,h,Real.log_le_log hx.1 h.le]
  · exact h
  · linarith only [hx.2,hω.2,h,Real.log_le_log hω.1 h.le]

theorem tuning_bound (h : Shape r s z) (hs : r≤s) {ω : ℝ} (hω : Omega ω) :
    2*z^(r+s)<ω*frac r s := by
  have hf := (frac_mem h.hr h.hs).1
  have hz := h.hz
  exact (div_lt_iff₀ hf).mp (omega_lt hω (sharp_tuning h hs))

/-! Exact contact of both endpoints and an interior point. -/

theorem weighted_product (hr : 0<r) (hs : 0<s) (hx : 0≤x) (hy : 0≤y) (he : x+y=1) :
    x^r*y^s ≤ (frac r s)^r * (1-frac r s)^s := by
  have hf := frac_mem hr hs
  have hp := hf.1
  have hn := sub_pos.mpr hf.2
  rcases hx.eq_or_lt with e | h
  · rw [←e,zero_pow hr.ne',zero_mul]
    positivity
  rcases hy.eq_or_lt with e | h'
  · rw [←e,zero_pow hs.ne',mul_zero]
    positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos h hp)
  have h2 := Real.log_le_sub_one_of_pos (div_pos h' hn)
  rw [Real.log_div h.ne' hp.ne'] at h1
  rw [Real.log_div h'.ne' hn.ne'] at h2
  have hh := frac_def hr s
  have k1 : (r:ℝ)*(x/frac r s-1) = ((r:ℝ)+s)*(x-frac r s) := by
    calc
      _ = ((r:ℝ)+s)*frac r s*(x/frac r s-1) :=
        congrArg (·*(x/frac r s-1)) hh.1.symm
      _ = _ := by field_simp;ring
  have k2 : (s:ℝ)*(y/(1-frac r s)-1) = ((r:ℝ)+s)*(y-(1-frac r s)) := by
    calc
      _ = ((r:ℝ)+s)*(1-frac r s)*(y/(1-frac r s)-1) :=
        congrArg (·*(y/(1-frac r s)-1)) hh.2.symm
      _ = _ := by field_simp;ring
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) s),k1,k2,
    congrArg (fun u : ℝ => ((r:ℝ)+s)*u) he]

theorem middle_product (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hr : 0<r) (hs : 0<s) (h1 : 0≤ A a x) (h2 : 0≤ B b x) :
    (A a x)^r * (B b x)^s ≤ (topA a b (frac r s))^r * (topB a b (frac r s))^s := by
  have ha' := ha.1
  have hb' := hb.1
  have h0 := sub_pos.mpr (product_lt_one ha hb)
  let u := A a x * (1+b) / (1-a*b)
  let v := B b x * (1+a) / (1-a*b)
  have eu : 0≤u := by unfold u; positivity
  have ev : 0≤v := by unfold v; positivity
  have e : u+v=1 := by
    unfold u v A B
    rw [←add_div]
    apply (div_eq_iff h0.ne').mpr
    ring
  have f : (A a x)^r = u^r * ((1-a*b)/(1+b))^r := by
    rw [←mul_pow]
    congr 1
    unfold u
    field_simp
  have g : (B b x)^s = v^s * ((1-a*b)/(1+a))^s := by
    rw [←mul_pow]
    congr 1
    unfold v
    field_simp
  rw [f,g,mul_mul_mul_comm,topA,topB]
  refine le_trans (mul_le_mul_of_nonneg_right (weighted_product hr hs eu ev e)
    (show 0 ≤ ((1-a*b)/(1+b))^r*((1-a*b)/(1+a))^s by positivity)) ?_
  rw [mul_mul_mul_comm,←mul_pow,←mul_pow,←mul_div_assoc,←mul_div_assoc]

theorem A_full (_h : Shape r s z) : (z^s)^r=z^(r*s) := by
  rw [←pow_mul,Nat.mul_comm]

theorem B_full (_h : Shape r s z) : (z^r)^s=z^(r*s) := (pow_mul _ _ _).symm

theorem profile_bound (h : Shape r s z) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |A (z^s) x|^r * |B (z^r) x|^s ≤ z^(r*s) := by
  have ha := (powers h).1
  have hb := (powers h).2
  by_cases he : 0 ≤ A (z^s) x
  · by_cases hg : 0 ≤ B (z^r) x
    · rw [abs_of_nonneg he,abs_of_nonneg hg,h.eq]
      exact middle_product ha hb h.hr h.hs he hg
    have hv : |B (z^r) x| ≤ z^r := by
      rw [abs_of_neg (lt_of_not_ge hg),B]
      nlinarith [hx.2,hb.1]
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (abs_nonneg _) (abs_A ha hx))).trans
      ((pow_le_pow_left₀ (abs_nonneg _) hv s).trans_eq (B_full h))
  have hv : |A (z^s) x| ≤ z^s := by
    rw [abs_of_neg (lt_of_not_ge he),A]
    nlinarith [hx.1,ha.1]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) (abs_B hb hx))).trans
    ((pow_le_pow_left₀ (abs_nonneg _) hv r).trans_eq (A_full h))

end UniformConstant

/-! ## Integer allocations with a common cap -/
section IntegerLoads
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}

/-! Integer loads and the exact exponent of an allocation. -/

structure Plan (r s k q : ℕ) where
  u : Fin k → ℕ
  v : Fin k → ℕ
  left : ∑ i, u i = r
  right : ∑ i, v i = s
  cap : ∀ i, u i + v i ≤ q

def paid (T : Plan r s k q) := ∑ i, min (s*T.u i) (r*T.v i)
def excess (T : Plan r s k q) := r*s-paid T
def loss (r s k q : ℕ) := sInf (Set.range (excess (r:=r) (s:=s) (k:=k) (q:=q)))

theorem sum_load (T : Plan r s k q) : ∑ i, (T.u i + T.v i) = r+s := by
  rw [sum_add_distrib,T.left,T.right]

theorem paid_le (T : Plan r s k q) : paid T ≤ r*s := by
  unfold paid
  calc
    _ ≤ ∑ i, s*T.u i := sum_le_sum (fun i _ => min_le_left _ _)
    _ = r*s := by rw [←mul_sum,T.left,Nat.mul_comm]

theorem balance (T : Plan r s k q) : excess T + paid T = r*s :=
  Nat.sub_add_cancel (paid_le T)

theorem excess_sum (T : Plan r s k q) :
    excess T = ∑ i, (s*T.u i - r*T.v i) := by
  have h : (∑ i, (s*T.u i - r*T.v i)) + paid T = r*s := by
    rw [paid,←sum_add_distrib]
    calc
      _ = ∑ i,s*T.u i := sum_congr rfl (fun i _ => by omega)
      _ = r*s := by rw [←mul_sum,T.left,Nat.mul_comm]
  exact Nat.add_right_cancel ((balance T).trans h.symm)

theorem least_loss (T : Plan r s k q) : loss r s k q ≤ excess T :=
  Nat.sInf_le ⟨T,rfl⟩

theorem loss_attained (h : Nonempty (Plan r s k q)) :
    ∃ T : Plan r s k q, excess T = loss r s k q := by
  obtain ⟨T⟩ := h
  exact Nat.sInf_mem (show (Set.range (excess (r:=r) (s:=s) (k:=k) (q:=q))).Nonempty
    from ⟨_,T,rfl⟩)

def takeLoad (q n j : ℕ) := n-j*q - (n-(j+1)*q)

theorem takeLoad_alt (q n j : ℕ) : takeLoad q n j = min (n-j*q) q := by
  rw [takeLoad,Nat.add_mul,Nat.one_mul]
  omega

theorem takeLoad_cap (q n j : ℕ) : takeLoad q n j ≤ q := by
  rw [takeLoad_alt]
  exact min_le_right _ _

theorem takeLoad_mono (q j : ℕ) {m n : ℕ} (h : m≤n) : takeLoad q m j ≤ takeLoad q n j := by
  rw [takeLoad_alt,takeLoad_alt]
  omega

theorem takeLoad_sum (q n k : ℕ) :
    ∑ j : Fin k, takeLoad q n j.val = min n (k*q) := by
  rw [Fin.sum_univ_eq_sum_range (takeLoad q n)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,takeLoad]
    simp only [Nat.succ_mul]
    omega

theorem plan_exists (h : r+s≤k*q) : Nonempty (Plan r s k q) := by
  let a : Fin k → ℕ := fun i => takeLoad q r i.val
  let b : Fin k → ℕ := fun i => takeLoad q (r+s) i.val - a i
  have e : ∑ i,a i = r :=
    (takeLoad_sum q r k).trans (min_eq_left (by omega))
  have hc (i : Fin k) : a i + b i = takeLoad q (r+s) i.val :=
    Nat.add_sub_of_le (takeLoad_mono q i.val (Nat.le_add_right r s))
  have ev : ∑ i,b i = s := by
    have hs : ∑ i,(a i+b i) = r+s := by
      simp only [hc,takeLoad_sum,min_eq_left h]
    rw [sum_add_distrib,e] at hs
    exact Nat.add_left_cancel hs
  exact ⟨⟨a,b,e,ev,fun i => (hc i).trans_le (takeLoad_cap _ _ _)⟩⟩

/-- A unit-step population occupying exactly r slots. -/
def active (r i : ℕ) : ℕ := if i<r then 1 else 0

theorem active_count (hr : r ≤ k) :
    ∑ i : Fin k, active r i.val = r := by
  have hn : (range k).filter (fun j => j<r) = range r := by
    ext i
    simp only [mem_range,mem_filter]
    omega
  rw [Fin.sum_univ_eq_sum_range (active r)]
  unfold active
  rw [←sum_filter,hn,sum_const,card_range,smul_eq_mul,mul_one]

theorem excess_floor (T : Plan r s k q) :
    r*(r+s-r*q) ≤ excess T := by
  have h (i : Fin k) :
      (r+s-r*q)*T.u i ≤ s*T.u i-r*T.v i := by
    have he := Nat.mul_le_mul_left r (T.cap i)
    rw [Nat.mul_add] at he
    by_cases hu : T.u i=0
    · simp [hu]
    rw [Nat.sub_mul,Nat.add_mul]
    have hh := Nat.le_mul_of_pos_right (r*q) (by omega : 0<T.u i)
    have h' : r*T.u i + r*T.v i ≤ r*q*T.u i := he.trans hh
    omega
  rw [excess_sum]
  have ht := sum_le_sum (s:=univ) fun i _ => h i
  rw [←mul_sum,T.left,Nat.mul_comm] at ht
  exact ht

theorem small_achieves (hr : r≤k) (hq : 1≤q) (hcap : r+s ≤ k*q) (hs : r*q ≤ r+s) :
    ∃ T : Plan r s k q, excess T = r*(r+s-r*q) := by
  let a : Fin k → ℕ := fun i => active r i.val
  let b : Fin k → ℕ := fun i => takeLoad q (r+s) i.val - a i
  have he : ∑ i,a i = r := active_count hr
  have full (i : Fin k) (hi : i.val<r) : takeLoad q (r+s) i.val = q := by
    have h := (Nat.mul_le_mul_right q (show i.val+1 ≤ r by omega)).trans hs
    rw [Nat.add_mul,Nat.one_mul] at h
    rw [takeLoad_alt]
    omega
  have hc (i : Fin k) : a i + b i = takeLoad q (r+s) i.val := by
    unfold b
    apply Nat.add_sub_of_le
    unfold a active
    split
    next hi => rw [full i hi]; exact hq
    next => omega
  have ev : ∑ i,b i = s := by
    have h : ∑ i,(a i+b i) = r+s := by
      simp only [hc,takeLoad_sum,min_eq_left hcap]
    rw [sum_add_distrib,he] at h
    exact Nat.add_left_cancel h
  let T : Plan r s k q := ⟨a,b,he,ev,fun i => (hc i).trans_le (takeLoad_cap _ _ _)⟩
  have row (i : Fin k) : s*T.u i-r*T.v i = (r+s-r*q)*a i := by
    change s*a i-r*b i = _
    by_cases h : i.val < r
    · have h0 : a i = 1 := if_pos h
      have hv : b i = q-1 := by unfold b;rw [full i h,h0]
      rw [hv,h0,Nat.mul_sub,Nat.mul_one,Nat.mul_one]
      have h1 := Nat.le_mul_of_pos_right r hq
      omega
    have h0 : a i = 0 := if_neg h
    rw [h0,Nat.mul_zero,Nat.mul_zero,Nat.zero_sub]
  refine ⟨T,?_⟩
  rw [excess_sum]
  simp only [row]
  rw [←mul_sum,he,Nat.mul_comm]

theorem small_loss (hr : r≤k) (hq : 1≤q) (hcap : r+s ≤ k*q) (hs : r*q ≤ r+s) :
    loss r s k q = r*(r+s-r*q) := by
  obtain ⟨T,he⟩ := loss_attained (plan_exists hcap)
  obtain ⟨U,hf⟩ := small_achieves hr hq hcap hs
  exact le_antisymm ((least_loss U).trans_eq hf) ((excess_floor T).trans_eq he)

end IntegerLoads

/-! ## The closed formula at saturation -/
section SaturatedLoads
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}


/-! Closed formula for all saturated loads. -/

theorem no_empty_space (T : Plan r s k q) (he : r+s=k*q) (i : Fin k) :
    T.u i + T.v i = q := by
  have e : (∑ i,(T.u i+T.v i)) = ∑ _ : Fin k,q := by
    rw [sum_load,he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => T.cap i)).mp e i (mem_univ _)

theorem full_cost (T : Plan r s k q) (he : r+s=k*q) :
    excess T = q * ∑ i, (k*T.u i-r) := by
  rw [excess_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : q*(k*T.u i) = (r+s)*T.u i := by rw [he];ac_rfl
  have e' : q*r = (T.u i+T.v i)*r := by rw [no_empty_space T he i]
  rw [Nat.mul_sub,e,e',Nat.add_mul,Nat.add_mul,Nat.mul_comm (T.u i),
    Nat.mul_comm (T.v i)]
  omega

theorem rounding_lower {m b : ℕ} (hr : k*m+b=r) (hb : b≤k) (u : ℕ) :
    (k-b)*u ≤ k*u-r+(k-b)*m := by
  by_cases h : u≤m
  · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left _ _)
  have he := Nat.mul_le_mul_left b (show m+1≤u by omega)
  have hx := Nat.mul_le_mul_right u hb
  have hy := Nat.mul_le_mul_right m hb
  rw [Nat.mul_add,Nat.mul_one] at he
  rw [Nat.sub_mul,Nat.sub_mul]
  omega

theorem full_lower (T : Plan r s k q) (he : r+s=k*q) {m b : ℕ}
    (hr : k*m+b=r) (hb : b<k) :
    q*(b*(k-b)) ≤ excess T := by
  rw [full_cost T he]
  apply Nat.mul_le_mul_left
  have hh := sum_le_sum (s:=univ) fun i _ => rounding_lower hr hb.le (T.u i)
  rw [←mul_sum,T.left,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  have hu : (k-b)*r = b*(k-b)+k*((k-b)*m) := by rw [←hr];ring
  rw [hu] at hh
  exact Nat.le_of_add_le_add_right hh

theorem full_achieves (hs : 0<s) (he : r+s=k*q) {m b : ℕ}
    (hr : k*m+b=r) (hb : b<k) :
    ∃ T : Plan r s k q, excess T = q*(b*(k-b)) := by
  have hm : m<q := by
    by_contra! h
    have hh := Nat.mul_le_mul_left k h
    omega
  let u : Fin k → ℕ := fun i => m+active b i.val
  let v : Fin k → ℕ := fun i => q-u i
  have hu : ∑ i,u i = r := by
    unfold u
    rw [sum_add_distrib,active_count hb.le,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hr]
  have hq (i : Fin k) : u i+v i=q := by
    unfold v u active
    split <;> omega
  have hv : ∑ i,v i = s := by
    have h : (∑ i,(u i+v i)) = k*q := by
      simp only [hq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [sum_add_distrib,hu] at h
    exact Nat.add_left_cancel (h.trans he.symm)
  let T : Plan r s k q := ⟨u,v,hu,hv,fun i => (hq i).le⟩
  have hf (i : Fin k) : k*T.u i-r=(k-b)*active b i.val := by
    change k*u i-r = _
    unfold u active
    split
    · rw [Nat.mul_add,Nat.mul_one,Nat.mul_one]
      omega
    · rw [Nat.add_zero,Nat.mul_zero]
      omega
  refine ⟨T,?_⟩
  rw [full_cost T he]
  simp only [hf]
  rw [←mul_sum,active_count hb.le,Nat.mul_comm (k-b)]

theorem saturated_loss (hk : 0<k) (hs : 0<s) (he : r+s=k*q) :
    loss r s k q = q*((r%k)*(k-r%k)) := by
  have hr : k*(r/k) + r%k = r := by rw [Nat.add_comm,Nat.mod_add_div]
  have hb := Nat.mod_lt r hk
  obtain ⟨T,hT⟩ := loss_attained (plan_exists he.le)
  obtain ⟨U,hU⟩ := full_achieves hs he hr hb
  exact le_antisymm ((least_loss U).trans_eq hU) ((full_lower T he hr hb).trans_eq hT)

end SaturatedLoads

/-! ## A recursion for every feasible cap -/
section DynamicProgram
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}


/-! A dynamic program for arbitrary slack. The original multiplicities r,s
are parameters. A state (k,m,n) records remaining slots and counts. -/

def choices (k q m n : ℕ) :=
  ((range (m+1)) ×ˢ (range (n+1))).filter
    fun p => p.1 + p.2 ≤ q ∧ (m-p.1)+(n-p.2) ≤ k*q

theorem choice_iff {k q m n : ℕ} {p : ℕ × ℕ} :
    p ∈ choices k q m n ↔
      p.1 ≤ m ∧ p.2 ≤ n ∧ p.1 + p.2 ≤ q ∧ (m-p.1)+(n-p.2) ≤ k*q := by
  simp only [choices,mem_filter,mem_product,mem_range]
  omega

def table (r s q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, m, n =>
    if h : (choices k q m n).Nonempty then
      (choices k q m n).inf' h
        (fun p => s*p.1-r*p.2 + table r s q k (m-p.1) (n-p.2))
    else 0

variable {m n : ℕ}

def penalty (r s : ℕ) (T : Plan m n k q) :=
  ∑ i, (s*T.u i-r*T.v i)

theorem first_choice (T : Plan m n (k+1) q) :
    (T.u 0,T.v 0) ∈ choices k q m n := by
  have h1 := T.left
  have h2 := T.right
  rw [Fin.sum_univ_succ] at h1 h2
  have h3 := sum_le_sum (s:=univ) (fun i : Fin k => fun _ => T.cap i.succ)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h3
  rw [choice_iff]
  simp only
  exact ⟨by omega,by omega,T.cap 0,by omega⟩

def rest (T : Plan m n (k+1) q) : Plan (m-T.u 0) (n-T.v 0) k q where
  u i := T.u i.succ
  v i := T.v i.succ
  left := by
    have h := T.left
    rw [Fin.sum_univ_succ] at h
    omega
  right := by
    have h := T.right
    rw [Fin.sum_univ_succ] at h
    omega
  cap i := T.cap i.succ

def prepend {p : ℕ × ℕ} (hp : p ∈ choices k q m n)
    (T : Plan (m-p.1) (n-p.2) k q) : Plan m n (k+1) q where
  u := Fin.cons p.1 T.u
  v := Fin.cons p.2 T.v
  left := by
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,T.left]
    exact Nat.add_sub_of_le (choice_iff.mp hp).1
  right := by
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,T.right]
    exact Nat.add_sub_of_le (choice_iff.mp hp).2.1
  cap i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (choice_iff.mp hp).2.2.1
    · simpa only [Fin.cons_succ] using T.cap j

theorem table_lower (T : Plan m n k q) (r s : ℕ) :
    table r s q k m n ≤ penalty r s T := by
  induction k generalizing m n with
  | zero => simp [table]
  | succ k ih =>
    have he := first_choice T
    rw [table,dif_pos (show (choices k q m n).Nonempty from ⟨_,he⟩)]
    refine le_trans (inf'_le _ he) ?_
    rw [penalty,Fin.sum_univ_succ]
    exact Nat.add_le_add_left (ih (rest T)) _

theorem table_achieves (h : m+n≤k*q) (r s : ℕ) :
    ∃ T : Plan m n k q, table r s q k m n = penalty r s T := by
  induction k generalizing m n with
  | zero =>
    obtain ⟨T⟩ := plan_exists h
    exact ⟨T,by simp [table,penalty]⟩
  | succ k ih =>
    obtain ⟨T⟩ := plan_exists h
    have hn : (choices k q m n).Nonempty := ⟨_,first_choice T⟩
    rw [table,dif_pos hn]
    obtain ⟨p,hp,he⟩ := exists_mem_eq_inf' hn
      (fun p => s*p.1-r*p.2 + table r s q k (m-p.1) (n-p.2))
    obtain ⟨U,hU⟩ := ih (choice_iff.mp hp).2.2.2
    refine ⟨prepend hp U,?_⟩
    rw [he,hU]
    simp only [penalty,prepend,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem table_exact (h : r+s≤k*q) :
    table r s q k r s = loss r s k q := by
  obtain ⟨T,hT⟩ := table_achieves h r s
  obtain ⟨U,hU⟩ := loss_attained (plan_exists h)
  have he (V : Plan r s k q) : penalty r s V = excess V := (excess_sum V).symm
  exact le_antisymm ((table_lower U r s).trans_eq ((he U).trans hU))
    ((least_loss T).trans_eq ((he T).symm.trans hT.symm))

end DynamicProgram

/-! ## Uniqueness and polynomial sign enclosures -/
section RootEnclosures
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}


/-! Rational bisection has an exact polynomial sign test. -/

theorem rhs_anti (hr : 0<r) (hs : 0<s) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) (he : x≤y) : rhs r s y ≤ rhs r s x := by
  have hxr := small_pow hx.1 hx.2 hr
  have hxs := small_pow hx.1 hx.2 hs
  have hyr := small_pow hy.1 hy.2 hr
  have hys := small_pow hy.1 hy.2 hs
  have h1 := pow_le_pow_left₀ hx.1.le he r
  have h2 := pow_le_pow_left₀ hx.1.le he s
  have h3 := sub_le_sub_left (mul_le_mul h2 h1 hxr.1.le hys.1.le) (1:ℝ)
  have hp := sub_pos.mpr (product_lt_one hxs hxr)
  have ht := frac_mem hr hs
  have hu := ht.1
  have hv := sub_pos.mpr ht.2
  have e1 := hxr.1
  have e2 := hxs.1
  have ea : topA (y^s) (y^r) (frac r s) ≤ topA (x^s) (x^r) (frac r s) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h3 hu.le)
      (by positivity) (add_le_add (le_refl 1) h1)
  have eb : topB (y^s) (y^r) (frac r s) ≤ topB (x^s) (x^r) (frac r s) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h3 hv.le)
      (by positivity) (add_le_add (le_refl 1) h2)
  have hh := top_pos hys hyr ht
  exact mul_le_mul (pow_le_pow_left₀ hh.1.le ea r) (pow_le_pow_left₀ hh.2.le eb s)
    (pow_nonneg hh.2.le _) (pow_nonneg (hh.1.le.trans ea) _)

theorem shape_bracket (h : Shape r s z) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) (hl : x^(r*s) ≤ rhs r s x)
    (hu : rhs r s y ≤ y^(r*s)) : x≤z ∧ z≤y := by
  have hz : z ∈ Set.Ioo (0:ℝ) 1 := ⟨h.hz,h.h1⟩
  have n := (Nat.mul_pos h.hr h.hs).ne'
  constructor
  · by_contra! e
    exact (not_le.mpr (pow_lt_pow_left₀ e h.hz.le n))
      (hl.trans ((rhs_anti h.hr h.hs hz hx e.le).trans_eq h.eq.symm))
  by_contra! e
  exact (not_le.mpr (pow_lt_pow_left₀ e hy.1.le n))
    (h.eq.trans_le ((rhs_anti h.hr h.hs hy hz e.le).trans hu))

theorem shape_unique (hx : Shape r s x) (hy : Shape r s y) : x=y := by
  have h : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx.hz,hx.h1⟩
  have hh := shape_bracket hy h h hx.eq.le hx.eq.ge
  exact le_antisymm hh.1 hh.2

def test (r s : ℕ) (x : ℝ) :=
  ((r:ℝ)+s)^(r+s)*x^(r*s)*(1+x^r)^r*(1+x^s)^s -
  (r:ℝ)^r*(s:ℝ)^s*(1-x^(r+s))^(r+s)

theorem test_eq (hr : 0<r) (hx : 0<x) (s : ℕ) :
    test r s x = (x^(r*s)-rhs r s x) *
      ((((r:ℝ)+s)*(1+x^r))^r * (((r:ℝ)+s)*(1+x^s))^s) := by
  have hp : (0:ℝ)<r+s := by positivity
  have e : 1-x^(r+s) = 1-x^s*x^r := by rw [pow_add,mul_comm]
  have ha : topA (x^s) (x^r) (frac r s)*(((r:ℝ)+s)*(1+x^r))
      = r*(1-x^(r+s)) := by
    rw [e,topA,frac]
    field_simp
  have hb : topB (x^s) (x^r) (frac r s)*(((r:ℝ)+s)*(1+x^s))
      = s*(1-x^(r+s)) := by
    rw [e,topB,frac]
    field_simp
  rw [sub_mul,rhs,mul_mul_mul_comm ((topA _ _ _)^r),←mul_pow,←mul_pow,ha,hb,
    test,pow_add ((r:ℝ)+s),pow_add (1-x^(r+s))]
  simp only [mul_pow]
  ring

theorem test_bracket (h : Shape r s z) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) (hl : test r s x ≤ 0) (hu : 0 ≤ test r s y) : x≤z ∧ z≤y := by
  have hr := h.hr
  have h1 := hx.1
  have h2 := hy.1
  rw [test_eq hr h1] at hl
  rw [test_eq hr h2] at hu
  apply shape_bracket h hx hy
  · by_contra! e
    exact (not_lt.mpr hl) (mul_pos (sub_pos.mpr e) (by positivity))
  by_contra! e
  exact (not_lt.mpr hu) (mul_neg_of_neg_of_pos (sub_neg.mpr e) (by positivity))

theorem cost_bracket (h : Shape r s z) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) (hl : test r s x ≤ 0) (hu : 0 ≤ test r s y) (d : ℕ) :
    (y^d)⁻¹ ≤ (z^d)⁻¹ ∧ (z^d)⁻¹ ≤ (x^d)⁻¹ := by
  obtain ⟨e,f⟩ := test_bracket h hx hy hl hu
  have hz := h.hz
  have h1 := hx.1
  exact ⟨inv_anti₀ (by positivity) (pow_le_pow_left₀ hz.le f d),
    inv_anti₀ (by positivity) (pow_le_pow_left₀ h1.le e d)⟩

end RootEnclosures

/-! ## Complex sites and the sharp contact bound -/
section ChordGeometry
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}


/-! The chord condition holds for the distance from any complex site,
rescaled by its maximum on [-1,1]. The condition and special cases r+s=6
appear in PQSP.Six. Here the exponents are arbitrary positive integers. -/

structure Site (f : ℝ → ℝ) : Prop where
  bounds : ∀ x, |x|≤1 → 0≤f x ∧ f x≤1
  hit : ∃ x, |x|≤1 ∧ f x=1
  chord : ∀ x y t : ℝ, t ∈ Set.Icc (0:ℝ) 1 →
    t*f y - (1-t)*f x ≤ f ((1-t)*x+t*y)

def radial (w : ℂ) (M x : ℝ) := ‖(x:ℂ)-w‖/M

theorem radial_site (w : ℂ) : ∃ M : ℝ, 0<M ∧ Site (radial w M) := by
  have hc : Continuous (fun x : ℝ => ‖(x:ℂ)-w‖) := by fun_prop
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : -(1:ℝ) ≤ 1)) hc.continuousOn
  let M := ‖(x:ℂ)-w‖
  have hm : 0<M := by
    by_contra! he
    have h0 : ‖((0:ℝ):ℂ)-w‖ ≤ M := hmax (by norm_num)
    have h1 : ‖((1:ℝ):ℂ)-w‖ ≤ M := hmax (by norm_num)
    have n0 := norm_le_zero_iff.mp (h0.trans he)
    have n1 := norm_le_zero_iff.mp (h1.trans he)
    simp at n0
    simp [n0] at n1
  refine ⟨M,hm,fun y hy => ?_,⟨x,abs_le.mpr hx,div_self hm.ne'⟩,?_⟩
  · exact ⟨div_nonneg (norm_nonneg _) hm.le,(div_le_one hm).mpr (hmax (abs_le.mp hy))⟩
  intro u v t ht
  have h1 := sub_nonneg.mpr ht.2
  have he : (((1-t)*u+t*v : ℝ):ℂ)-w = (t:ℂ)*((v:ℂ)-w) +
      ((1-t:ℝ):ℂ)*((u:ℂ)-w) := by push_cast;ring
  unfold radial
  rw [he,←mul_div_assoc,←mul_div_assoc,←sub_div]
  apply div_le_div_of_nonneg_right _ hm.le
  have tri := norm_sub_norm_le ((t:ℂ)*((v:ℂ)-w)) (-(((1-t:ℝ):ℂ)*((u:ℂ)-w)))
  simpa only [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ht.1,abs_of_nonneg h1,sub_neg_eq_add] using tri

variable {f g : ℝ → ℝ} {V : ℝ}

theorem interval_convex (hx : |x|≤1) (hy : |y|≤1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |(1-t)*x+t*y| ≤ 1 := by
  have h1 := sub_nonneg.mpr ht.2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg ht.1]
  linarith only [mul_le_mul_of_nonneg_left hx h1,mul_le_mul_of_nonneg_left hy ht.1]

theorem joint_contact (h : Shape r s z) (hf : Site f) (hg : Site g)
    (hV : ∀ x, |x|≤1 → f x^r*g x^s ≤ V) : z^(r*s) ≤ V := by
  obtain ⟨x,hx,ex⟩ := hg.hit
  obtain ⟨y,hy,ey⟩ := hf.hit
  have hp := powers h
  let t := anchor (z^s) (z^r) (frac r s)
  have ht : t ∈ Set.Icc (0:ℝ) 1 := anchor_mem hp.1 hp.2 (frac_mem h.hr h.hs)
  let w := (1-t)*x+t*y
  have hw : |w|≤1 := interval_convex hx hy ht
  by_contra! hlt
  have he : f x^r < (z^s)^r := by
    rw [←pow_mul,Nat.mul_comm s r]
    simpa only [ex,one_pow,mul_one] using (hV x hx).trans_lt hlt
  have he' : g y^s < (z^r)^s := by
    rw [←pow_mul]
    simpa only [ey,one_pow,one_mul] using (hV y hy).trans_lt hlt
  have ha := lt_of_pow_lt_pow_left₀ r hp.1.1.le he
  have hb := lt_of_pow_lt_pow_left₀ s hp.2.1.le he'
  have h1 : A (z^s) t ≤ f w := by
    have hh := hf.chord x y t ht
    rw [ey] at hh
    unfold A w
    linarith only [hh,mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr ht.2)]
  have h2 : B (z^r) t ≤ g w := by
    have hh := hg.chord y x (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    rw [ex,sub_sub_cancel,add_comm] at hh
    unfold B w
    linarith only [hh,mul_le_mul_of_nonneg_left hb.le ht.1]
  unfold t at h1 h2
  rw [(anchor_eval hp.1 hp.2 _).1] at h1
  rw [(anchor_eval hp.1 hp.2 _).2] at h2
  have ht' := top_pos hp.1 hp.2 (frac_mem h.hr h.hs)
  apply (not_le.mpr hlt)
  rw [h.eq]
  refine le_trans ?_ (hV w hw)
  exact mul_le_mul (pow_le_pow_left₀ ht'.1.le h1 r) (pow_le_pow_left₀ ht'.2.le h2 s)
    (pow_nonneg ht'.2.le _) (pow_nonneg (hf.bounds w hw).1 _)

theorem row_bound (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hV : x^r * y^s ≤ V) (u v : ℕ) :
    (x^u*y^v)^(r*s) ≤ V^min (s*u) (r*v) := by
  let m := min (s*u) (r*v)
  have h1 : r*m ≤ u*(r*s) := (Nat.mul_le_mul_left r (min_le_left _ _)).trans_eq (by ring)
  have h2 : s*m ≤ v*(r*s) := (Nat.mul_le_mul_left s (min_le_right _ _)).trans_eq (by ring)
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hx.1 r) (pow_nonneg hy.1 s)) hV m)
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
  exact mul_le_mul (pow_le_pow_of_le_one hx.1 hx.2 h1) (pow_le_pow_of_le_one hy.1 hy.2 h2)
    (pow_nonneg hy.1 _) (pow_nonneg hx.1 _)

/-- Comparing full and row products after raising to the common power rs
keeps every exponent integral. -/
theorem allocation_upper (h : Shape r s z) (hf : Site f) (hg : Site g)
    (hV : ∀ x, |x|≤1 → f x^r*g x^s ≤ V) (T : Plan r s k q)
    (t : Fin k → ℝ) (ht : ∀ i, |t i|≤1) :
    (∏ i, f (t i)^T.u i * g (t i)^T.v i) ≤ V * (z^excess T)⁻¹ := by
  let R := fun i => f (t i)^T.u i * g (t i)^T.v i
  have hp (i : Fin k) : 0 ≤ R i :=
    mul_nonneg (pow_nonneg (hf.bounds _ (ht i)).1 _) (pow_nonneg (hg.bounds _ (ht i)).1 _)
  have h0 := h.hz
  have he := joint_contact h hf hg hV
  have hv : 0 < V := lt_of_lt_of_le (by positivity) he
  have ht' : (∏ i, R i)^(r*s) ≤ V^paid T := by
    rw [←prod_pow,paid,←prod_pow_eq_pow_sum]
    exact prod_le_prod (fun i _ => pow_nonneg (hp i) _)
      (fun i _ => row_bound (hf.bounds _ (ht i)) (hg.bounds _ (ht i)) (hV _ (ht i)) _ _)
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  change (∏ i,R i) * z^excess T ≤ V
  apply (pow_le_pow_iff_left₀
    (mul_nonneg (prod_nonneg (fun i _ => hp i)) (by positivity)) hv.le
    (Nat.mul_pos h.hr h.hs).ne').mp
  rw [mul_pow,←pow_mul z,Nat.mul_comm (excess T) _,pow_mul z]
  refine (mul_le_mul ht' (pow_le_pow_left₀ (by positivity) he (excess T))
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_comm,←pow_add,balance]

theorem allocation_endpoint (h : Shape r s z) (u v : ℕ) :
    ∃ x : ℝ, |x|=1 ∧ |A (z^s) ((x+1)/2)|^u * |B (z^r) ((x+1)/2)|^v =
      z^min (s*u) (r*v) := by
  have hp := powers h
  by_cases e : s*u ≤ r*v
  · refine ⟨-1,by norm_num,?_⟩
    rw [min_eq_left e,pow_mul]
    simp [A,B,abs_of_pos hp.1.1]
  refine ⟨1,by norm_num,?_⟩
  rw [min_eq_right (le_of_not_ge e),pow_mul]
  have hv : ((1:ℝ)+1)/2 = 1 := by norm_num
  rw [hv,A,B]
  simp [abs_of_pos hp.2.1]

/-- Independent endpoints simultaneously realize the full product. -/
theorem endpoints (h : Shape r s z) (T : Plan r s k q) :
    ∃ x : Fin k → ℝ, (∀ i, |x i|=1) ∧
      (∏ i, |A (z^s) ((x i+1)/2)|^T.u i * |B (z^r) ((x i+1)/2)|^T.v i) = z^paid T := by
  choose x hx he using fun i : Fin k => allocation_endpoint h (T.u i) (T.v i)
  refine ⟨x,hx,?_⟩
  simp only [he,paid,prod_pow_eq_pow_sum]

end ChordGeometry

/-! ## Actual complex factorizations -/
section FactorConstruction
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}


open Polynomial

/-! Actual polynomial factors and independent-point costs. -/

/-- Each complex site encodes its conjugate pair through the squared modulus.
The sites may coincide. The theorem also covers any two real roots. -/
def Pair (r s : ℕ) (P : ℝ[X]) : Prop :=
  ∃ a b : ℂ, ∃ c : ℝ, 0<c ∧ ∀ x : ℝ,
    P.eval x = (c*(‖(x:ℂ)-a‖^r*‖(x:ℂ)-b‖^s))^2

def UnitPair (r s : ℕ) (P : ℝ[X]) : Prop :=
  P.natDegree = 2*(r+s) ∧ Pair r s P ∧
  (∀ x, |x|≤1 → P.eval x≤1) ∧ ∃ x : ℝ, |x|≤1 ∧ P.eval x=1

def model {K : Type} [Field K] (a b : K) (u v : ℕ) : K[X] :=
  (X-C a)^u * (X-C b)^v

theorem model_ne {K : Type} [Field K] (a b : K) (u v : ℕ) : model a b u v ≠ 0 :=
  mul_ne_zero (pow_ne_zero u (X_sub_C_ne_zero a)) (pow_ne_zero v (X_sub_C_ne_zero b))

theorem model_degree {K : Type} [Field K] (a b : K) (u v : ℕ) :
    (model a b u v).natDegree = u+v := by
  rw [model,natDegree_mul (pow_ne_zero u (X_sub_C_ne_zero a))
    (pow_ne_zero v (X_sub_C_ne_zero b)),natDegree_pow,natDegree_pow,
    natDegree_X_sub_C,natDegree_X_sub_C,Nat.mul_one,Nat.mul_one]

theorem model_eval {K : Type} [Field K] (a b : K) (u v : ℕ) (x : K) :
    (model a b u v).eval x = (x-a)^u * (x-b)^v := by
  simp [model]

theorem model_norm (a b : ℂ) (u v : ℕ) (x : ℝ) :
    ‖(model a b u v).eval (x:ℂ)‖ = ‖(x:ℂ)-a‖^u * ‖(x:ℂ)-b‖^v := by
  rw [model_eval,norm_mul,norm_pow,norm_pow]

theorem same_point (T : Plan r s k q) (x y : ℝ) :
    (∏ i, x^T.u i*y^T.v i) = x^r*y^s := by
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,T.left,T.right]

theorem scaled_row (a b : ℂ) {M N : ℝ} (hm : 0<M) (hn : 0<N) (x : ℝ) (u v : ℕ) :
    ‖(x:ℂ)-a‖^u * ‖(x:ℂ)-b‖^v =
      (M^u*N^v) * (radial a M x^u*radial b N x^v) := by
  rw [mul_mul_mul_comm (M^u),←mul_pow,←mul_pow,radial,radial,
    mul_div_cancel₀ _ hm.ne',mul_div_cancel₀ _ hn.ne']

/-- The scale of a global factor may be placed on one row. -/
theorem exhibit (T : Plan r s k q) (hk : 0<k) (a b : ℂ) {c : ℝ} (hc : 0<c) :
    ∃ F : Fin k → ℂ[X], (∀ i,(F i).natDegree ≤ q) ∧
      ∀ x : Fin k → ℝ, (∏ i, ‖(F i).eval (x i:ℂ)‖) =
      c*(∏ i, ‖(x i:ℂ)-a‖^T.u i * ‖(x i:ℂ)-b‖^T.v i) := by
  let j : Fin k := ⟨0,hk⟩
  let m := fun i : Fin k => if i=j then c else 1
  have hm (i : Fin k) : 0 < m i := by unfold m;split <;> positivity
  let F := fun i => C (m i:ℂ) * model a b (T.u i) (T.v i)
  refine ⟨F,?_,?_⟩
  · intro i
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add,model_degree]
    exact T.cap i
  intro x
  have he (i : Fin k) : ‖(F i).eval (x i:ℂ)‖ =
      m i * (‖(x i:ℂ)-a‖^T.u i * ‖(x i:ℂ)-b‖^T.v i) := by
    unfold F
    rw [eval_mul,eval_C,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hm i),model_norm]
  simp only [he]
  rw [prod_mul_distrib]
  simp [m]

theorem profile_upper (h : Shape r s z) (T : Plan r s k q)
    {P : ℝ[X]} (hp : Pair r s P) (hb : ∀ x, |x|≤1 → P.eval x≤1) :
    (z^excess T)⁻¹ ∈ Tradeoffs.feasible k q P := by
  obtain ⟨a,b,c,hc,he⟩ := hp
  obtain ⟨M,hm,hf⟩ := radial_site a
  obtain ⟨N,hn,hg⟩ := radial_site b
  let H := c*(M^r*N^s)
  have hh : 0<H := by unfold H;positivity
  have hk : 0<k := by
    by_contra! hl
    have hk := Nat.eq_zero_of_le_zero hl
    subst k
    have hr := T.left
    simp at hr
    exact h.hr.ne hr
  have hV (x : ℝ) (hx : |x|≤1) : radial a M x^r * radial b N x^s ≤ H⁻¹ := by
    have hw := hb x hx
    rw [he,scaled_row a b hm hn,←mul_assoc] at hw
    change (H * (radial a M x^r * radial b N x^s))^2 ≤ 1 at hw
    rw [←one_div]
    apply (le_div_iff₀ hh).mpr
    rw [mul_comm]
    nlinarith only [hw,sq_nonneg (1-H*(radial a M x^r*radial b N x^s))]
  obtain ⟨F,hd,heval⟩ := exhibit T hk a b hc
  refine ⟨F,hd,?_,?_⟩
  · intro x
    rw [he,prod_pow,heval,same_point]
  intro x hx
  have hu := allocation_upper h hf hg hV T x hx
  rw [heval]
  simp_rw [scaled_row a b hm hn]
  rw [prod_mul_distrib,same_point,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu hh.le).trans_eq (by rw [←mul_assoc,mul_inv_cancel₀ hh.ne',one_mul])

theorem optimum_upper (h : Shape r s z) (hcap : r+s≤k*q)
    {P : ℝ[X]} (hp : UnitPair r s P) :
    (z^loss r s k q)⁻¹ ∈ Tradeoffs.feasible k q P := by
  obtain ⟨T,ht⟩ := loss_attained (plan_exists hcap)
  rw [←ht]
  exact profile_upper h T hp.2.1 hp.2.2.1

end FactorConstruction

/-! ## A real extremal input and all its legal factorizations -/
section ExactCosts
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}


open Polynomial

/-! The real extremal pair. We put the interval parameter t=(x+1)/2. -/

def leftRoot (a : ℝ) := (a-1)/(1+a)
def rightRoot (b : ℝ) := (1-b)/(1+b)
def scale (a b : ℝ) (u v : ℕ) := ((1+a)/2)^u * ((1+b)/2)^v
def amp (a b : ℝ) (u v : ℕ) (x : ℝ) :=
  |A a ((x+1)/2)|^u * |B b ((x+1)/2)|^v
def weight (r s : ℕ) (z : ℝ) := (z^(r*s))⁻¹ * scale (z^s) (z^r) r s
def witness (r s : ℕ) (z : ℝ) : ℝ[X] :=
  (C (weight r s z) * model (leftRoot (z^s)) (rightRoot (z^r)) r s)^2

theorem roots_apart (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    leftRoot a < rightRoot b := by
  have ha' := ha.1
  have hb' := hb.1
  exact (div_neg_of_neg_of_pos (sub_neg.mpr ha.2) (by positivity : 0<1+a)).trans
    (div_pos (sub_pos.mpr hb.2) (by positivity : 0<1+b))

theorem roots_in (ha : 0<a) (hb : 0<b) :
    |leftRoot a|≤1 ∧ |rightRoot b|≤1 := by
  unfold leftRoot rightRoot
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0<1+a),
    abs_of_pos (by positivity : 0<1+b),div_le_one (by positivity),div_le_one (by positivity)]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem scale_pos (ha : 0<a) (hb : 0<b) (u v : ℕ) : 0<scale a b u v := by
  unfold scale
  positivity

theorem weight_pos (h : Shape r s z) : 0 < weight r s z := by
  have hz := h.hz
  exact mul_pos (by positivity) (scale_pos (by positivity) (by positivity) _ _)

theorem amp_eq (ha : 0<a) (hb : 0<b) (u v : ℕ) (x : ℝ) :
    amp a b u v x = scale a b u v *
      (‖(x:ℂ)-(leftRoot a:ℂ)‖^u * ‖(x:ℂ)-(rightRoot b:ℂ)‖^v) := by
  have h1 : A a ((x+1)/2) = (1+a)/2 * (x-leftRoot a) := by
    unfold A leftRoot
    field_simp
    ring
  have h2 : B b ((x+1)/2) = -((1+b)/2 * (x-rightRoot b)) := by
    unfold B rightRoot
    field_simp
    ring
  rw [amp,h1,h2,abs_neg,abs_mul,abs_mul,abs_of_pos (by positivity : 0<(1+a)/2),
    abs_of_pos (by positivity : 0<(1+b)/2),mul_pow,mul_pow,mul_mul_mul_comm,
    ←Complex.ofReal_sub,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,scale]

theorem amp_minus (ha : 0<a) (b : ℝ) (u v : ℕ) : amp a b u v (-1) = a^u := by
  simp [amp,A,B,abs_of_pos ha]

theorem square_eval (a b c x : ℝ) (r s : ℕ) :
    ((C c * model a b r s)^2).eval x =
      (c*(‖(x:ℂ)-(a:ℂ)‖^r * ‖(x:ℂ)-(b:ℂ)‖^s))^2 := by
  rw [eval_pow,eval_mul,eval_C,model_eval,←Complex.ofReal_sub,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    ←abs_pow,←abs_pow,←abs_mul,mul_pow c |(x-a)^r*(x-b)^s| 2,sq_abs,mul_pow]

theorem witness_pair (h : Shape r s z) : Pair r s (witness r s z) := by
  refine ⟨(leftRoot (z^s):ℂ),(rightRoot (z^r):ℂ),weight r s z,weight_pos h,?_⟩
  intro x
  exact square_eval _ _ _ _ _ _

theorem witness_eval (h : Shape r s z) (x : ℝ) :
    (witness r s z).eval x = ((z^(r*s))⁻¹ * amp (z^s) (z^r) r s x)^2 := by
  have hz := h.hz
  rw [amp_eq (by positivity : 0<z^s) (by positivity : 0<z^r),←mul_assoc]
  change _ = (weight r s z * _)^2
  exact square_eval _ _ _ _ _ _

theorem witness_bound (h : Shape r s z) (x : ℝ) (hx : |x|≤1) :
    (witness r s z).eval x≤1 := by
  rw [witness_eval h]
  have hz := h.hz
  have he : amp (z^s) (z^r) r s x ≤ z^(r*s) :=
    profile_bound h (by constructor <;> linarith [abs_le.mp hx])
  have h1 : (z^(r*s))⁻¹ * amp (z^s) (z^r) r s x ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    exact he
  exact pow_le_one₀ (by unfold amp;positivity) h1

theorem witness_at (h : Shape r s z) : (witness r s z).eval (-1) = 1 := by
  have hz := h.hz
  rw [witness_eval h,amp_minus (by positivity),A_full h,inv_mul_cancel₀ (by positivity),one_pow]

theorem witness_split (h : Shape r s z) : Tradeoffs.IntervalSplit (witness r s z) := by
  have hp := powers h
  have hi := roots_in hp.1.1 hp.2.1
  exact ((((Tradeoffs.interval_linear _ hi.1).pow r).mul
    ((Tradeoffs.interval_linear _ hi.2).pow s)).scalar (weight_pos h).ne').pow 2

theorem witness_degree (h : Shape r s z) : (witness r s z).natDegree = 2*(r+s) := by
  rw [witness,natDegree_pow,natDegree_mul (C_ne_zero.mpr (weight_pos h).ne')
    (model_ne _ _ _ _),natDegree_C,zero_add,model_degree]

theorem witness_unit (h : Shape r s z) : UnitPair r s (witness r s z) :=
  ⟨witness_degree h,witness_pair h,witness_bound h,-1,by norm_num,witness_at h⟩

theorem witness_normalized (h : Shape r s z) (he : r+s=k*q) :
    Tradeoffs.Normalized k q (witness r s z) := by
  refine ⟨by rw [witness_degree h,he],?_,(witness_unit h).2.2⟩
  intro x
  rw [witness_eval h]
  positivity

theorem witness_orders (h : Shape r s z) :
    2*r ≤ rootMultiplicity (leftRoot (z^s)) (witness r s z) ∧
    2*s ≤ rootMultiplicity (rightRoot (z^r)) (witness r s z) := by
  have hp := (witness_split h).nonzero
  rw [le_rootMultiplicity_iff hp,le_rootMultiplicity_iff hp,witness,
    Nat.mul_comm 2 r,Nat.mul_comm 2 s,pow_mul,pow_mul (X-C (rightRoot (z^r))),model]
  exact ⟨pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) 2,
    pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) 2⟩

open Polynomial

/-! Every legal exact factorization of an extremal witness induces a plan.
All degrees below the cap are allowed. -/

theorem model_dvd {a b : ℝ} (h : a≠b) (P : ℂ[X]) :
    model (a:ℂ) (b:ℂ) (rootMultiplicity (a:ℂ) P) (rootMultiplicity (b:ℂ) P) ∣ P := by
  have hh : (a:ℂ)≠(b:ℂ) := by exact_mod_cast h
  have cop := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hh))
  exact cop.pow.mul_dvd (pow_rootMultiplicity_dvd P _) (pow_rootMultiplicity_dvd P _)

theorem factor_constant {a b : ℂ} {P : ℂ[X]} (hf : P≠0) (he : model a b u v ∣ P)
    (hd : u+v=P.natDegree) : ∃ c : ℂ, P = C c * model a b u v := by
  obtain ⟨Q,hq⟩ := he
  have hn : model a b u v*Q ≠ 0 := hq ▸ hf
  have hz : Q.natDegree=0 := by
    rw [hq,natDegree_mul (model_ne _ _ _ _) (mul_ne_zero_iff.mp hn).2,model_degree] at hd
    omega
  exact ⟨Q.coeff 0,by rw [mul_comm (C _),←eq_C_of_natDegree_eq_zero hz,hq]⟩

theorem plan_of_exact {P : ℝ[X]} (hp : P≠0) (hd : P.natDegree=2*(r+s))
    (hab : a≠b) (ha : 2*r ≤ rootMultiplicity a P) (hb : 2*s ≤ rootMultiplicity b P)
    (F : Fin k → ℂ[X]) (hc : ∀ i, (F i).natDegree≤q)
    (hf : ∀ x : ℝ, P.eval x=∏ i, ‖(F i).eval (x:ℂ)‖^2) :
    ∃ T : Plan r s k q, ∃ c : Fin k → ℂ, ∀ i,
      F i = C (c i)*model (a:ℂ) (b:ℂ) (T.u i) (T.v i) := by
  obtain ⟨hn,hd',ha'⟩ := PQSP.allocation F P a hp hf
  have hb' := (PQSP.allocation F P b hp hf).2.2
  let u := fun i => rootMultiplicity (a:ℂ) (F i)
  let v := fun i => rootMultiplicity (b:ℂ) (F i)
  have hl : r ≤ ∑ i, u i := by unfold u;omega
  have hr : s ≤ ∑ i, v i := by unfold v;omega
  have hsum : ∑ i, (F i).natDegree = r+s := by omega
  have hdv (i : Fin k) : model (a:ℂ) (b:ℂ) (u i) (v i) ∣ F i := model_dvd hab _
  have hle (i : Fin k) (_ : i∈univ) : u i+v i ≤ (F i).natDegree := by
    rw [←model_degree (a:ℂ) (b:ℂ)]
    exact natDegree_le_of_dvd (hdv i) (hn i)
  have hle' := sum_le_sum hle
  rw [sum_add_distrib] at hle'
  have he : ∑ i, (u i+v i) = ∑ i, (F i).natDegree := by rw [sum_add_distrib];omega
  have hall (i : Fin k) := (sum_eq_sum_iff_of_le hle).mp he i (mem_univ _)
  choose c hc' using fun i => factor_constant (hn i) (hdv i) (hall i)
  exact ⟨⟨u,v,by omega,by omega,fun i => (hall i).trans_le (hc i)⟩,c,hc'⟩

/-- Scaled evaluation of each row of every legal factorization. -/
theorem witness_plan (h : Shape r s z)
    (F : Fin k → ℂ[X]) (hc : ∀ i, (F i).natDegree≤q)
    (hf : ∀ x : ℝ, (witness r s z).eval x=∏ i, ‖(F i).eval (x:ℂ)‖^2) :
    ∃ T : Plan r s k q, ∃ c : Fin k → ℝ, ∀ i (x : ℝ),
      ‖(F i).eval (x:ℂ)‖ = c i * amp (z^s) (z^r) (T.u i) (T.v i) x := by
  have hp := powers h
  have hh := (roots_apart hp.1 hp.2).ne
  obtain ⟨hl,hr⟩ := witness_orders h
  obtain ⟨T,Cs,he⟩ := plan_of_exact (witness_split h).nonzero (witness_degree h) hh hl hr F hc hf
  refine ⟨T,fun i => ‖Cs i‖/scale (z^s) (z^r) (T.u i) (T.v i),?_⟩
  intro i x
  rw [he,eval_mul,eval_C,norm_mul,model_norm,amp_eq hp.1.1 hp.2.1]
  conv_rhs => rw [←mul_assoc]
  rw [div_mul_cancel₀ _ (scale_pos hp.1.1 hp.2.1 _ _).ne']

theorem one_at_minus (h : Shape r s z)
    (F : Fin k → ℂ[X])
    (hf : ∀ x : ℝ, (witness r s z).eval x=∏ i, ‖(F i).eval (x:ℂ)‖^2) :
    (∏ i, ‖(F i).eval ((-1:ℝ):ℂ)‖) = 1 := by
  have he := (hf (-1)).symm.trans (witness_at h)
  rw [prod_pow] at he
  have hn : 0 ≤ ∏ i, ‖(F i).eval ((-1:ℝ):ℂ)‖ := by positivity
  exact (sq_eq_one_iff.mp he).resolve_right (by linarith)

theorem aggregate_scale (h : Shape r s z)
    (F : Fin k → ℂ[X])
    (hf : ∀ x : ℝ, (witness r s z).eval x=∏ i, ‖(F i).eval (x:ℂ)‖^2)
    (T : Plan r s k q) (c : Fin k → ℝ)
    (he : ∀ i (x : ℝ), ‖(F i).eval (x:ℂ)‖ =
      c i * amp (z^s) (z^r) (T.u i) (T.v i) x) :
    (∏ i,c i) * z^(r*s) = 1 := by
  have ht := one_at_minus h F hf
  simp only [he,amp_minus (powers h).1.1] at ht
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,T.left,A_full h] at ht
  exact ht

/-- A maximizing collection of independent endpoints certifies the exact
row product for the induced plan. -/
theorem exact_endpoints (h : Shape r s z)
    (F : Fin k → ℂ[X]) (hc : ∀ i, (F i).natDegree≤q)
    (hf : ∀ x : ℝ, (witness r s z).eval x=∏ i, ‖(F i).eval (x:ℂ)‖^2) :
    ∃ T : Plan r s k q, ∃ x : Fin k → ℝ, (∀ i, |x i|=1) ∧
      (∏ i, ‖(F i).eval (x i:ℂ)‖) = (z^excess T)⁻¹ := by
  obtain ⟨T,c,he⟩ := witness_plan h F hc hf
  obtain ⟨x,hx,hx'⟩ := endpoints h T
  have ht := aggregate_scale h F hf T c he
  refine ⟨T,x,hx,?_⟩
  have hz := h.hz
  simp only [he,amp]
  rw [prod_mul_distrib,hx',←one_div,eq_div_iff (by positivity),mul_assoc,←pow_add,
    Nat.add_comm (paid T),balance]
  exact ht

theorem any_factor_lower (h : Shape r s z)
    (F : Fin k → ℂ[X]) (hc : ∀ i, (F i).natDegree≤q)
    (hf : ∀ x : ℝ, (witness r s z).eval x=∏ i, ‖(F i).eval (x:ℂ)‖^2) :
    ∃ x : Fin k → ℝ, (∀ i, |x i|=1) ∧
      (z^loss r s k q)⁻¹ ≤ ∏ i, ‖(F i).eval (x i:ℂ)‖ := by
  obtain ⟨T,x,hx,hx'⟩ := exact_endpoints h F hc hf
  have hz := h.hz
  exact ⟨x,hx,(inv_anti₀ (by positivity)
    (pow_le_pow_of_le_one hz.le h.h1.le (least_loss T))).trans_eq hx'.symm⟩

open Polynomial

/-! Minima and worst-case lower bounds in the same language as the
existing public proof. -/

theorem feasible_bounded (k q : ℕ) (P : ℝ[X]) : BddBelow (Tradeoffs.feasible k q P) := by
  refine ⟨0,?_⟩
  rintro c ⟨F,_,_,h⟩
  exact le_trans (by positivity) (h (fun _ => 0) (by simp))

theorem two_site_exact (h : Shape r s z) (hcap : r+s≤k*q) :
    IsLeast (Tradeoffs.feasible k q (witness r s z)) (z^loss r s k q)⁻¹ := by
  refine ⟨optimum_upper h hcap (witness_unit h),?_⟩
  rintro c ⟨F,hc,hf,hb⟩
  obtain ⟨x,hx,he⟩ := any_factor_lower h F hc hf
  exact he.trans (hb x fun i => (hx i).le)

/-- Sharp value over all complex pairs with specified counts.
Both the worst input and its least feasible cost are attained. -/
theorem two_site_worst (h : Shape r s z) (hcap : r+s≤k*q) :
    IsGreatest {c : ℝ | ∃ P : ℝ[X], UnitPair r s P ∧
      c=sInf (Tradeoffs.feasible k q P)} (z^loss r s k q)⁻¹ := by
  refine ⟨⟨witness r s z,witness_unit h,(two_site_exact h hcap).csInf_eq.symm⟩,?_⟩
  rintro c ⟨P,hP,rfl⟩
  exact csInf_le (feasible_bounded _ _ _) (optimum_upper h hcap hP)

/-- Closed expression when the smaller count fits one object per row
and those rows can be filled up to the cap. -/
theorem two_site_small (h : Shape r s z) (hr : r≤k) (hq : 1≤q)
    (hcap : r+s≤k*q) (hs : r*q≤r+s) :
    IsLeast (Tradeoffs.feasible k q (witness r s z)) (z^(r*(r+s-r*q)))⁻¹ ∧
    IsGreatest {c : ℝ | ∃ P : ℝ[X], UnitPair r s P ∧
      c=sInf (Tradeoffs.feasible k q P)} (z^(r*(r+s-r*q)))⁻¹ := by
  rw [←small_loss hr hq hcap hs]
  exact ⟨two_site_exact h hcap,two_site_worst h hcap⟩

theorem to_worst_case {P : ℝ[X]} (hk : 2≤k) (hq : 1≤q)
    (hp : Tradeoffs.Normalized k q P) :
    sInf (Tradeoffs.feasible k q P) ≤ Tradeoffs.W k q := by
  let S := {c : ℝ | ∃ P : ℝ[X], Tradeoffs.Normalized k q P ∧ c=sInf (Tradeoffs.feasible k q P)}
  have hm : sInf (Tradeoffs.feasible k q P) ∈ S := ⟨P,hp,rfl⟩
  refine le_csSup ?_ hm
  refine ⟨(2*(q:ℝ))^(734836*k),?_⟩
  rintro c ⟨Q,hQ,rfl⟩
  exact csInf_le (feasible_bounded _ _ _)
    (Tradeoffs.uniform_construction k q hk hq Q hQ.1 hQ.2.1 hQ.2.2.1)

theorem exact_obstruction (h : Shape r s z) (hk : 2≤k) (hq : 1≤q) (he : r+s=k*q) :
    (z^loss r s k q)⁻¹ ≤ Tradeoffs.W k q := by
  have hm := to_worst_case hk hq (witness_normalized h he)
  rwa [(two_site_exact h he.le).csInf_eq] at hm

theorem exact_relative (h : Shape r s z) (hk : 0<k) (he : r+s=k*q)
    (F : Fin k → ℂ[X]) (hd : ∀ i, (F i).natDegree≤q) {ε : ℝ} (hε : ε<1)
    (hf : ∀ x : ℝ, |x|≤1 →
      |(∏ i, ‖(F i).eval (x:ℂ)‖^2) - (witness r s z).eval x| ≤
      ε * (witness r s z).eval x) :
    ∃ x : Fin k → ℝ, (∀ i, |x i|=1) ∧
      Real.sqrt (1-ε)*(z^loss r s k q)⁻¹ ≤ ∏ i, ‖(F i).eval (x i:ℂ)‖ := by
  have hp := witness_normalized h he
  have hz := h.hz
  have ht : 0≤((z^loss r s k q)⁻¹)^k := by positivity
  have hw (G : Fin k → ℂ[X]) (hc : ∀ i,(G i).natDegree≤q)
      (hg : ∀ x : ℝ, (witness r s z).eval x=∏ i, ‖(G i).eval (x:ℂ)‖^2) :
      ∃ x : Fin k → ℝ, (∀ i, |x i|=1) ∧
      ((z^loss r s k q)⁻¹)^k ≤ (∏ i, ‖(G i).eval (x i:ℂ)‖)^k := by
    obtain ⟨x,hx,hb⟩ := any_factor_lower h G hc hg
    exact ⟨x,hx,pow_le_pow_left₀ (by positivity) hb k⟩
  have hh (x : ℝ) (hx : |x|≤1) := hf x hx
  obtain ⟨x,hx,hb⟩ := Tradeoffs.relative_transfer hk (witness_split h) hp.1 ht hw F hd hε
    (fun u hu => by rw [abs_of_nonneg (hp.2.1 u)];exact hh u hu)
  rw [←mul_pow] at hb
  exact ⟨x,hx,(pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp hb⟩

theorem loss_full (h : r+s=k*q) (hr : r≤k) (hq : 1≤q) :
    loss r s k q = q*(r*(k-r)) := by
  have he : r*q≤r+s := by rw [h]; exact Nat.mul_le_mul_right _ hr
  rw [small_loss hr hq h.le he,h,←Nat.sub_mul]
  ac_rfl

theorem full_power (h : r+s=k*q) (hr : r≤k) (hq : 1≤q) (z : ℝ) :
    ((z^loss r s k q)⁻¹)^k = ((z^(r+s))⁻¹)^(r*(k-r)) := by
  rw [loss_full h hr hq,inv_pow,inv_pow,←pow_mul,←pow_mul,h]
  congr 2
  ac_rfl

theorem tuned_base (h : Shape r s z) (hs : r≤s) {ω : ℝ} (hω : Omega ω) :
    2*((r:ℝ)+s)/((r:ℝ)*ω) < (z^(r+s))⁻¹ := by
  have ht := tuning_bound h hs hω
  have hr := h.hr
  have hz := h.hz
  have hw := hω.1
  rw [frac,←mul_div_assoc,lt_div_iff₀ (by positivity)] at ht
  rw [←one_div,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht]

theorem strict_obstruction (h : Shape r s z) (hs : r≤s) (hr : r<k)
    (hq : 1≤q) (he : r+s=k*q) {ω : ℝ} (hω : Omega ω) :
    (2*((r:ℝ)+s)/((r:ℝ)*ω))^((↑(r*(k-r) : ℕ):ℝ)/(k:ℝ)) < (z^loss r s k q)⁻¹ := by
  have hb := tuned_base h hs hω
  have hz := h.hz
  have hu := h.hr
  have hw := hω.1
  have hk : 0<k := by omega
  have hk' : 0<(k:ℝ) := by positivity
  apply lt_of_pow_lt_pow_left₀ k (by positivity)
  rw [full_power he hr.le hq,←Real.rpow_mul_natCast (by positivity),
    div_mul_cancel₀ _ hk'.ne',Real.rpow_natCast]
  exact pow_lt_pow_left₀ hb (by positivity) (Nat.mul_pos hu (by omega : 0<k-r)).ne'

/-- The sharper finite lower bound for any minority count in [1,k-1]
with 2r≤kq. Taking r=floor(k/2) yields the usual exponent. -/
theorem all_counts (hk : 2≤k) (hq : 1≤q) (hr : 0<r) (hrk : r<k)
    (hrd : 2*r≤k*q) {ω : ℝ} (hω : Omega ω) :
    (2*(k:ℝ)*q/((r:ℝ)*ω))^((↑(r*(k-r) : ℕ):ℝ)/(k:ℝ)) < Tradeoffs.W k q := by
  let s := k*q-r
  have hs : r≤s := by unfold s;omega
  have he : r+s=k*q := by unfold s;omega
  obtain ⟨z,h⟩ := shape_exists hr (hr.trans_le hs)
  have hb := strict_obstruction h hs hrk hq he hω
  rw [←Nat.cast_add,he,Nat.cast_mul,←mul_assoc] at hb
  exact hb.trans_le (exact_obstruction h hk hq he)

theorem sharp_worst_case (k q : ℕ) (hk : 2≤k) (hq : 1≤q) {ω : ℝ} (hω : Omega ω) :
    (2*(k:ℝ)*q/((↑(k/2 : ℕ):ℝ)*ω))^((↑(k/2*(k-k/2) : ℕ):ℝ)/(k:ℝ)) <
    Tradeoffs.W k q := by
  have hd := Nat.le_mul_of_pos_right k hq
  exact all_counts hk hq (by omega) (by omega) (by omega) hω

end ExactCosts

/-! ## Classification and certificate interpretation -/
section CostSpectrum
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}


open Polynomial

/-! The complete set of attainable norm products for the real witness.
The points in different slots may be selected independently. -/

def scores (F : Fin k → ℂ[X]) : Set ℝ :=
  {c | ∃ x : Fin k → ℝ, (∀ i, |x i|≤1) ∧ c=∏ i, ‖(F i).eval (x i:ℂ)‖}

def realizes (q : ℕ) (P : ℝ[X]) (F : Fin k → ℂ[X]) : Prop :=
  (∀ i, (F i).natDegree ≤ q) ∧ ∀ x : ℝ, P.eval x=∏ i, ‖(F i).eval (x:ℂ)‖^2

def planMatches (z : ℝ) (T : Plan r s k q) (F : Fin k → ℂ[X]) : Prop :=
  ∀ x : Fin k → ℝ, (∏ i, ‖(F i).eval (x i:ℂ)‖) =
    (z^(r*s))⁻¹ * ∏ i, amp (z^s) (z^r) (T.u i) (T.v i) (x i)

theorem single_row_bound (h : Shape r s z) (hx : |x|≤1) (u v : ℕ) :
    amp (z^s) (z^r) u v x ≤ z^min (s*u) (r*v) := by
  have hp := powers h
  have ht : (x+1)/2 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith [abs_le.mp hx]
  have he := row_bound ⟨abs_nonneg _,abs_A hp.1 ht⟩ ⟨abs_nonneg _,abs_B hp.2 ht⟩
    (profile_bound h ht) u v
  rw [←pow_mul z,Nat.mul_comm (r*s),pow_mul z] at he
  have hz := h.hz
  exact (pow_le_pow_iff_left₀ (by unfold amp;positivity) (by positivity)
    (Nat.mul_pos h.hr h.hs).ne').mp he

theorem scores_exact (h : Shape r s z) (T : Plan r s k q)
    (F : Fin k → ℂ[X]) (hm : planMatches z T F) :
    IsGreatest (scores F) (z^excess T)⁻¹ := by
  have hz := h.hz
  have hv : (z^(r*s))⁻¹*z^paid T = (z^excess T)⁻¹ := by
    rw [←one_div (z^excess T),eq_div_iff (by positivity),mul_assoc,←pow_add,
      Nat.add_comm (paid T),balance,inv_mul_cancel₀ (by positivity)]
  constructor
  · obtain ⟨x,hx,he⟩ := endpoints h T
    refine ⟨x,fun i => (hx i).le,?_⟩
    rw [hm]
    simp only [amp,he,hv]
  rintro c ⟨x,hx,rfl⟩
  rw [hm,←hv,paid,←prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (prod_le_prod
    (fun i _ => by unfold amp;positivity)
    (fun i _ => single_row_bound h (hx i) _ _)) (by positivity)

theorem factors_to_plan (h : Shape r s z) (F : Fin k → ℂ[X])
    (hf : realizes q (witness r s z) F) :
    ∃ T : Plan r s k q, planMatches z T F := by
  obtain ⟨T,c,he⟩ := witness_plan h F hf.1 hf.2
  have ht := aggregate_scale h F hf.2 T c he
  have hz := h.hz
  have hc : ∏ i,c i = (z^(r*s))⁻¹ := by
    rw [←one_div,eq_div_iff (by positivity)]
    exact ht
  refine ⟨T,?_⟩
  intro x
  simp only [he]
  rw [prod_mul_distrib,hc]

theorem plan_to_factors (h : Shape r s z) (T : Plan r s k q) :
    ∃ F : Fin k → ℂ[X], realizes q (witness r s z) F ∧ planMatches z T F := by
  have hk : 0<k := by
    by_contra! hl
    have hk := Nat.eq_zero_of_le_zero hl
    subst k
    have hr := T.left
    simp at hr
    exact h.hr.ne hr
  obtain ⟨F,hd,he⟩ := exhibit T hk (leftRoot (z^s):ℂ) (rightRoot (z^r):ℂ) (weight_pos h)
  refine ⟨F,⟨hd,?_⟩,?_⟩
  · intro x
    rw [witness, square_eval,prod_pow,he,same_point]
  intro x
  have hp := powers h
  rw [he,weight,mul_assoc]
  simp only [amp_eq hp.1.1 hp.2.1]
  conv_rhs => rw [prod_mul_distrib]
  have hs : ∏ i, scale (z^s) (z^r) (T.u i) (T.v i) = scale (z^s) (z^r) r s :=
    same_point T _ _
  rw [hs]

/-- Complete classification of the possible products of sup norms. -/
theorem cost_spectrum (h : Shape r s z) (k q : ℕ) :
    {c : ℝ | ∃ F : Fin k → ℂ[X], realizes q (witness r s z) F ∧ IsGreatest (scores F) c} =
    Set.range (fun T : Plan r s k q => (z^excess T)⁻¹) := by
  ext c
  constructor
  · rintro ⟨F,hf,hc⟩
    obtain ⟨T,hm⟩ := factors_to_plan h F hf
    exact ⟨T,(scores_exact h T F hm).unique hc⟩
  rintro ⟨T,rfl⟩
  obtain ⟨F,hf,hm⟩ := plan_to_factors h T
  exact ⟨F,hf,scores_exact h T F hm⟩

/-- A table of integer costs and two rational signs suffice to certify a
continuous optimum, over all pairs of complex sites with these counts. -/
theorem certified_value (hr : 0<r) (hs : 0<s) (hcap : r+s≤k*q)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hl : test r s x ≤ 0) (hu : 0 ≤ test r s y) :
    ∃ C : ℝ, IsGreatest {c : ℝ | ∃ P : ℝ[X], UnitPair r s P ∧
      c=sInf (Tradeoffs.feasible k q P)} C ∧
      (y^table r s q k r s)⁻¹ ≤ C ∧ C ≤ (x^table r s q k r s)⁻¹ := by
  obtain ⟨z,h⟩ := shape_exists hr hs
  rw [table_exact hcap]
  exact ⟨_,two_site_worst h hcap,cost_bracket h hx hy hl hu _⟩

theorem certified_lower (hr : 0<r) (hs : 0<s) (hk : 2≤k) (hq : 1≤q)
    (he : r+s=k*q) (hy : y ∈ Set.Ioo (0:ℝ) 1) (hu : 0 ≤ test r s y) :
    (y^(q*((r%k)*(k-r%k))))⁻¹ ≤ Tradeoffs.W k q := by
  obtain ⟨z,h⟩ := shape_exists hr hs
  have hz : z ∈ Set.Ioo (0:ℝ) 1 := ⟨h.hz,h.h1⟩
  have h0 : test r s z ≤ 0 := by rw [test_eq hr h.hz,h.eq,sub_self,zero_mul]
  rw [←saturated_loss (by omega : 0<k) hs he]
  exact (cost_bracket h hz hy h0 hu _).1.trans (exact_obstruction h hk hq he)

theorem sample_lower : (10000:ℝ)/1716 ≤ Tradeoffs.W 2 1 := by
  have h := certified_lower (r:=1) (s:=1) (k:=2) (q:=1) (y:=1716/10000)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by constructor <;> norm_num) (by norm_num [test])
  norm_num at h ⊢
  exact h

end CostSpectrum

/-! ## Uniform bounds on the leading approximation -/
section FirstOrder
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}


/-! A quantitative reverse bound. This shows directly how the finite
two-site obstruction approaches its limiting constant. -/

theorem log_lower (hx : 0<x) : 1-x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith only [h]

theorem entropy_lower (hx : 0<x) : x-1 ≤ x*Real.log x := by
  have hh := mul_le_mul_of_nonneg_left (log_lower hx) hx.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ hx.ne'] at hh
  exact hh

theorem log_other (h : Shape r s z) :
    Real.log (z^s) = (1-frac r s) * Real.log (z^(r+s)) := by
  rw [Real.log_pow,Real.log_pow,Nat.cast_add,←mul_assoc,mul_comm (1-frac r s),
    (frac_def h.hr s).2]

theorem first_small (h : Shape r s z) (hs : r≤s) : z^s ≤ frac r s := by
  let θ := frac r s
  have ht : 0<θ := (frac_mem h.hr h.hs).1
  have hn : 0<1-θ := sub_pos.mpr (frac_mem h.hr h.hs).2
  have hz := h.hz
  have hy := Real.log_le_log (by positivity) (crude_tuning h hs).le
  rw [Real.log_div ht.ne' (by norm_num)] at hy
  have h4 : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith only [log2_lo]
  apply (Real.log_le_log_iff (by positivity) ht).mp
  rw [log_other h]
  change (1-θ)*Real.log (z^(r+s)) ≤ Real.log θ
  change Real.log (z^(r+s)) ≤ Real.log θ - Real.log 4 at hy
  linarith only [mul_le_mul_of_nonneg_left hy hn.le,
    mul_le_mul_of_nonneg_left h4 hn.le,entropy_lower ht]

theorem scaled_entropy (ha : 0<a) (ht : θ≤1) (he : a≤θ) :
    -a*Real.log a ≤ θ*(1-Real.log θ) := by
  have hp := ha.trans_le he
  have hd := Real.log_le_sub_one_of_pos (div_pos hp ha)
  rw [Real.log_div hp.ne' ha.ne'] at hd
  have h := mul_le_mul_of_nonneg_left hd ha.le
  rw [mul_sub a (θ/a),mul_div_cancel₀ _ ha.ne'] at h
  linarith only [ha,h,mul_le_mul_of_nonpos_right he (Real.log_nonpos hp.le ht)]

theorem first_error (h : Shape r s z) (hs : r≤s) :
    (1-frac r s)*(z^s-z^(r+s)) ≤ (frac r s)^2*(1-Real.log (frac r s)) := by
  let θ := frac r s
  let a := z^s
  let b := z^r
  have ht : 0<θ := (frac_mem h.hr h.hs).1
  have hn : 0<1-θ := sub_pos.mpr (frac_mem h.hr h.hs).2
  have ha : 0<a := (powers h).1.1
  have hb : 0<b := (powers h).2.1
  have hc := Real.log_le_sub_one_of_pos hb
  have he : (1-θ)*Real.log b = θ*Real.log a := by
    unfold a b θ
    rw [log_other h,power_log h]
    ring
  have hy : z^(r+s)=a*b := by unfold a b;rw [pow_add,mul_comm]
  change (1-θ)*(a-z^(r+s)) ≤ θ^2*(1-Real.log θ)
  rw [hy]
  have hd := scaled_entropy ha (frac_mem h.hr h.hs).2.le (first_small h hs)
  change -a*Real.log a ≤ θ*(1-Real.log θ) at hd
  linarith only [mul_le_mul_of_nonneg_left hc (mul_pos hn ha).le,
    congrArg (fun x : ℝ => a*x) he,mul_le_mul_of_nonneg_left hd ht.le]

theorem tail_error (hy : 0<y) (he : y≤θ/4) (ht : θ≤1/2) :
    -y-θ^2/4 ≤ Real.log (1-y) := by
  have h0 : 0<1-y := by linarith only [ht,he]
  refine le_trans ?_ (log_lower h0)
  have h2 : (1-y)⁻¹ ≤ 1+y+θ^2/4 := by
    rw [inv_le_iff_one_le_mul₀ h0]
    linarith only [mul_le_mul he he hy.le (hy.le.trans he),
      mul_le_mul_of_nonneg_left (show y≤1/2 by linarith) (sq_nonneg θ),
      sq_nonneg θ]
  linarith only [h2]

theorem lower_tuning (h : Shape r s z) :
    frac r s * Real.log (2*z^(r+s)/frac r s) ≥
    frac r s*Real.log (z^r) - frac r s +
    Real.log (1-z^(r+s)) - (1-frac r s)*z^s := by
  have ht := (frac_mem h.hr h.hs).1
  have hn := sub_pos.mpr (frac_mem h.hr h.hs).2
  have ha := (powers h).1
  have hb := (powers h).2
  have ha' := ha.1
  have hb' := hb.1
  have hl := Real.log_le_sub_one_of_pos (show 0<1+z^s by positivity)
  have hu := Real.log_le_log (by positivity) (show 1+z^r ≤ 2 by linarith only [hb.2])
  rw [shape_log h]
  linarith only [entropy_lower hn,mul_le_mul_of_nonneg_left hl hn.le,
    mul_le_mul_of_nonneg_left hu ht.le]

theorem rate_aux (h : Shape r s z) (hs : r≤s) :
    frac r s * (2 * Real.log (frac r s)-4) ≤
      (1-frac r s)*(1+Real.log (2*z^(r+s)/frac r s)+2*z^(r+s)/frac r s) := by
  let θ := frac r s
  let y := z^(r+s)
  have ht : 0<θ := (frac_mem h.hr h.hs).1
  have hz := h.hz
  have hy : 0<y := by unfold y;positivity
  have hc : y≤θ/4 := (crude_tuning h hs).le
  have h1 : θ*Real.log (2*y/θ) ≥ θ*Real.log (z^r)-θ+Real.log (1-y)-(1-θ)*z^s :=
    lower_tuning h
  rw [power_log h] at h1
  have h2 : (1-θ)*(z^s-y) ≤ θ^2*(1-Real.log θ) := first_error h hs
  have h3 := tail_error hy hc (frac_half h.hr hs)
  have h4 : Real.log y = Real.log (2*y/θ)+Real.log θ-Real.log 2 := by
    rw [Real.log_div (by positivity) ht.ne',Real.log_mul (by norm_num) hy.ne']
    ring
  change θ*Real.log (2*y/θ) ≥ θ*(θ*Real.log y)-θ+Real.log (1-y)-(1-θ)*z^s at h1
  rw [h4] at h1
  change θ*(2*Real.log θ-4) ≤ (1-θ)*(1+Real.log (2*y/θ)+2*y/θ)
  apply le_of_mul_le_mul_left _ ht
  rw [←mul_assoc θ (1-θ),mul_comm θ (1-θ),mul_assoc (1-θ),mul_add,mul_div_cancel₀ _ ht.ne']
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hc ht.le,
    mul_le_mul_of_nonneg_left log2_hi (sq_nonneg θ),sq_nonneg θ]

/-- For θ=r/(r+s)≤1/2 and t=2 z^(r+s)/θ the log ratio
log(ω/t) and the gap ω−t have total at most θ(4−2 log θ)/(1−θ). -/
theorem finite_rate (h : Shape r s z) (hs : r≤s) {ω : ℝ} (hω : Omega ω) :
    let θ := frac r s
    let t := 2*z^(r+s)/θ
    0<t ∧ t<ω ∧ 0<Real.log (ω/t) ∧
      Real.log (ω/t) + (ω-t) ≤ θ*(4-2*Real.log θ)/(1-θ) := by
  let θ := frac r s
  let t := 2*z^(r+s)/θ
  have ht : 0<θ := (frac_mem h.hr h.hs).1
  have hn : 0<1-θ := sub_pos.mpr (frac_mem h.hr h.hs).2
  have hz := h.hz
  have hp : 0<t := by unfold t;positivity
  have hu : t<ω := omega_lt hω (sharp_tuning h hs)
  refine ⟨hp,hu,Real.log_pos ((one_lt_div hp).mpr hu),?_⟩
  change Real.log (ω/t)+(ω-t) ≤ θ*(4-2*Real.log θ)/(1-θ)
  rw [Real.log_div hω.1.ne' hp.ne',le_div_iff₀ hn]
  have he : θ*(2*Real.log θ-4) ≤ (1-θ)*(1+Real.log t+t) := rate_aux h hs
  linarith only [he,congrArg (fun z : ℝ => (1-θ)*z) hω.2]

end FirstOrder

/-! ## A strict finite correction with a two-sided error -/
section SecondOrder
open Finset
variable {r s k q d : ℕ} {z x y a b u v δ θ : ℝ}

/-! Auxiliary scalar estimates behind the two-term correction. -/

open Real

theorem omega_small {ω : ℝ} (hω : Omega ω) : ω < 3/10 := by
  have h0 := log_le_sub_one_of_pos (show (0:ℝ)<5/6 by norm_num)
  have h1 : log (10/3) < 13/10 := by
    rw [show (10/3:ℝ)=2^2*(5/6) by norm_num,
      log_mul (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat]
    linarith only [h0,log_two_lt_d9]
  by_contra! h
  have h2 := log_le_log (by norm_num) h
  rw [show (3/10:ℝ)=(10/3)⁻¹ by norm_num,log_inv] at h2
  linarith only [hω.2,h1,h2,h]

theorem log_gap (hy : 0<y) (hh : y≤3/40) : 103/40 ≤ -log y := by
  have h0 := le_log_one_add_of_nonneg (show (0:ℝ)≤2/3 by norm_num)
  have h1 := log_le_log hy hh
  rw [show (3/40:ℝ)=(2^3*(1+2/3))⁻¹ by norm_num,log_inv,
    log_mul (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat] at h1
  linarith only [h0,h1,log_two_gt_d9]

theorem log_add_lower (hx : 0≤x) : x-x^2/2 ≤ log (1+x) := by
  refine le_trans ?_ (le_log_one_add_of_nonneg hx)
  rw [le_div_iff₀ (by positivity)]
  linarith only [show 0≤x^3 by positivity]

theorem log_sub_lower (hx : 0≤x) (hu : x<1) : x+x^2/2 ≤ -log (1-x) := by
  rcases hx.eq_or_lt with he|hx
  · rw [←he];norm_num
  have h0 := sub_pos.mpr hu
  have h2 : 0<2-x := by linarith
  have h := le_log_one_add_of_nonneg (show 0 ≤ x/(1-x) by positivity)
  have he : 1+x/(1-x)=(1-x)⁻¹ := by field_simp
  have he' : 2*(x/(1-x))/(x/(1-x)+2)=2*x/(2-x) := by field_simp;ring
  rw [he,he',log_inv] at h
  refine le_trans ?_ h
  rw [le_div_iff₀ (by linarith)]
  linarith only [show 0≤x^3 by positivity]

theorem log_symmetric (hx : 1≤x) : log x ≤ (x-x⁻¹)/2 := by
  have h0 := zero_lt_one.trans_le hx
  have hh := self_le_sinh_iff.mpr (log_nonneg hx)
  rw [sinh_eq,exp_neg,exp_log h0] at hh
  exact hh

theorem log_add_upper (hx : 0≤x) : log (1+x) ≤ x-x^2/(2*(1+x)) := by
  refine (log_symmetric (show 1≤1+x by linarith)).trans_eq ?_
  field_simp
  ring

theorem log_sub_upper (hx : 0≤x) (hu : x<1) : -log (1-x) ≤ x+x^2/(2*(1-x)) := by
  have h0 := sub_pos.mpr hu
  rw [←log_inv]
  refine (log_symmetric (one_le_inv₀ h0 |>.mpr (sub_le_self _ hx))).trans_eq ?_
  rw [inv_inv]
  field_simp
  ring

def entropy (x : ℝ) := 1+(1-x)*log (1-x)/x

theorem entropy_window (hx : 0<x) (hu : x≤1/2) :
    x/2 ≤ entropy x ∧ entropy x ≤ x/2 + x^2/3 := by
  have h0 : 0<1-x := by linarith
  have he : 0<2-x := by linarith
  have h1 : -log (1-x) ≤ x+x^2/(2*(1-x)) := log_sub_upper hx.le (by linarith)
  have h2 := le_log_one_add_of_nonneg (show 0 ≤ x/(1-x) by positivity)
  have heq : 1+x/(1-x)=(1-x)⁻¹ := by field_simp
  have heq' : 2*(x/(1-x))/(x/(1-x)+2)=2*x/(2-x) := by field_simp;ring
  rw [heq,heq',log_inv,div_le_iff₀ he] at h2
  unfold entropy
  constructor
  · rw [←sub_le_iff_le_add',le_div_iff₀ hx]
    field_simp at h1
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  rw [←le_sub_iff_add_le',div_le_iff₀ hx]
  apply le_of_mul_le_mul_right _ he
  linarith only [mul_le_mul_of_nonneg_left h2 h0.le,
    mul_le_mul_of_nonneg_left hu (show 0≤x^3 by positivity)]

theorem exp_neg_quad (hx : 0≤x) : exp (-(x/2)) ≤ 1-x/2+x^2/8 := by
  have hh := quadratic_le_exp_of_nonneg (show 0≤x/2 by positivity)
  have hc : 0≤1-x/2+x^2/8 := by linarith only [sq_nonneg (x-2)]
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right hh hc,show 0≤x^4 by positivity]

theorem cosh_quadratic (hx : 0≤x) : 1+x^2/2 ≤ cosh x := by
  have h := self_le_sinh_iff.mpr (show 0≤x/2 by positivity)
  have e := cosh_sq' (x/2)
  have he := cosh_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at he
  linarith only [e,he,pow_le_pow_left₀ (by positivity) h 2]

theorem log_cosh_window {δ : ℝ} (hx : 0<x) (hu : x≤1/2) (hd : 103/40*x≤δ) :
    3/4*x^2 < log (cosh (δ/2)) ∧ log (cosh (δ/2)) ≤ δ^2/8 := by
  have h0 : 0≤δ/2 := by linarith
  constructor
  · let a := (103/40*x/2)^2/2
    have ha : 0≤a := by unfold a;positivity
    have h1 : 1+a ≤ cosh (δ/2) := by
      refine le_trans ?_ (cosh_quadratic h0)
      unfold a
      linarith only [pow_le_pow_left₀ (by positivity : 0≤103/40*x/2)
        (show 103/40*x/2≤δ/2 by linarith only [hd]) 2]
    refine lt_of_lt_of_le ?_ ((le_log_one_add_of_nonneg ha).trans (log_le_log (by positivity) h1))
    rw [lt_div_iff₀ (by positivity)]
    unfold a
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hu 2) (sq_nonneg x),
      sq_pos_of_pos hx]
  have h1 := log_le_log (cosh_pos _) (cosh_le_exp_half_sq (δ/2))
  rw [log_exp] at h1
  linarith only [h1]

open Real

/-- x is the minority share, xu² the first endpoint height, xv² the
product of endpoint heights, and δ is minus log of the second height. -/
structure Layer (x u v δ : ℝ) : Prop where
  hx : 0<x
  half : x≤1/2
  hv : 0<v
  hv' : v≤2/5
  hvu : v≤u
  hu' : u≤3/4
  gap : 103/40*x≤δ
  ratio : v=u*exp (-(δ/2))

def H (x u v : ℝ) := (-log (1-x*v^2)+(1-x)*log (1+x*u^2))/x
def shifted (x u v : ℝ) := 2*u*v*exp (-(x/2))
def defect (x u v δ : ℝ) := log (cosh (δ/2)) - (entropy x-x/2)
    + H x u v - shifted x u v

theorem y_small (h : Layer x u v δ) : x*v^2≤x/5 ∧ x*v^2<1 := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.hv.le h.hv' 2) h.hx.le
  constructor <;> linarith only [hh,h.half,h.hx]

theorem a_small (h : Layer x u v δ) : x*u^2≤3*x/5 := by
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (h.hv.le.trans h.hvu) h.hu' 2) h.hx.le,h.hx]

theorem coeff_bound (h : Layer x u v δ) :
    u+(u+v)*(u^2+v^2)/2 ≤ 7/6 := by
  have hu := h.hv.le.trans h.hvu
  have hh : u+v ≤ 23/20 := by linarith only [h.hu',h.hv']
  have hm : u^2+v^2 ≤ 289/400 := by
    linarith only [pow_le_pow_left₀ hu h.hu' 2,pow_le_pow_left₀ h.hv.le h.hv' 2]
  linarith only [mul_le_mul hh hm (by positivity) (by norm_num),h.hu']

theorem product_bound (h : Layer x u v δ) : 2*u*v ≤ 3/5 := by
  linarith only [mul_le_mul h.hu' h.hv' h.hv.le (by norm_num)]

theorem H_lower (h : Layer x u v δ) :
    u^2+v^2 - x*u^2 - x*(u^2-v^2)*(u^2+v^2)/2 ≤ H x u v := by
  have hx := h.hx
  have h1 : 0≤1-x := by linarith only [h.half]
  have hh := log_sub_lower (by positivity) (y_small h).2
  have hu := log_add_lower (show 0≤x*u^2 by positivity)
  rw [H,le_div_iff₀ hx]
  linarith only [hh,mul_le_mul_of_nonneg_left hu h1,show 0≤x^3*u^4 by positivity]

theorem H_residual_lower (h : Layer x u v δ) :
    -(49/144+3/40)*x^2 ≤ H x u v - shifted x u v := by
  have hx := h.hx
  have hu := h.hv.trans_le h.hvu
  have hv := h.hv
  have hm := mul_le_mul_of_nonneg_left (coeff_bound h)
    (mul_nonneg hx.le (sub_nonneg.mpr h.hvu))
  have he := mul_le_mul_of_nonneg_left (exp_neg_quad hx.le) (show 0≤2*u*v by positivity)
  unfold shifted
  linarith only [H_lower h,hm,he,mul_le_mul_of_nonneg_right (product_bound h) (sq_nonneg x),
    sq_nonneg (u-v-7/12*x)]

theorem reciprocal_gap (h : Layer x u v δ) :
    1/(1-x*v^2) - (1-x)/(1+x*u^2) ≤ 2*x := by
  have hx := h.hx
  have h1 := sub_pos.mpr (y_small h).2
  have h2 : 0<1+x*u^2 := by positivity
  have h3 : 1/(1-x*v^2) ≤ 1+2*x/5 := by
    rw [div_le_iff₀ h1]
    linarith only [(y_small h).1,
      mul_le_mul_of_nonneg_left (show x*v^2≤1/2 by linarith only [(y_small h).1,h.half]) hx.le]
  have h4 : 1-8*x/5 ≤ (1-x)/(1+x*u^2) := by
    rw [le_div_iff₀ h2]
    linarith only [a_small h,show 0≤x^2*u^2 by positivity]
  linarith only [h3,h4]

theorem fourth_gap (h : Layer x u v δ) :
    v^4/(1-x*v^2) - (1-x)*u^4/(1+x*u^2) ≤ x/16 := by
  have hh : 0≤1-x := by linarith only [h.half]
  have hx := h.hx
  have hd : 0<1+x*u^2 := by positivity
  have hp := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.hv.le h.hvu 4) hh) hd.le
  have he := mul_le_mul_of_nonneg_left (reciprocal_gap h) (show 0≤v^4 by positivity)
  rw [mul_sub,←mul_div_assoc,←mul_div_assoc,mul_one,mul_comm (v^4) (1-x)] at he
  have hb : v^4 ≤ 1/32 := by linarith only [pow_le_pow_left₀ h.hv.le h.hv' 4]
  linarith only [hp,he,mul_le_mul_of_nonneg_right hb hx.le]

theorem H_upper (h : Layer x u v δ) :
    H x u v ≤ u^2+v^2 - x*u^2 + x^2/32 := by
  have hx := h.hx
  have hh : 0≤1-x := by linarith only [h.half]
  have hv := log_sub_upper (by positivity) (y_small h).2
  have hu := log_add_upper (show 0≤x*u^2 by positivity)
  have he := mul_le_mul_of_nonneg_left (fourth_gap h) (sq_nonneg x)
  rw [H,div_le_iff₀ hx]
  have e1 : (x*v^2)^2/(2*(1-x*v^2)) = x^2*(v^4/(1-x*v^2))/2 := by simp only [div_eq_mul_inv,mul_inv_rev];ring
  have e2 : (1-x)*((x*u^2)^2/(2*(1+x*u^2))) =
      x^2*((1-x)*u^4/(1+x*u^2))/2 := by simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [e1] at hv
  have hu' := mul_le_mul_of_nonneg_left hu hh
  rw [mul_sub,e2] at hu'
  linarith only [hv,hu',he]

theorem scaled_gap (h : Layer x u v δ) : (u-v)^2 ≤ 9*δ^2/64 := by
  have hu := (h.hv.trans_le h.hvu).le
  have hd : 0≤δ := by linarith only [h.gap,h.hx]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-(δ/2))) hu
  rw [←h.ratio] at hh
  have he : u-v ≤ 3*δ/8 := by
    linarith only [hh,mul_le_mul_of_nonneg_right h.hu' hd]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr h.hvu) he 2).trans_eq (by ring)

theorem H_residual_upper (h : Layer x u v δ) :
    H x u v - shifted x u v ≤ 9*δ^2/64+x^2/32 := by
  have hx := h.hx
  have hu := h.hv.trans_le h.hvu
  have hv := h.hv
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(x/2))) (show 0≤2*u*v by positivity)
  unfold shifted
  linarith only [H_upper h,scaled_gap h,he,mul_nonneg (mul_pos hx hu).le (sub_nonneg.mpr h.hvu)]

theorem defect_window (h : Layer x u v δ) :
    0 < defect x u v δ ∧ defect x u v δ ≤ 9*δ^2/32 := by
  have hh := log_cosh_window h.hx h.half h.gap
  have he := entropy_window h.hx h.half
  unfold defect
  constructor
  · linarith only [hh.1,he.2,H_residual_lower h,sq_nonneg x]
  have hb := pow_le_pow_left₀ (by linarith only [h.hx] : 0≤2*x)
    (show 2*x ≤ δ by linarith only [h.hx,h.gap]) 2
  linarith only [hh.2,he.1,H_residual_upper h,hb,sq_nonneg δ]

open Real

theorem omega_at_least {ω : ℝ} (hω : Omega ω) : 1/4 < ω := by
  apply omega_lt hω
  rw [show (1/4:ℝ)=(2^2)⁻¹ by norm_num,log_inv,log_pow,Nat.cast_ofNat]
  linarith only [log2_lo]

theorem endpoint_small (h : Shape r s z) (hs : r≤s) :
    z^s ≤ 9/16 * frac r s := by
  let x := frac r s
  have hx : 0<x := (frac_mem h.hr h.hs).1
  have hu : x≤1/2 := frac_half h.hr hs
  have hn : 0<1-x := by linarith only [hu]
  have ha := (powers h).1.1
  have hb := (powers h).2.1
  have hy := small_pow h.hz h.h1 (Nat.add_pos_left h.hr s)
  have hz := h.hz
  have he := shape_log h
  rw [log_div (by positivity) hx.ne',log_mul (by norm_num) hy.1.ne',
    show z^(r+s)=z^s*z^r by rw [pow_add,mul_comm],log_mul ha.ne' hb.ne'] at he
  have hd : log (z^s/x) ≤ -2/3 := by
    rw [log_div ha.ne' hx.ne']
    apply le_of_mul_le_mul_left _ hx
    have hm : z^s*z^r ∈ Set.Ioo (0:ℝ) 1 := ⟨mul_pos ha hb,product_lt_one (powers h).1 (powers h).2⟩
    have hh := log_nonpos (sub_nonneg.mpr hm.2.le) (sub_le_self _ hm.1.le)
    have hd := log_nonneg (show 1≤1+z^r by linarith only [hb])
    have hg := log_nonneg (show 1≤1+z^s by linarith only [ha])
    change x * (log 2 + (log (z^s)+log (z^r)) - log x) =
      x*(log 2+log (z^r)-log (1+z^r))+(1-x)*log (1-x)+log (1-z^s*z^r)-
      (1-x)*log (1+z^s) at he
    linarith only [he,hh,mul_nonneg hx.le hd,mul_nonneg hn.le hg,
      entropy_estimate hx hu,mul_le_mul_of_nonneg_left hu hx.le]
  have hh : -2/3 ≤ log (9/16) := by
    rw [show (9/16:ℝ)=((4/3)^2)⁻¹ by norm_num,log_inv,log_pow,Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (show (0:ℝ)<4/3 by norm_num)]
  exact (div_le_iff₀ hx).mp ((log_le_log_iff (div_pos ha hx) (by norm_num)).mp (hd.trans hh))

theorem endpoint_product (h : Shape r s z) (hs : r≤s) :
    z^(r+s) ≤ 3/20 * frac r s := by
  obtain ⟨ω,hω⟩ := omega_exists
  linarith only [tuning_bound h hs hω,
    mul_le_mul_of_nonneg_right (omega_small hω).le (frac_mem h.hr h.hs).1.le]

theorem exp_square (δ : ℝ) : (exp (-(δ/2)))^2 = exp (-δ) := by
  rw [sq,←exp_add]
  congr 1
  ring

theorem layer_of_shape (h : Shape r s z) (hs : r≤s) :
    ∃ u v : ℝ, Layer (frac r s) u v (-log (z^r)) ∧
      frac r s * u^2 = z^s ∧ frac r s * v^2 = z^(r+s) := by
  let x := frac r s
  let u := √(z^s/x)
  let v := √(z^(r+s)/x)
  let δ := -log (z^r)
  have hx : 0<x := (frac_mem h.hr h.hs).1
  have hh : x≤1/2 := frac_half h.hr hs
  have hz := h.hz
  have hu : 0<u := by unfold u;positivity
  have hv : 0<v := by unfold v;positivity
  have hu' : u^2=z^s/x := Real.sq_sqrt (by positivity)
  have hv' : v^2=z^(r+s)/x := Real.sq_sqrt (by positivity)
  have he1 : x*u^2=z^s := by rw [hu',mul_div_cancel₀ _ hx.ne']
  have he2 : x*v^2=z^(r+s) := by rw [hv',mul_div_cancel₀ _ hx.ne']
  have hy : z^(r+s) ≤ 3/20*x := endpoint_product h hs
  refine ⟨u,v,⟨hx,hh,hv,?_,?_,?_,?_,?_⟩,he1,he2⟩
  · apply (pow_le_pow_iff_left₀ hv.le (by norm_num) (by decide : 2≠0)).mp
    rw [hv',div_le_iff₀ hx]
    linarith only [hy,hx]
  · apply (pow_le_pow_iff_left₀ hv.le hu.le (by decide : 2≠0)).mp
    rw [hv',hu']
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hz.le h.h1.le (by omega)) hx.le
  · apply (pow_le_pow_iff_left₀ hu.le (by norm_num) (by decide : 2≠0)).mp
    rw [hu',div_le_iff₀ hx]
    have ht : z^s ≤ 9/16*x := endpoint_small h hs
    linarith only [ht]
  · have hl := log_gap (show 0<z^(r+s) by positivity) (by linarith only [hy,hh])
    rw [power_log h]
    change 103/40*x ≤ -(x*log (z^(r+s)))
    linarith only [mul_le_mul_of_nonneg_left hl hx.le]
  · apply (sq_eq_sq₀ hv.le (by positivity)).mp
    rw [mul_pow,exp_square,neg_neg,exp_log (by positivity),hu',hv',pow_add]
    ring

theorem cosh_log (hb : 0<b) :
    log 2 + log b - log (1+b) = -(-log b/2) - log (cosh (-log b/2)) := by
  let t := -log b/2
  have e : 1+b=2*exp (-t)*cosh t := by
    rw [cosh_eq]
    have hv : exp (-t)*exp t=1 := by rw [←exp_add,neg_add_cancel,exp_zero]
    have hw : exp (-t)*exp (-t)=b := by
      rw [←exp_add,show -t+ -t=log b by unfold t;ring,exp_log hb]
    linarith only [hv,hw]
  rw [e,log_mul (by positivity) (cosh_pos _).ne',log_mul (by positivity) (exp_pos _).ne',log_exp]
  unfold t
  ring

theorem corrected_log (h : Shape r s z) (hl : Layer (frac r s) u v (-log (z^r)))
    (ha : frac r s * u^2 = z^s) (hy : frac r s * v^2 = z^(r+s)) :
    log (2*z^(r+s)/frac r s) =
      -(-log (z^r)/2)-log (cosh (-log (z^r)/2))+
      entropy (frac r s)-1-H (frac r s) u v := by
  have ht := hl.hx
  unfold entropy H
  rw [ha,hy]
  apply mul_left_cancel₀ ht.ne'
  rw [shape_log h,cosh_log (powers h).2.1]
  field_simp
  ring

theorem shifted_log (hl : Layer x u v δ) (hy : x*v^2=y) :
    log (shifted x u v) = log (2*y/x)+(δ-x)/2 := by
  have hv := hl.hv
  have hu := hv.trans_le hl.hvu
  have hx := hl.hx
  have he : 2*y/x = 2*v^2 := by rw [←hy];field_simp;ring
  have hv' : log v = log u + (-(δ/2)) := by
    conv_lhs => rw [hl.ratio]
    rw [log_mul hu.ne' (exp_pos _).ne',log_exp]
  rw [he,shifted,log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by positivity) hv.ne',
    log_mul (by norm_num) hu.ne',log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [hv']

open Real

theorem defect_shift (h : Shape r s z) (hl : Layer (frac r s) u v (-log (z^r)))
    (ha : frac r s * u^2=z^s) (hy : frac r s * v^2=z^(r+s)) :
    defect (frac r s) u v (-log (z^r)) =
      -1 - log (shifted (frac r s) u v) - shifted (frac r s) u v := by
  unfold defect
  linarith only [corrected_log h hl ha hy,shifted_log hl hy]

theorem shape_defect (h : Shape r s z) (hs : r≤s) {ω : ℝ} (hω : Omega ω) :
    let x := frac r s
    let t := 2*z^(r+s)/x
    let δ := -log (z^r)
    (δ-x)/2 < log (ω/t) ∧ log (ω/t) ≤ (δ-x)/2 + 9*δ^2/32 := by
  obtain ⟨u,v,hl,ha,hy⟩ := layer_of_shape h hs
  have hh := defect_window hl
  rw [defect_shift h hl ha hy] at hh
  have hu : 0<u := hl.hv.trans_le hl.hvu
  have hv := hl.hv
  have hp : 0<shifted (frac r s) u v := by unfold shifted;positivity
  have hg : shifted (frac r s) u v < ω := omega_lt hω (by linarith only [hh.1])
  have hh' := log_lt_log hp hg
  have hz := h.hz
  have hx := hl.hx
  dsimp only
  rw [log_div hω.1.ne' (by positivity)]
  constructor <;> linarith only [hh.2,hg,hh',hω.2,shifted_log hl hy]

theorem H_crude (h : Layer x u v δ) (hy : x*v^2 ≤ 3/20*x) :
    H x u v ≤ 1/6 + (1-x)*(9/16) := by
  have hx := h.hx
  have hu : u^2 ≤ 9/16 := by
    linarith only [pow_le_pow_left₀ (h.hv.le.trans h.hvu) h.hu' 2]
  have ht := sub_pos.mpr (y_small h).2
  have hv : -log (1-x*v^2) ≤ x/6 := by
    have he := log_lower ht
    have hb : (1-x*v^2)⁻¹ ≤ 1+x/6 := by
      rw [inv_le_iff_one_le_mul₀ ht]
      linarith only [hy,mul_le_mul_of_nonneg_left
        (show x*v^2 ≤ 1/10 by linarith only [hy,h.half]) hx.le]
    linarith only [he,hb]
  have he : log (1+x*u^2) ≤ x*(9/16) := by
    linarith only [log_le_sub_one_of_pos (show 0<1+x*u^2 by positivity),
      mul_le_mul_of_nonneg_left hu hx.le]
  rw [H,div_le_iff₀ hx]
  linarith only [hv,mul_le_mul_of_nonneg_left he (by linarith only [h.half] : 0≤1-x)]

theorem shape_crude (h : Shape r s z) (hs : r≤s) {ω : ℝ} (hω : Omega ω) :
    log (ω/(2*z^(r+s)/frac r s)) ≤ -log (z^r)+1/2-frac r s := by
  obtain ⟨u,v,hl,ha,hy⟩ := layer_of_shape h hs
  have hm := H_crude hl (by rw [hy]; exact endpoint_product h hs)
  have he := corrected_log h hl ha hy
  rw [←cosh_log (powers h).2.1] at he
  have hz := h.hz
  have hx := hl.hx
  have hu := (entropy_window hx hl.half).1
  have hb := (powers h).2
  have hh := log_le_log (by positivity) (show 1+z^r ≤ 2 by linarith only [hb.2])
  rw [log_div hω.1.ne' (by positivity)]
  linarith only [hm,he,hu,hh,hx,omega_at_least hω,hω.2]

def leading (x ω : ℝ) := log (2/(ω*x))
def corrected (x ω : ℝ) := (2*leading x ω - x)/(2-x)

theorem lead_gap (hx : 0<x) (hu : x≤1/2) {ω : ℝ} (hω : Omega ω) :
    1/2 < leading x ω := by
  have hw := hω.1
  have hh : 2≤2/(ω*x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul (omega_small hω).le hu hx.le (by norm_num)]
  exact lt_of_lt_of_le (by linarith only [log2_lo])
    (log_le_log (by norm_num : (0:ℝ)<2) hh)

theorem ratio_eq (hx : 0<x) (hy : 0<y) {ω : ℝ} (hω : Omega ω) :
    log (ω/(2*y/x)) = -log y-leading x ω := by
  have hw := hω.1
  unfold leading
  rw [log_div hw.ne' (by positivity),log_div (by positivity) hx.ne',
    log_div (by positivity) (by positivity),log_mul (by norm_num) hy.ne',
    log_mul hw.ne' hx.ne']
  ring

theorem leading_upper (h : Shape r s z) (hs : r≤s) {ω : ℝ} (hω : Omega ω) :
    -log (z^(r+s)) ≤ 2*leading (frac r s) ω := by
  have ht := (frac_mem h.hr h.hs).1
  have hh := frac_half h.hr hs
  have hz := h.hz
  have h1 := shape_crude h hs hω
  rw [ratio_eq ht (by positivity) hω,power_log h] at h1
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (frac_mem h.hr h.hs).2)
  linarith only [h1,mul_le_mul_of_nonneg_left (lead_gap ht hh hω).le
    (show 0 ≤ 1-2*frac r s by linarith only [hh])]

theorem logarithmic_window (h : Shape r s z) (hs : r≤s) {ω : ℝ} (hω : Omega ω) :
    let x := frac r s
    corrected x ω < -log (z^(r+s)) ∧
      -log (z^(r+s)) ≤ corrected x ω + 3/2*(x*leading x ω)^2 := by
  let x := frac r s
  let y := z^(r+s)
  have hx : 0<x := (frac_mem h.hr h.hs).1
  have hh : x≤1/2 := frac_half h.hr hs
  have hn : 0<2-x := by linarith only [hh]
  have hz := h.hz
  have hy : 0<y := by unfold y;positivity
  have hv : y<1 := (small_pow h.hz h.h1 (Nat.add_pos_left h.hr s)).2
  have he := shape_defect h hs hω
  dsimp only at he
  rw [ratio_eq hx hy hω,power_log h] at he
  change (-(x*log y)-x)/2 < -log y-leading x ω ∧
    -log y-leading x ω ≤ (-(x*log y)-x)/2 + 9*(-(x*log y))^2/32 at he
  have hb : -log y ≤ 2*leading x ω := leading_upper h hs hω
  have hl := log_nonpos hy.le hv.le
  have hc := pow_le_pow_left₀ (mul_nonneg hx.le (neg_nonneg.mpr hl))
    (mul_le_mul_of_nonneg_left hb hx.le) 2
  change corrected x ω < -log y ∧ -log y ≤ corrected x ω + 3/2*(x*leading x ω)^2
  unfold corrected
  constructor
  · rw [div_lt_iff₀ hn]
    linarith only [he.1]
  rw [←sub_le_iff_le_add,le_div_iff₀ hn]
  linarith only [he.2,hc,mul_le_mul_of_nonneg_right hh (sq_nonneg (x*leading x ω))]

end SecondOrder

/-! ## The corrected obstruction for W and an exact small case -/
section NormUnits
open Finset
variable {r s k q d u v : ℕ} {z x y a b p h θ : ℝ}


open Polynomial Real

/-! Corrected worst-case lower bound, directly in continuous norm units. -/

theorem log_cost (h : Shape r s z) (d : ℕ) :
    log ((z^d)⁻¹) = (d:ℝ)/((r:ℝ)+s) * (-log (z^(r+s))) := by
  have hr := h.hr
  have hn : (0:ℝ)<r+s := by positivity
  rw [log_inv,log_pow,log_pow,Nat.cast_add]
  field_simp
  ring

theorem corrected_value (h : Shape r s z) (hs : r≤s) (hcap : r+s≤k*q)
    {ω : ℝ} (hω : Omega ω) :
    let x := frac r s
    let E := (table r s q k r s:ℝ)/((r:ℝ)+s)
    let C := sInf (Tradeoffs.feasible k q (witness r s z))
    E * corrected x ω ≤ log C ∧
      log C ≤ E * (corrected x ω + 3/2*(x*leading x ω)^2) := by
  dsimp only
  rw [(two_site_exact h hcap).csInf_eq,table_exact hcap,log_cost h]
  have hh := logarithmic_window h hs hω
  exact ⟨mul_le_mul_of_nonneg_left hh.1.le (by positivity),
    mul_le_mul_of_nonneg_left hh.2 (by positivity)⟩

theorem full_ratio (he : r+s=k*q) (hk : 0<k) (hq : 1≤q) (hr : r≤k) :
    (loss r s k q:ℝ)/((r:ℝ)+s) = (↑(r*(k-r) : ℕ):ℝ)/(k:ℝ) := by
  rw [loss_full he hr hq,←Nat.cast_add,he,Nat.cast_mul,Nat.cast_mul]
  have h1 : 0<(q:ℝ) := by positivity
  have h2 : 0<(k:ℝ) := by positivity
  field_simp
  ring

theorem corrected_obstruction (h : Shape r s z) (hs : r≤s)
    (he : r+s=k*q) (hk : 0<k) (hq : 1≤q) (hr : r<k)
    {ω : ℝ} (hω : Omega ω) :
    exp (((↑(r*(k-r) : ℕ):ℝ)/(k:ℝ))*corrected (frac r s) ω) < (z^loss r s k q)⁻¹ := by
  have hz := h.hz
  have hr' := Nat.mul_pos h.hr (show 0<k-r by omega)
  apply (log_lt_log_iff (exp_pos _) (by positivity)).mp
  rw [log_exp,log_cost h,full_ratio he hk hq hr.le]
  exact mul_lt_mul_of_pos_left (logarithmic_window h hs hω).1
    (div_pos (by exact_mod_cast hr') (by positivity))

theorem corrected_worst_case (hk : 2≤k) (hq : 1≤q) (hr : 0<r) (hrk : r<k)
    (hrd : 2*r≤k*q) {ω : ℝ} (hω : Omega ω) :
    exp (((↑(r*(k-r) : ℕ):ℝ)/(k:ℝ))*corrected ((r:ℝ)/((k:ℝ)*q)) ω) <
      Tradeoffs.W k q := by
  let s := k*q-r
  have hs : r≤s := by unfold s;omega
  have he : r+s=k*q := by unfold s;omega
  obtain ⟨z,h⟩ := shape_exists hr (hr.trans_le hs)
  have hb := corrected_obstruction h hs he (by omega) hq hrk hω
  rw [frac,←Nat.cast_add,he,Nat.cast_mul k q] at hb
  exact hb.trans_le (exact_obstruction h hk hq he)

theorem corrected_balanced (k q : ℕ) (hk : 2≤k) (hq : 1≤q) {ω : ℝ} (hω : Omega ω) :
    exp (((↑(k/2*(k-k/2) : ℕ):ℝ)/(k:ℝ))*corrected ((↑(k/2 : ℕ):ℝ)/((k:ℝ)*q)) ω) <
      Tradeoffs.W k q := by
  have hd := Nat.le_mul_of_pos_right k hq
  exact corrected_worst_case hk hq (by omega) (by omega) (by omega) hω

/-- Exact calibrated check on the smallest full problem. -/
theorem first_shape : Shape 1 1 (3-2*√2) := by
  have h1 := sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have h2 := sqrt_nonneg (2:ℝ)
  have h0 : 0<3-2*√2 := by nlinarith only [h1,h2]
  refine ⟨by decide,by decide,h0,by nlinarith only [h1,h2],?_⟩
  have e : (1-(3-2*√2)*(3-2*√2))/(1+(3-2*√2)) = 1-(3-2*√2) := by
    rw [div_eq_iff (by positivity)]
    ring
  simp only [rhs,topA,topB,pow_one,one_mul]
  rw [mul_div_assoc (frac 1 1),mul_div_assoc (1-frac 1 1),e]
  norm_num [frac]
  nlinarith only [h1]

theorem linear_profile {F : ℂ[X]} (hf : F.natDegree=1) :
    ∃ a : ℂ, ∃ c : ℝ, 0<c ∧ ∀ x : ℝ, ‖F.eval (x:ℂ)‖ = c * ‖(x:ℂ)-a‖ := by
  obtain ⟨a,ha,b,hb⟩ := natDegree_eq_one.mp hf
  refine ⟨-(b/a),‖a‖,norm_pos_iff.mpr ha,?_⟩
  intro x
  rw [←hb,eval_add,eval_mul,eval_C,eval_X,eval_C,←norm_mul,sub_neg_eq_add,
    mul_add,mul_div_cancel₀ _ ha]

theorem first_pair {P : ℝ[X]} (hp : Tradeoffs.Normalized 2 1 P) : UnitPair 1 1 P := by
  have ha : (2*(1:ℝ))^(734836*2) ∈ Tradeoffs.feasible 2 1 P := by
    simpa only [Nat.cast_one] using
      (show (2*(↑(1:ℕ):ℝ))^(734836*2) ∈ Tradeoffs.feasible 2 1 P from
        Tradeoffs.uniform_construction 2 1 (by decide) (by decide) P hp.1 hp.2.1 hp.2.2.1)
  obtain ⟨F,hc,hf,_⟩ := ha
  have hn : P≠0 := by
    intro hh
    have he := hp.1
    rw [hh,natDegree_zero] at he
    omega
  have hd := (PQSP.allocation F P 0 hn hf).2.1
  rw [Fin.sum_univ_two,hp.1] at hd
  have hu := hc 0
  have hv := hc 1
  obtain ⟨a,c,hc',he⟩ := linear_profile (F:=F 0) (by omega)
  obtain ⟨b,d,hd',he'⟩ := linear_profile (F:=F 1) (by omega)
  refine ⟨hp.1,⟨a,b,c*d,mul_pos hc' hd',?_⟩,hp.2.2⟩
  intro x
  rw [hf,Fin.prod_univ_two,he,he',pow_one,pow_one,←mul_pow,mul_mul_mul_comm]

theorem first_exact : Tradeoffs.W 2 1 = 3+2*√2 := by
  let z := 3-2*√2
  have h : Shape 1 1 z := first_shape
  have hv : (z^loss 1 1 2 1)⁻¹ = 3+2*√2 := by
    have hh := h.hz
    rw [saturated_loss (by decide) (by decide) (by decide)]
    change (z^1)⁻¹ = _
    rw [pow_one,←one_div,div_eq_iff hh.ne']
    unfold z
    nlinarith only [sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  rw [←hv]
  refine le_antisymm ?_ (exact_obstruction h (by decide) (by decide) (by decide))
  have hp : Tradeoffs.Normalized 2 1 (witness 1 1 z) := witness_normalized h rfl
  refine csSup_le ⟨_,witness 1 1 z,hp,rfl⟩ ?_
  rintro c ⟨P,hP,rfl⟩
  exact csInf_le (feasible_bounded _ _ _) (optimum_upper h (by decide) (first_pair hP))

end NormUnits

/-! ## Strict monotonicity and the exact saturated envelope -/
section Envelope
open Real
variable {L u v a b x y ω : ℝ}

/-! Monotonicity at the tuned solution. Symmetric differences of the
softplus function avoid higher derivatives. -/

def soft (x : ℝ) := log (1+exp (-x))
def logistic (x : ℝ) := 1/(1+exp x)
def mirror (L x : ℝ) := soft x-soft (L-x)
def mirrorSlope (L x : ℝ) := -logistic x-logistic (L-x)

theorem soft_deriv {f : ℝ → ℝ} {a x : ℝ} (hf : HasDerivAt f a x) :
    HasDerivAt (fun t => soft (f t)) (-a * logistic (f x)) x := by
  refine (((hasDerivAt_const x (1:ℝ)).add hf.neg.exp).log (by positivity)).congr_deriv ?_
  rw [logistic,exp_neg]
  have hp := exp_pos (f x)
  field_simp
  ring

theorem mirror_deriv (L x : ℝ) : HasDerivAt (mirror L) (mirrorSlope L x) x := by
  refine ((soft_deriv (hasDerivAt_id' x)).sub (soft_deriv ((hasDerivAt_id' x).const_sub L))).congr_deriv ?_
  unfold mirrorSlope
  ring

theorem logistic_pair (L a : ℝ) :
    logistic a+logistic (L-a) = (2+(exp a+exp (L-a)))/(1+exp L+(exp a+exp (L-a))) := by
  have he : exp L = exp a * exp (L-a) := by rw [←exp_add,add_sub_cancel]
  unfold logistic
  field_simp
  rw [he]
  ring

theorem mirror_mono (hL : 0≤L) (ha : a≤b) (hb : b≤L/2) :
    mirrorSlope L a ≤ mirrorSlope L b := by
  have e : exp (L-b)*exp b = exp (L-a)*exp a := by
    rw [←exp_add,←exp_add,sub_add_cancel,sub_add_cancel]
  have he : exp a+exp (L-a) ≥ exp b+exp (L-b) := by
    apply le_of_mul_le_mul_right _ (exp_pos a)
    have hi := exp_le_exp.mpr ha
    have hj := exp_le_exp.mpr (show a≤L-b by linarith only [ha,hb])
    linarith only [e,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]
  have h1 := sub_nonneg.mpr (one_le_exp hL)
  unfold mirrorSlope
  rw [sub_eq_add_neg (-logistic a),sub_eq_add_neg (-logistic b),←neg_add,←neg_add,neg_le_neg_iff,logistic_pair,logistic_pair,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg h1 (sub_nonneg.mpr he)]

theorem mirror_chord (hL : 0<L) (hu : 0<u) (he : u<L/2) :
    (mirror L u)*(L/2) ≤ mirror L 0*(L/2-u) := by
  have hc : Continuous (mirror L) := continuous_iff_continuousAt.mpr
    (fun x => (mirror_deriv L x).continuousAt)
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope (mirror L) (mirrorSlope L) hu
    hc.continuousOn (fun t _ => mirror_deriv L t)
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope (mirror L) (mirrorSlope L) he
    hc.continuousOn (fun t _ => mirror_deriv L t)
  have hm := mirror_mono hL.le (ha.2.trans hb.1).le hb.2.le
  have h0 : mirror L (L/2) = 0 := by
    rw [mirror,show L-L/2=L/2 by ring,sub_self]
  rw [ea,eb,h0,sub_zero,div_le_div_iff₀ hu (sub_pos.mpr he)] at hm
  linarith only [hm]

theorem soft_gap (hL : 0<L) (hx : 0<x) (hh : x<1/2) :
    soft (x*L) - soft ((1-x)*L) ≤ (1-2*x)*log 2 := by
  have h1 : 0≤soft L := log_nonneg (le_add_of_nonneg_right (exp_pos _).le)
  have h0 : mirror L 0 ≤ log 2 := by
    have e : soft 0 = log 2 := by norm_num [soft]
    rw [mirror,e,sub_zero]
    linarith
  have ha := mirror_chord hL (mul_pos hx hL)
    (by linarith only [mul_lt_mul_of_pos_right hh hL] : x*L<L/2)
  have hb := mul_le_mul_of_nonneg_right h0
    (by linarith only [mul_lt_mul_of_pos_right hh hL] : 0≤L/2-x*L)
  rw [mirror,show L-x*L=(1-x)*L by ring] at ha
  apply le_of_mul_le_mul_right _ hL
  linarith only [ha,hb]

theorem logistic_diff (hu : 0≤u) (h : u≤v) :
    (v-u)*logistic v ≤ 2*(logistic u-logistic v) := by
  have e : (v-u)*exp u ≤ exp v-exp u := by
    have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (v-u)) (exp_pos u).le
    rw [add_mul,←exp_add,sub_add_cancel] at h1
    linarith only [h1]
  unfold logistic
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : (v-u)*(1+exp u) ≤ 2*(exp v-exp u) := by
    linarith only [e,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (one_le_exp hu))]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0≤1+exp v by positivity)]

theorem universal_logistic (hω : Omega ω) (v : ℝ) : v*logistic v ≤ ω := by
  have hw := hω.1
  have e : v-ω ≤ ω*exp v := by
    have h0 := add_one_le_exp (v+log ω)
    rw [exp_add,exp_log hw] at h0
    linarith only [h0,hω.2]
  rw [logistic,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith only [e]

theorem logistic_gap (hL : 2≤L) (hx : 0<x) (hh : x<1/2) (hω : Omega ω) :
    (1-x)*L*logistic ((1-x)*L) - x*L*logistic (x*L) ≤ (1-2*x)*ω := by
  let u := x*L
  let v := (1-x)*L
  have hp : 0<L := by linarith
  have hu : 0<u := mul_pos hx hp
  have he : u≤v := mul_le_mul_of_nonneg_right (by linarith) hp.le
  have hm := logistic_diff hu.le he
  have hv : 0≤logistic v := by unfold logistic;positivity
  have h1 : 0≤logistic u-logistic v := by
    linarith only [hm,mul_nonneg (sub_nonneg.mpr he) hv]
  have h2 : (v-u)*logistic v ≤ L*(logistic u-logistic v) :=
    hm.trans (mul_le_mul_of_nonneg_right hL h1)
  change v*logistic v - u*logistic u ≤ _
  have h3 := mul_le_mul_of_nonneg_left h2 hu.le
  have h4 := mul_le_mul_of_nonneg_left (universal_logistic hω v)
    (by linarith only [hh] : 0≤1-2*x)
  have e : u+v=L := by unfold u v;ring
  have e' : v-u=(1-2*x)*L := by unfold u v;ring
  apply le_of_mul_le_mul_left _ hp
  linarith only [h3,mul_le_mul_of_nonneg_left h4 hp.le,
    congrArg (fun y : ℝ => y*(v*logistic v)) e',
    congrArg (fun y : ℝ => y*(u*logistic v)) e,
    congrArg (fun y : ℝ => y*(v*logistic v)) e]

/-- Logarithmic residual in minority share x and scale L. -/
def residual (L x : ℝ) :=
  log (1-exp (-L)) + x*log x + (1-x)*log (1-x) -
    x*soft (x*L) - (1-x)*soft ((1-x)*L)+x*(1-x)*L

def slopeAt (L x : ℝ) :=
  log x - log (1-x) + (1-2*x)*L -
    (soft (x*L)-soft ((1-x)*L)) -
    ((1-x)*L*logistic ((1-x)*L)-x*L*logistic (x*L))

theorem residual_deriv (L : ℝ) (hx : 0<x) (hx' : x<1) :
    HasDerivAt (residual L) (slopeAt L x) x := by
  have a := hasDerivAt_id' x
  have b := a.const_sub 1
  have hc := (hasDerivAt_const x (log (1-exp (-L)))).add (a.mul (a.log hx.ne'))
  have hd := hc.add (b.mul (b.log (sub_pos.mpr hx').ne'))
  have he := hd.sub (a.mul (soft_deriv (a.mul_const L)))
  have hf := he.sub (b.mul (soft_deriv (b.mul_const L)))
  refine (hf.add ((a.mul b).mul_const L)).congr_deriv ?_
  have hp := sub_pos.mpr hx'
  unfold slopeAt
  field_simp
  ring

theorem entropy_comparison (hx : 0<x) (hh : x<1/2) :
    log (1-x)-log x ≤ (1-2*x)*(-log x+1+x) := by
  have h0 : 0<1-x := by linarith
  have h1 : 0≤1-2*x := by linarith
  have h2 : 1-2*x<1 := by linarith
  have h3 := log_sub_upper h1 h2
  rw [sub_sub_cancel,log_mul (by norm_num) hx.ne'] at h3
  have h4 : (-(log 2+log x)-(1-2*x)) * (2*(2*x)) ≤ (1-2*x)^2 := by
    apply (le_div_iff₀ (by positivity)).mp
    linarith only [h3]
  have h5 := log_le_sub_one_of_pos (show 0<2*(1-x) by positivity)
  rw [log_mul (by norm_num) h0.ne'] at h5
  linarith only [h4,h5,h1,mul_le_mul_of_nonneg_left log2_lo h1]

theorem log_comparison (hx : 0<x) (h : x≤y) (hy : y≤1) :
    -log y+y ≤ -log x+x := by
  have hh := hx.trans_le h
  have h0 := log_le_sub_one_of_pos (div_pos hx hh)
  rw [log_div hx.ne' hh.ne'] at h0
  have h1 : x/y ≤ 1+x-y := by
    rw [div_le_iff₀ hh]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]
  linarith only [h0,h1]

theorem lead_refined (hx : 0<x) (hh : x≤1/2) (hω : Omega ω) :
    -log x+1+x+ω+log 2 ≤ corrected x ω := by
  have hw := hω.1
  have e : leading x ω = -log x+1+ω+log 2 := by
    rw [leading,log_div (by norm_num) (by positivity),log_mul hw.ne' hx.ne']
    linarith only [hω.2]
  have h1 := log_le_sub_one_of_pos (show 0<2*x by positivity)
  rw [log_mul (by norm_num) hx.ne'] at h1
  have h2 : 3-x ≤ leading x ω := by
    linarith only [e,h1,hh,omega_at_least hω,log2_lo]
  have h3 : -log x+1+x+ω+log 2 = leading x ω+x := by rw [e]; ring
  rw [h3,corrected,le_div_iff₀ (by linarith only [hh])]
  linarith only [mul_le_mul_of_nonneg_left h2 hx.le]

theorem slope_pos (hx : 0<x) (h : x≤y) (hy : y<1/2) (hω : Omega ω)
    (hL : corrected x ω < L) : 0<slopeAt L y := by
  have hp := hx.trans_le h
  have hl := (lead_refined hx (h.trans hy.le) hω).trans_lt hL
  have hn := log_comparison hx h (by linarith only [hy])
  have hu : 2 ≤ L := by
    have hx' := log_le_log hx (h.trans hy.le)
    rw [show (1/2:ℝ)=2⁻¹ by norm_num,log_inv] at hx'
    linarith only [hl,hx',log2_lo,omega_at_least hω,hx]
  have hm := mul_lt_mul_of_pos_left hl (show 0<1-2*y by linarith only [hy])
  have hb := mul_le_mul_of_nonneg_left hn (show 0≤1-2*y by linarith only [hy])
  unfold slopeAt
  linarith only [hm,hb,entropy_comparison hp hy,soft_gap (by linarith only [hu] : 0<L) hp hy,
    logistic_gap hu hp hy hω]

theorem residual_rises (hx : 0<x) (h : x<y) (hy : y≤1/2) (hω : Omega ω)
    (hL : corrected x ω < L) : residual L x < residual L y := by
  have hc : ContinuousOn (residual L) (Set.Icc x y) := by
    intro t ht
    exact (residual_deriv _ (hx.trans_le ht.1)
      ((ht.2.trans hy).trans_lt (by norm_num))).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (residual L) (slopeAt L) h hc
    (fun u hu => residual_deriv _ (hx.trans hu.1)
      (hu.2.trans (hy.trans_lt (by norm_num))))
  have hh := slope_pos hx ht.1.le (ht.2.trans_le hy) hω hL
  rw [he] at hh
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp hh)

theorem soft_anti (h : x≤y) : soft y ≤ soft x :=
  log_le_log (by positivity) (add_le_add (le_refl 1) (exp_le_exp.mpr (neg_le_neg h)))

theorem residual_mono (hx : 0<x) (hx' : x<1) {L' : ℝ} (hL : 0<L)
    (h : L≤L') : residual L x ≤ residual L' x := by
  have hh := sub_pos.mpr hx'
  have hl := exp_lt_one_iff.mpr (neg_neg_of_pos hL)
  have hm := log_le_log (sub_pos.mpr hl)
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg h)) (1:ℝ))
  unfold residual
  linarith only [hm,mul_le_mul_of_nonneg_left
      (soft_anti (mul_le_mul_of_nonneg_left h hx.le)) hx.le,
    mul_le_mul_of_nonneg_left (soft_anti (mul_le_mul_of_nonneg_left h hh.le)) hh.le,
    mul_le_mul_of_nonneg_left h (mul_pos hx hh).le]

variable {r s m n k q : ℕ} {z w : ℝ}

theorem residual_zero (h : Shape r s z) :
    residual (-log (z^(r+s))) (frac r s) = 0 := by
  let x := frac r s
  let L := -log (z^(r+s))
  have hz := h.hz
  have hx : 0<x := (frac_mem h.hr h.hs).1
  have ha : exp (-(x*L)) = z^r := by
    rw [show -(x*L)=log (z^r) by rw [power_log h];unfold x L;ring]
    exact exp_log (by positivity)
  have hb : exp (-((1-x)*L)) = z^s := by
    rw [show -((1-x)*L)=log (z^s) by rw [log_other h];unfold x L;ring]
    exact exp_log (by positivity)
  have he := shape_log h
  rw [log_div (by positivity) hx.ne',log_mul (by norm_num) (by positivity),
    power_log h] at he
  change residual L x = 0
  rw [residual,soft,soft,ha,hb,show exp (-L)=z^(r+s) by unfold L;rw [neg_neg,exp_log (by positivity)]]
  unfold x L
  linarith only [he]

/-- With a smaller minority fraction the logarithmic cost scale increases
strictly. The total degrees in the comparison need not be equal. -/
theorem shape_mono (h : Shape r s z) (h' : Shape m n w) (h1 : frac r s < frac m n)
    (h2 : m≤n) : -log (w^(m+n)) < -log (z^(r+s)) := by
  obtain ⟨ω,hω⟩ := omega_exists
  have ht := frac_half h'.hr h2
  have hrs : r≤s := by
    have hh := (div_le_iff₀ (by have hr := h.hr;positivity : (0:ℝ)<r+s)).mp
      (h1.le.trans ht)
    have hle : (r:ℝ)≤s := by linarith only [hh]
    exact_mod_cast hle
  have hm := residual_rises (frac_mem h.hr h.hs).1 h1 ht hω
    (logarithmic_window h hrs hω).1
  by_contra! hh
  have hp : 0 < -log (z^(r+s)) := by
    have hp := small_pow h.hz h.h1 (Nat.add_pos_left h.hr s)
    exact neg_pos.mpr (log_neg hp.1 hp.2)
  have hu := residual_mono (frac_mem h'.hr h'.hs).1 (frac_mem h'.hr h'.hs).2 hp hh
  rw [residual_zero h] at hm
  rw [residual_zero h'] at hu
  exact (not_le.mpr hm) hu

theorem equal_size_mono (h : Shape r s z) (h' : Shape m n w)
    (he : r+s=m+n) (h1 : r≤m) (h2 : m≤n) : z ≤ w := by
  rcases h1.eq_or_lt with h1|h1
  · obtain rfl : r=m := h1
    obtain rfl : s=n := by omega
    exact (shape_unique h h').le
  have hu : frac r s < frac m n := by
    have hm := h'.hr
    rw [frac,frac,←Nat.cast_add,←Nat.cast_add,he]
    exact div_lt_div_of_pos_right (by exact_mod_cast h1) (by positivity)
  have hm := shape_mono h h' hu h2
  rw [he,neg_lt_neg_iff] at hm
  have hn := h'.hr
  have hz := h.hz
  have hw := h'.hz
  exact (lt_of_pow_lt_pow_left₀ (m+n) (by positivity) ((log_lt_log_iff
    (by positivity) (by positivity)).mp hm)).le

open Polynomial Finset

/-! Exact envelope over all saturated counts. -/

def tuned (r s : ℕ) : ℝ :=
  if h : 0<r ∧ 0<s then Classical.choose (shape_exists h.1 h.2) else 1

theorem tuned_shape (hr : 0<r) (hs : 0<s) : Shape r s (tuned r s) := by
  rw [tuned,dif_pos (show 0<r ∧ 0<s from ⟨hr,hs⟩)]
  exact Classical.choose_spec (shape_exists hr hs)

def pairCost (k q r : ℕ) := (tuned r (k*q-r) ^ (q*(r*(k-r))))⁻¹

def pairCosts (k q : ℕ) : Set ℝ :=
  {c | ∃ r s : ℕ, 0<r ∧ 0<s ∧ r+s=k*q ∧
    ∃ P : ℝ[X], UnitPair r s P ∧ c=sInf (Tradeoffs.feasible k q P)}

theorem reverse_pair {P : ℝ[X]} (hp : UnitPair r s P) : UnitPair s r P := by
  obtain ⟨hd,⟨a,b,c,hc,he⟩,hh⟩ := hp
  refine ⟨by rw [hd,Nat.add_comm r s],⟨b,a,c,hc,?_⟩,hh⟩
  intro x
  rw [he,mul_comm (‖(x:ℂ)-a‖^r)]

theorem minority {c : ℝ} (hc : c ∈ pairCosts k q) :
    ∃ r s : ℕ, 0<r ∧ r≤s ∧ r+s=k*q ∧
      ∃ P : ℝ[X], UnitPair r s P ∧ c=sInf (Tradeoffs.feasible k q P) := by
  obtain ⟨r,s,hr,hs,he,P,hp,hh⟩ := hc
  rcases le_total r s with h|h
  · exact ⟨r,s,hr,h,he,P,hp,hh⟩
  exact ⟨s,r,hs,h,by omega,P,reverse_pair hp,hh⟩

theorem small_tuned (_hk : 2≤k) (hq : 1≤q) (hm : m∈Icc 1 (k/2)) :
    Shape m (k*q-m) (tuned m (k*q-m)) := by
  have he := mem_Icc.mp hm
  have hd := Nat.le_mul_of_pos_right k hq
  exact tuned_shape he.1 (by omega)

theorem pairCost_one (hk : 2≤k) (hq : 1≤q) (hm : m∈Icc 1 (k/2)) :
    1 ≤ pairCost k q m := by
  have h := small_tuned hk hq hm
  have hz := h.hz
  exact (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hz.le h.h1.le)

theorem pairCost_member (hk : 2≤k) (hq : 1≤q) (hm : m∈Icc 1 (k/2)) :
    pairCost k q m ∈ pairCosts k q := by
  have h := small_tuned hk hq hm
  have he := mem_Icc.mp hm
  have hd := Nat.le_mul_of_pos_right k hq
  have hn : m+(k*q-m)=k*q := by omega
  refine ⟨m,k*q-m,h.hr,h.hs,hn,_,witness_unit h,?_⟩
  rw [(two_site_exact h hn.le).csInf_eq,loss_full hn (by omega) hq]
  rfl

theorem fold_count (hk : 0<k) (r : ℕ) :
    let b := r%k
    let m := min b (k-b)
    m≤r ∧ m≤k/2 ∧ b*(k-b)=m*(k-m) := by
  have hb := Nat.mod_lt r hk
  have he := Nat.mod_le r k
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  rcases le_total (r%k) (k-r%k) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,show k-(k-r%k)=r%k by omega,Nat.mul_comm]

theorem reduce_counts (hk : 2≤k) (hq : 1≤q) {c : ℝ} (hc : c ∈ pairCosts k q) :
    ∃ m∈Icc 1 (k/2), c ≤ pairCost k q m := by
  obtain ⟨r,s,hr,hrs,he,P,hp,rfl⟩ := minority hc
  obtain ⟨z,h⟩ := shape_exists hr (hr.trans_le hrs)
  have hb := csInf_le (feasible_bounded _ _ _) (optimum_upper h he.le hp)
  rw [saturated_loss (by omega : 0<k) h.hs he] at hb
  let m := min (r%k) (k-r%k)
  have hm : m≤r ∧ m≤k/2 ∧ (r%k)*(k-r%k)=m*(k-m) := fold_count (by omega) r
  rw [hm.2.2] at hb
  by_cases hz : m=0
  · rw [hz,Nat.zero_mul,Nat.mul_zero,pow_zero,inv_one] at hb
    have h1 : 1∈Icc 1 (k/2) := mem_Icc.mpr (by omega)
    exact ⟨1,h1,hb.trans (pairCost_one hk hq h1)⟩
  have h1 : m∈Icc 1 (k/2) := mem_Icc.mpr (by omega)
  have ht := small_tuned hk hq h1
  have hu := equal_size_mono ht h (by omega) hm.1 hrs
  have h0 := ht.hz
  exact ⟨m,h1,hb.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le hu _))⟩

def twoSiteCost (k q : ℕ) (hk : 2≤k) :=
  (Icc 1 (k/2)).sup' (show (Icc 1 (k/2)).Nonempty from ⟨1,mem_Icc.mpr (by omega)⟩)
    (pairCost k q)

/-- No omitted multiplicity or complex site can exceed this finite maximum. -/
theorem all_saturated_pairs (hk : 2≤k) (hq : 1≤q) :
    IsGreatest (pairCosts k q) (twoSiteCost k q hk) := by
  have hn : (Icc 1 (k/2)).Nonempty := ⟨1,mem_Icc.mpr (by omega)⟩
  obtain ⟨m,hm,e⟩ := exists_mem_eq_sup' hn (pairCost k q)
  constructor
  · rw [twoSiteCost,e]
    exact pairCost_member hk hq hm
  intro c hc
  obtain ⟨r,hr,hb⟩ := reduce_counts hk hq hc
  exact hb.trans (le_sup' (pairCost k q) hr)

end Envelope

end ExactPair
end
