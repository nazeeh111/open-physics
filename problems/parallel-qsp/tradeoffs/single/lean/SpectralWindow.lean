import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Root placement for a spectral window

All prices here use squared moduli. A row with counts a and b has
q-a-b additional zeros at the origin. We keep the state law and
the polynomial calculations separate.
-/

noncomputable section
open Finset
namespace SpectralWindow

variable {q a b t : ℕ} {x y : ℝ}

def w (q a b : ℕ) (x : ℝ) : ℝ :=
  (x^2)^(q-(a+b)) * ((1-x)^2)^a * ((1+x)^2)^b

def peak (q a b : ℕ) : ℝ :=
  sSup (w q a b '' Set.Icc (-1:ℝ) 1)

theorem row_nonneg (q a b : ℕ) (x : ℝ) : 0 ≤ w q a b x := by
  unfold w
  positivity

theorem row_continuous (q a b : ℕ) : Continuous (w q a b) := by
  unfold w
  fun_prop

theorem row_max (q a b : ℕ) :
    ∃ z ∈ Set.Icc (-1:ℝ) 1, w q a b z = peak q a b ∧
      ∀ x ∈ Set.Icc (-1:ℝ) 1, w q a b x ≤ peak q a b := by
  let s := Set.Icc (-1:ℝ) 1
  have h : s.Nonempty := ⟨1, by constructor <;> norm_num⟩
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn h (row_continuous q a b).continuousOn
  have ep : peak q a b = w q a b z := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm hv
  exact ⟨z,hz,ep.symm,fun _ hx => (hm hx).trans_eq ep.symm⟩

theorem row_le_peak (q a b : ℕ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    w q a b x ≤ peak q a b := by
  obtain ⟨_,_,_,hle⟩ := row_max q a b
  exact hle _ hx

theorem peak_pos (q a b : ℕ) : 0 < peak q a b := by
  have hp : 0 < w q a b (1/2) := by
    unfold w
    norm_num
  exact hp.trans_le (row_le_peak q a b (by constructor <;> norm_num))

theorem row_reflect (q a b : ℕ) (x : ℝ) : w q a b (-x) = w q b a x := by
  unfold w
  rw [neg_sq, sub_neg_eq_add, ← sub_eq_add_neg, Nat.add_comm a b]
  ring

theorem row_zero (q : ℕ) (x : ℝ) : w q 0 0 x = (x^2)^q := by simp [w]

theorem row_pair (q : ℕ) (x : ℝ) :
    w q 1 1 x = (x^2)^(q-2) * (1-x^2)^2 := by
  simp only [w, one_pow, pow_one, Nat.reduceAdd]
  ring

theorem square_range (hx : x ∈ Set.Icc (-1:ℝ) 1) : x^2 ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]

theorem peak_zero (q : ℕ) : peak q 0 0 = 1 := by
  obtain ⟨z,hz,he,hu⟩ := row_max q 0 0
  have h := hu 1 (by constructor <;> norm_num)
  rw [row_zero,one_pow,one_pow] at h
  refine le_antisymm ?_ h
  rw [← he,row_zero]
  exact pow_le_one₀ (sq_nonneg z) (square_range hz)

theorem peak_eq_zero_side (q a : ℕ) : peak q a 0 = 4^a := by
  obtain ⟨z,hz,he,hu⟩ := row_max q a 0
  have h := hu (-1) (by constructor <;> norm_num)
  norm_num [w] at h
  refine le_antisymm ?_ h
  rw [←he]
  simp only [w,Nat.add_zero,pow_zero,mul_one]
  calc
    _ ≤ 1*4^a := mul_le_mul (pow_le_one₀ (sq_nonneg z) (square_range hz))
      (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [hz.1,hz.2,square_range hz]) _)
      (by positivity) zero_le_one
    _ = _ := one_mul _

theorem peak_reflect (q a b : ℕ) : peak q a b = peak q b a := by
  have h (a b : ℕ) : peak q a b ≤ peak q b a := by
    obtain ⟨z,hz,he,_⟩ := row_max q a b
    rw [← he,← row_reflect]
    exact row_le_peak _ _ _ ⟨by linarith [hz.2],by linarith [hz.1]⟩
  exact le_antisymm (h a b) (h b a)

/-! The maxima of x^(2(q-r)) (1-x²)^r, including both r=1 and r=2. -/

def v (q r : ℕ) : ℝ := 1 - (r:ℝ)/q
def cap (q r : ℕ) : ℝ := v q r ^ (q-r) * (1-v q r)^r

theorem v_identity (q r : ℕ) (h : 0 < q) :
    (q:ℝ)*v q r = (q:ℝ) - r ∧ (q:ℝ)*(1-v q r) = r := by
  have hp : (q:ℝ) ≠ 0 := by positivity
  unfold v
  constructor <;> field_simp

theorem v_bounds (h : t ≤ q) (ht : 0 < t) :
    0 ≤ v q t ∧ v q t < 1 := by
  have hp : 0 < q := ht.trans_le h
  have hp' : (0:ℝ) < q := by positivity
  have ht' : (0:ℝ) < t := by positivity
  have le : (t:ℝ) ≤ q := by exact_mod_cast h
  unfold v
  exact ⟨sub_nonneg.mpr ((div_le_one hp').mpr le),sub_lt_self _ (by positivity)⟩

theorem v_pos (h : t < q) : 0 < v q t := by
  have hp : 0 < q := Nat.zero_lt_of_lt h
  have hp' : (0:ℝ) < q := by positivity
  exact sub_pos.mpr ((div_lt_one hp').mpr (by exact_mod_cast h))

theorem weighted_bound {m n : ℕ} {u r s : ℝ}
    (hu : 0 < u) (hv : u < 1) (hr : 0 < r) (hs : 0 < s) (sum : r+s=1)
    (h1 : (m:ℝ) = ((m:ℝ)+n)*u) (h2 : (n:ℝ) = ((m:ℝ)+n)*(1-u)) :
    r^m * s^n ≤ u^m * (1-u)^n := by
  have hv' := sub_pos.mpr hv
  have l := Real.log_le_sub_one_of_pos (div_pos hr hu)
  have k := Real.log_le_sub_one_of_pos (div_pos hs hv')
  rw [Real.log_div hr.ne' hu.ne'] at l
  rw [Real.log_div hs.ne' hv'.ne'] at k
  have ll := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) m)
  have kk := mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) n)
  have l1 : (m:ℝ) * (r/u-1) = ((m:ℝ)+n)*(r-u) := by
    calc
      _ = ((m:ℝ)+n)*u*(r/u-1) := congrArg (·*(r/u-1)) h1
      _ = _ := by field_simp; ring
  have k1 : (n:ℝ) * (s/(1-u)-1) = ((m:ℝ)+n)*(s-(1-u)) := by
    calc
      _ = ((m:ℝ)+n)*(1-u)*(s/(1-u)-1) := congrArg (·*(s/(1-u)-1)) h2
      _ = _ := by field_simp; ring
  rw [l1] at ll
  rw [k1] at kk
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  linarith only [ll,kk,congrArg (fun w : ℝ => ((m:ℝ)+n)*w) sum]

theorem cap_upper (h : t ≤ q) (ht : 0 < t) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    x^(q-t) * (1-x)^t ≤ cap q t := by
  have hv := v_bounds h ht
  have hu := sub_pos.mpr hv.2
  have hp : 0 < q := ht.trans_le h
  unfold cap
  rcases h.eq_or_lt with he | hlt
  · subst t
    simp only [v,Nat.sub_self,pow_zero,one_mul,div_self (show (q:ℝ) ≠ 0 by positivity),
               sub_self,sub_zero,one_pow]
    exact pow_le_one₀ (sub_nonneg.mpr h1) (by linarith)
  have pos := v_pos hlt
  rcases hx.eq_or_lt with he | hx'
  · rw [←he,zero_pow (Nat.sub_pos_of_lt hlt).ne',zero_mul]
    positivity
  rcases h1.eq_or_lt with he | h1'
  · rw [he,sub_self,zero_pow ht.ne',mul_zero]
    positivity
  have hv1 := v_identity q t hp
  refine weighted_bound pos hv.2 hx' (sub_pos.mpr h1') (by ring) ?_ ?_
  · rw [Nat.cast_sub h, sub_add_cancel,hv1.1]
  · rw [Nat.cast_sub h, sub_add_cancel,hv1.2]

theorem cap_witness (h : t ≤ q) (ht : 0 < t) :
    ∃ x ∈ Set.Icc (-1:ℝ) 1, x^2 = v q t := by
  have hv := v_bounds h ht
  have nn := Real.sqrt_nonneg (v q t)
  have eq := Real.sq_sqrt hv.1
  exact ⟨_,⟨by linarith,by nlinarith [hv.2]⟩,eq⟩

theorem peak_pair (hq : 2 ≤ q) : peak q 1 1 = cap q 2 := by
  obtain ⟨z,hz,he,hu⟩ := row_max q 1 1
  obtain ⟨x,hx,hv⟩ := cap_witness hq (by decide)
  rw [row_pair] at he
  have h := hu x hx
  rw [row_pair,hv] at h
  exact le_antisymm (he.symm.trans_le (cap_upper hq (by decide) (sq_nonneg z) (square_range hz))) h

theorem scale_peak (hq : 1 ≤ q) (k : ℕ) :
    IsGreatest ((fun x : ℝ => ((x^2)^(q-1) * (1-x^2))^k) '' Set.Icc (-1:ℝ) 1)
       ((cap q 1)^k) := by
  obtain ⟨x,hx,hv⟩ := cap_witness hq (by decide)
  refine ⟨⟨x,hx,?_⟩,?_⟩
  · simp [hv,cap]
  rintro _ ⟨y,hy,rfl⟩
  have h := cap_upper hq (by decide) (sq_nonneg y) (square_range hy)
  have nn := sub_nonneg.mpr (square_range hy)
  rw [pow_one] at h
  exact pow_le_pow_left₀ (by positivity) h k

/-! An explicit common probe suffices for rows carrying many endpoint roots. -/

theorem geometric_probe (q a b : ℕ) (x : ℝ) :
    w q a b x * w q a b (-x) =
      ((x^2)^(q-(a+b)) * (1-x^2)^(a+b))^2 := by
  rw [row_reflect]
  have e : (1-x^2)^2 = (1-x)^2 * (1+x)^2 := by ring
  have h : ((1-x^2)^(a+b))^2 = ((1-x)^2 * (1+x)^2)^(a+b) := by
    rw [←pow_mul, Nat.mul_comm, pow_mul,e]
  rw [mul_pow,h,mul_pow,pow_add,pow_add]
  simp only [w,Nat.add_comm b a]
  ring

theorem probe_price (q a b : ℕ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    ((x^2)^(q-(a+b)) * (1-x^2)^(a+b))^2 ≤ peak q a b ^ 2 := by
  have hx' : -x ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h := mul_le_mul (row_le_peak q a b hx) (row_le_peak q a b hx')
    (row_nonneg q a b _) (peak_pos q a b).le
  rw [geometric_probe,←sq] at h
  exact h

theorem paired_price_le_one (hq : 2 ≤ q) : peak q 1 1 ≤ 1 := by
  rw [peak_pair hq,cap]
  have hv := v_bounds hq (by decide)
  have h1 := pow_le_one₀ (n := q-2) hv.1 hv.2.le
  have h2 := pow_le_one₀ (n := 2) (sub_pos.mpr hv.2).le (sub_le_self _ hv.1)
  exact (mul_le_of_le_one_right (pow_nonneg hv.1 (q-2)) h2).trans h1

theorem price_4 (hq : 4 ≤ q) : peak q 1 1 ≤ 1/16 := by
  obtain ⟨z,hz,he,_⟩ := row_max q 1 1
  have h := pow_le_pow_of_le_one (sq_nonneg z) (square_range hz) (show 2 ≤ q-2 by omega)
  rw [←he,row_pair]
  have h4 := cap_upper (q := 4) (show 2 ≤ 4 by decide) (by decide) (sq_nonneg z) (square_range hz)
  norm_num [cap,v] at h4
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans h4

/-- Number of endpoints outside the 11 rows of a table, per row. -/
def defect (a b : ℕ) := if a=1 ∧ b=1 then 0 else a+b

def allowance (q : ℕ) : ℝ := (1+v q 2)/(2*v q 2)

def slack (q : ℕ) : ℝ :=
  if 4 ≤ q then min (3/2) ((allowance q)^2)
  else if q=3 then 5/3 else 4

def priceFactor (q : ℕ) : ℝ := slack q * 4

theorem allowance_ge_one (hq : 4 ≤ q) : 1 ≤ allowance q := by
  have h := v_pos (show 2 < q by omega)
  have hu := (v_bounds (show 2 ≤ q by omega) (by decide)).2
  exact (one_le_div (by positivity : (0:ℝ) < 2*v q 2)).mpr (by linarith)

theorem slack_bound (q : ℕ) : 1 ≤ slack q ∧ slack q ≤ 4 := by
  unfold slack
  split
  next h =>
    exact ⟨le_min (by norm_num) (one_le_pow₀ (allowance_ge_one h)),
      (min_le_left _ _).trans (by norm_num)⟩
  next => split <;> norm_num

theorem slack_pos (q : ℕ) : 0 < slack q := zero_lt_one.trans_le (slack_bound q).1

theorem price_factor (q : ℕ) : 4 ≤ priceFactor q ∧ priceFactor q ≤ 16 := by
  unfold priceFactor
  constructor <;> linarith only [(slack_bound q).1,(slack_bound q).2]

theorem price_allowance (hq : 4 ≤ q) : priceFactor q ≤ (2*allowance q)^2 := by
  rw [priceFactor,slack,if_pos hq]
  linarith only [min_le_right (3/2:ℝ) ((allowance q)^2)]

theorem off_pair (hq : 3 ≤ q) : 4 * peak q 1 1 ≤ peak q 1 2 := by
  let z := Real.sqrt (v q 2)
  have hv := v_bounds (show 2 ≤ q by omega) (by decide)
  have hn : 0 ≤ z := Real.sqrt_nonneg _
  have hu : z ≤ 1 := Real.sqrt_le_one.mpr hv.2.le
  have he : z^2 = v q 2 := Real.sq_sqrt hv.1
  have e : 4*z^2 ≤ (1+z)^2 := by nlinarith [mul_nonneg hn (sub_nonneg.mpr hu)]
  calc
    _ = (z^2)^(q-3)*(1-z^2)^2*(4*z^2) := by
      rw [peak_pair (by omega),cap, ←he, show q-2 = q-3+1 by omega,pow_succ]
      ring
    _ ≤ (z^2)^(q-3)*(1-z^2)^2*(1+z)^2 :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = w q 1 2 z := by simp only [w,Nat.reduceAdd,pow_one]; ring
    _ ≤ _ := row_le_peak q 1 2 ⟨by linarith,hu⟩

theorem high_exponent (hq : 4 ≤ t) (h : t ≤ q) (hx : 0 ≤ x) (hu : x ≤ 1) :
    (x^(q-2))^t ≤ ((x^2)^(q-t))^2 * (x^2)^t := by
  simp only [←pow_mul,←pow_add]
  apply pow_le_pow_of_le_one hx hu
  have ht := Nat.mul_le_mul_left q hq
  have hp := Nat.mul_le_mul_right t (show 2 ≤ q by omega)
  have h' : 2 * (q-t) * 2 = q*4-t*4 := by
    rw [show 2*(q-t)*2 = (q-t)*4 by ring,Nat.sub_mul]
  rw [Nat.sub_mul q 2 t]
  omega

theorem high_factor (hq : 4 ≤ q) :
    1 - (v q 2)^2 = (1-v q 2)*v q 2*(2*allowance q) := by
  have hp := v_pos (show 2 < q by omega)
  have h : allowance q * (2*v q 2) = 1+v q 2 := div_mul_cancel₀ _ (by positivity)
  linarith only [congrArg (fun z : ℝ => (1-v q 2)*z) h]

theorem high_price (h : a+b ≤ q) (ht : 4 ≤ a+b) :
    peak q 1 1 ^ (a+b) * priceFactor q ^ (a+b) ≤ peak q a b ^ 2 := by
  have hq := ht.trans h
  have hv := v_bounds (show 2 ≤ q by omega) (by decide)
  have e := high_exponent ht h hv.1 hv.2.le
  have p := price_allowance hq
  have hp : 0 < priceFactor q := by linarith only [(price_factor q).1]
  have pp := pow_le_pow_left₀ hp.le p (a+b)
  refine le_trans ?_ (probe_price q a b
    (show v q 2 ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith [hv.1],hv.2.le⟩))
  rw [peak_pair (by omega),cap,mul_pow]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤
    ((1-v q 2)^2)^(a+b))) pp (by positivity) (by positivity)) ?_
  have w2 (z : ℝ) : (z^(a+b))^2 = (z^2)^(a+b) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
  rw [mul_pow (((v q 2)^2)^(q-(a+b))) _ 2,w2 (1-(v q 2)^2),high_factor hq]
  simp only [mul_pow]
  exact le_of_eq (by ring)

theorem side_price (hq : 2 ≤ q) (hs : a=0 ∨ b=0) :
    peak q 1 1 ^ (a+b) * priceFactor q ^ (a+b) ≤ peak q a b ^ 2 := by
  have z : peak q a b = 4^(a+b) := by
    rcases hs with rfl | rfl
    · rw [peak_reflect,peak_eq_zero_side,Nat.zero_add]
    · rw [peak_eq_zero_side,Nat.add_zero]
  rw [z,←pow_mul,Nat.mul_comm (a+b),pow_mul,←mul_pow]
  have hp := price_factor q
  have hd := peak_pos q 1 1
  have hb := paired_price_le_one hq
  have hp' : 0 < priceFactor q := by linarith only [hp.1]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_of_le_one_left (by linarith only [hp.1]) hb).trans (by linarith only [hp.2])) _

theorem three_price (hq : 3 ≤ q) : peak q 1 1 ^ 3 * priceFactor q ^ 3 ≤ peak q 1 2 ^ 2 := by
  by_cases h3 : q=3
  · subst q
    have h := row_le_peak 3 1 2 (show (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 by constructor <;> norm_num)
    norm_num [w] at h
    rw [peak_pair (by decide)]
    norm_num [cap,v,priceFactor,slack]
    nlinarith
  have h4 : 4 ≤ q := by omega
  have hp : priceFactor q ≤ 6 := by
    rw [priceFactor,slack,if_pos h4]
    linarith only [min_le_left (3/2:ℝ) ((allowance q)^2)]
  have hh : 0 < priceFactor q := by linarith only [(price_factor q).1]
  have hd := peak_pos q 1 1
  have le : peak q 1 1 * (6:ℝ)^3 ≤ 16 := by linarith only [price_4 h4]
  calc
    _ ≤ peak q 1 1 ^ 3 * 6 ^ 3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le hp _) (by positivity)
    _ ≤ (4 * peak q 1 1)^2 := by
      linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg (peak q 1 1))]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (off_pair hq) _

theorem price_defect (hq : 2 ≤ q) (h : a+b ≤ q) :
    peak q 1 1 ^ (a+b) * priceFactor q ^ defect a b ≤ peak q a b ^ 2 := by
  by_cases ab : a=1 ∧ b=1
  · rcases ab with ⟨rfl,rfl⟩
    simp [defect]
  rw [defect,if_neg ab]
  by_cases big : 4 ≤ a+b
  · exact high_price h big
  by_cases side : a=0 ∨ b=0
  · exact side_price hq side
  rcases show (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) by omega with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact three_price (by omega)
  · rw [peak_reflect q 2 1]
    exact three_price (by omega)

/-! Finite inventory comparisons. -/

variable {m : ℕ}

abbrev Column (m : ℕ) := Fin (2*m) → ℕ
abbrev Local := ℕ → ℕ → ℝ

structure Table (m q : ℕ) where
  a : Column m
  b : Column m
  cap : ∀ i, a i + b i ≤ q
  left : ∑ i, a i = m
  right : ∑ i, b i = m

def defects (T : Table m q) : ℕ := ∑ i, defect (T.a i) (T.b i)
def paired (T : Table m q) : Prop :=
  ∀ i, (T.a i=0 ∧ T.b i=0) ∨ (T.a i=1 ∧ T.b i=1)
def cost (T : Table m q) (f : Local) : ℝ := ∏ i, f (T.a i) (T.b i)
def ideal (m : ℕ) (f : Local) : ℝ := (f 0 0 * f 1 1)^m

theorem zero_defects (T : Table m q) : defects T = 0 ↔ paired T := by
  rw [defects, sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)]
  simp only [paired,mem_univ,forall_const]
  apply forall_congr'
  intro i
  unfold defect
  split <;> omega

theorem paired_cost (T : Table m q) (f : Local) (hp : paired T) :
    cost T f = ideal m f := by
  have step (i) : f (T.a i) (T.b i) = (f 0 0)^(1-T.a i) * (f 1 1)^(T.a i) := by
    rcases hp i with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb]
  have count : ∑ i, (1-T.a i) = m := by
    have h : (∑ i, (1-T.a i)) + ∑ i, T.a i = ∑ _ : Fin (2*m), (1:ℕ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (by rcases hp i with e|e <;> omega))
    rw [T.left,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
    omega
  unfold cost ideal
  simp_rw [step]
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,count,T.left,mul_pow]

theorem paired_exists (m : ℕ) (hq : 2 ≤ q) : ∃ T : Table m q, paired T := by
  let c : Column m := fun i => if i.val < m then 1 else 0
  have count : ∑ i, c i = m := by
    change ∑ i : Fin (2*m), (if i.val < m then 1 else 0) = m
    have filt : (range (2*m)).filter (fun j => j<m) = range m := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j<m then (1:ℕ) else 0),
      ← sum_filter,filt,sum_const,card_range,smul_eq_mul,mul_one]
  have bound (i) : c i + c i ≤ q := by
    unfold c
    split <;> omega
  refine ⟨⟨c,c,bound,count,count⟩,?_⟩
  intro i
  change (c i=0 ∧ c i=0) ∨ (c i=1 ∧ c i=1)
  unfold c
  split <;> simp

theorem endpoints (T : Table m q) :
    ∑ i, (T.a i + T.b i) = 2*m := by
  rw [sum_add_distrib,T.left,T.right]
  omega

theorem zeros (T : Table m q) (hq : 2 ≤ q) :
    ∑ i, (q-(T.a i + T.b i)) = q*m + (q-2)*m := by
  have h : (∑ i, (q-(T.a i + T.b i))) + ∑ i, (T.a i + T.b i) =
      ∑ _ : Fin (2*m), q := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (T.cap i))
  rw [endpoints,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  rw [Nat.sub_mul]
  have u : 2*m*q = q*m+q*m := by ring
  have v := Nat.mul_le_mul_right m hq
  omega

theorem point_cost (T : Table m q) (hq : 2 ≤ q) (x : ℝ) :
    cost T (fun a b => x*w q a b x) = ideal m (fun a b => x*w q a b x) := by
  simp only [cost, ideal, w, prod_mul_distrib, prod_pow_eq_pow_sum, zeros T hq,
    T.left, T.right, prod_const, card_univ, Fintype.card_fin, Nat.reduceAdd,
    Nat.sub_zero, pow_zero, pow_one, Nat.mul_comm 2 m, mul_pow, pow_add, pow_mul]
  ring

theorem price_product (T : Table m q) (hq : 2 ≤ q) :
    ideal m (peak q) ^ 2 * priceFactor q ^ defects T ≤ cost T (peak q) ^ 2 := by
  have hp := peak_pos q 1 1
  have pp : 0 < priceFactor q := by linarith [(price_factor q).1]
  have h := prod_le_prod (s := univ)
    (fun i _ => mul_nonneg (pow_nonneg hp.le (T.a i+T.b i))
      (pow_nonneg pp.le (defect (T.a i) (T.b i)))) (fun i _ => price_defect hq (T.cap i))
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,endpoints,prod_pow] at h
  rw [ideal,peak_zero,one_mul,←pow_mul,Nat.mul_comm m]
  exact h

theorem strict_price (T : Table m q) (hq : 2 ≤ q) (h : ¬ paired T) :
    ideal m (peak q) < cost T (peak q) := by
  have hpos := (zero_defects T).not.mpr h
  have hp : 1 < priceFactor q := by linarith [(price_factor q).1]
  have h1 : 1 < priceFactor q ^ defects T := one_lt_pow₀ hp hpos
  have hp0 : 0 < ideal m (peak q) := pow_pos (mul_pos (peak_pos _ _ _) (peak_pos _ _ _)) _
  have hp1 : 0 < cost T (peak q) := prod_pos fun _ _ => peak_pos _ _ _
  have step := (mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hp0)).trans_le (price_product T hq)
  rw [mul_one] at step
  nlinarith

theorem sharp_price (m : ℕ) (hq : 2 ≤ q) :
    (∃ T : Table m q, cost T (peak q) = (cap q 2)^m) ∧
      ∀ T : Table m q, (cap q 2)^m ≤ cost T (peak q) ∧
        (cost T (peak q) = (cap q 2)^m ↔ paired T) := by
  have eq : ideal m (peak q) = (cap q 2)^m := by
    rw [ideal,peak_zero,peak_pair hq,one_mul]
  rw [← eq]
  obtain ⟨T,h⟩ := paired_exists m hq
  refine ⟨⟨T,paired_cost T _ h⟩,?_⟩
  intro U
  by_cases hu : paired U
  · exact ⟨(paired_cost U _ hu).ge,fun _ => hu,fun _ => paired_cost U _ hu⟩
  have lt := strict_price U hq hu
  exact ⟨lt.le,fun he => False.elim (lt.ne he.symm), fun e => (hu e).elim⟩

/-! At a common test spectrum every row expectation exceeds
the contribution of its largest atom. The two good rows give
a simultaneous estimate on how much larger these means can be. -/

theorem cost_mul (T : Table m q) (f g : Local) :
    cost T (fun a b => f a b * g a b) = cost T f * cost T g := by
  simp only [cost,prod_mul_distrib]

theorem ideal_mul (m : ℕ) (f g : Local) :
    ideal m (fun a b => f a b * g a b) = ideal m f * ideal m g := by
  simp only [ideal,mul_pow]
  ring

theorem transfer_row {H : Local}
    (one : ∀ a b, 1 ≤ H a b) (bound : H 0 0 * H 1 1 ≤ slack q) (a b : ℕ) :
    H 0 0 ^ 2 * H 1 1 ^ (a+b) ≤
      H a b ^ 2 * H 0 0 ^ (a+b) * slack q ^ defect a b := by
  by_cases pair : a=1 ∧ b=1
  · rcases pair with ⟨rfl,rfl⟩
    simp [defect,mul_comm]
  by_cases emp : a+b=0
  · have a0 : a=0 := by omega
    have b0 : b=0 := by omega
    simp [a0,b0,defect]
  rw [defect, if_neg pair]
  have hh := one 0 0
  have hh' := one 1 1
  have hP : 0 < H 0 0 := zero_lt_one.trans_le hh
  have hP' : 0 < H 1 1 := zero_lt_one.trans_le hh'
  have hp := slack_pos q
  calc
    _ ≤ H 0 0 ^ ((a+b)+(a+b)) * H 1 1 ^ (a+b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh (by omega)) (by positivity)
    _ = 1 * H 0 0 ^ (a+b) * (H 0 0 * H 1 1) ^ (a+b) := by
      rw [pow_add,one_mul,mul_pow]; ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (one_le_pow₀ (one a b)) (by positivity))
      (pow_le_pow_left₀ (by positivity) bound _) (by positivity) (by positivity)

theorem transfer_product (T : Table m q) {H : Local}
    (one : ∀ a b, 1 ≤ H a b) (bound : H 0 0 * H 1 1 ≤ slack q) :
    ideal m H ^ 2 ≤ cost T H ^ 2 * slack q ^ defects T := by
  have hP : 0 < H 0 0 := zero_lt_one.trans_le (one 0 0)
  have hP' : 0 < H 1 1 := zero_lt_one.trans_le (one 1 1)
  have h := prod_le_prod (s := univ)
    (fun i _ => mul_nonneg (sq_nonneg (H 0 0)) (pow_nonneg hP'.le (T.a i + T.b i)))
    (fun i _ => transfer_row one bound (T.a i) (T.b i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,
    endpoints,prod_mul_distrib,prod_mul_distrib,prod_pow,prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum,endpoints] at h
  apply le_of_mul_le_mul_left _ (pow_pos hP (2*m))
  calc
    _ = (H 0 0 ^ 2)^(2*m) * H 1 1 ^ (2*m) := by
      rw [ideal,←pow_mul,Nat.mul_comm m 2,mul_pow,←mul_assoc,←mul_pow,←sq]
    _ ≤ _ := h
    _ = _ := by unfold cost defects; ring

def ratio (q : ℕ) (x : ℝ) (l : Local) : Local :=
  fun a b => l a b / (x*w q a b x)

theorem atom_pos (hx : 0 < x) (hx' : x < 1) (q a b : ℕ) :
    0 < x*w q a b x := by
  have hs := sub_pos.mpr hx'
  unfold w
  positivity

theorem ratio_repr (hx : 0 < x) (hx' : x < 1) (q : ℕ) (l : Local) :
    l = fun a b => ratio q x l a b * (x*w q a b x) := by
  funext a b
  exact (div_mul_cancel₀ (l a b) (atom_pos hx hx' q a b).ne').symm

theorem transfer_mean (T : Table m q) (hq : 2 ≤ q) (hx : 0 < x) (hx' : x < 1)
    {l : Local} (atom : ∀ a b, x*w q a b x ≤ l a b)
    (bound : ratio q x l 0 0 * ratio q x l 1 1 ≤ slack q) :
    ideal m l ^ 2 ≤ cost T l ^ 2 * slack q ^ defects T := by
  have lower (a b) : 1 ≤ ratio q x l a b :=
    (one_le_div (atom_pos hx hx' q a b)).mpr (atom a b)
  have h := transfer_product T lower bound
  rw [ratio_repr hx hx' q l, ideal_mul, cost_mul, point_cost T hq]
  rw [mul_pow,mul_pow,mul_right_comm _ _ (slack q ^ defects T)]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

def rowReadout (q : ℕ) (l : Local) : Local := fun a b => peak q a b * l a b

theorem common_moment (T : Table m q) (hq : 2 ≤ q) (hx : 0 < x) (hx' : x < 1)
    {l : Local} (atom : ∀ a b, x*w q a b x ≤ l a b)
    (bound : ratio q x l 0 0 * ratio q x l 1 1 ≤ slack q) :
    ideal m (rowReadout q l) ^ 2 * (4:ℝ)^defects T ≤ cost T (rowReadout q l) ^ 2 := by
  have h := transfer_mean T hq hx hx' atom bound
  have hp := price_product T hq
  rw [priceFactor,mul_pow] at hp
  unfold rowReadout
  rw [ideal_mul,cost_mul,mul_pow,mul_pow]
  calc
    _ ≤ ideal m (peak q) ^ 2 * (cost T l ^ 2 * slack q ^ defects T) * (4:ℝ)^defects T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (by positivity)
    _ = ideal m (peak q) ^ 2 * (slack q ^ defects T * (4:ℝ)^defects T) *
      cost T l ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (sq_nonneg _)

/-! Exact evaluation at a spectrum of two eigenvalues. -/

def binary (q : ℕ) (x : ℝ) : Local :=
  fun a b => x*w q a b x + (1-x)*w q a b (1-x)

def product (l : Local) : ℝ := l 0 0 * l 1 1

theorem binary_continuous (q : ℕ) :
    Continuous (fun x => product (binary q x)) := by
  unfold product binary w
  fun_prop

theorem binary_atom (q : ℕ) (hx : x ≤ 1) (a b : ℕ) :
    x*w q a b x ≤ binary q x a b :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) (row_nonneg _ _ _ _))

theorem scaled_pair (hq : 3 ≤ q) (x : ℝ) :
    w q 1 1 x = (x^2)^(q-3) * (x*(1-x^2))^2 := by
  rw [row_pair, show q-2=q-3+1 by omega, pow_succ]
  ring

def small (n : ℕ) : ℝ := (2/3)*((2/3:ℝ)^2)^n

theorem small_nn (n : ℕ) : 0 ≤ small n := by unfold small; positivity

theorem small_mono (ht : t ≤ q) : small q ≤ small t := by
  unfold small
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht) (by norm_num)

theorem small_times (n : ℕ) : ((n:ℝ)+1)*small n ≤ 1 := by
  induction n with
  | zero => norm_num [small]
  | succ n ih =>
    rw [Nat.cast_succ]
    have he : small (n+1) = ((2/3:ℝ)^2) * small n := by
      rw [small,small,pow_succ]
      ring
    rw [he,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show ((n:ℝ)+1+1)*(2/3)^2 ≤ n+1 by
      linarith [Nat.cast_nonneg (α:=ℝ) n]) (small_nn n)).trans ih

theorem small_allowance (hq : 4 ≤ q) : 1+small (q-3) ≤ allowance q := by
  have hv := v_pos (show 2 < q by omega)
  have hh := small_times (q-3)
  rw [Nat.cast_sub (show 3 ≤ q by omega),Nat.cast_ofNat] at hh
  have hp := (v_identity q 2 (by omega)).1
  norm_num at hp
  apply (le_div_iff₀ (by positivity : 0 < 2*v q 2)).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by positivity)
  linarith only [hp,hh,congrArg (fun u => u * small (q-3)) hp]

theorem zero_tail (q : ℕ) (hx : 3/5 ≤ x) (hx' : x < 1) :
    (1-x)*w q 0 0 (1-x) ≤ small q*(x*w q 0 0 x) := by
  have h : 0 < x := by linarith
  have hy := sub_pos.mpr hx'
  have hsmall : 1-x ≤ 2/3*x := by linarith
  rw [row_zero,row_zero]
  calc
    _ ≤ (2/3*x) * ((2/3*x)^2)^q := mul_le_mul hsmall
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hy.le hsmall 2) q)
      (by positivity) (by positivity)
    _ = (2/3*((2/3:ℝ)^2)^q)*(x*(x^2)^q) := by rw [mul_pow,mul_pow]; ring

theorem pair_tail (hq : 3 ≤ q) (hx : 3/5 ≤ x) (hx' : x < 1) :
    (1-x)*w q 1 1 (1-x) ≤ (small (q-3)*(7/8)^2)*(x*w q 1 1 x) := by
  have h : 0 < x := by linarith
  have hy := sub_pos.mpr hx'
  have hsmall : 1-x ≤ 2/3*x := by linarith
  have hratio : 1+(1-x) ≤ (7/8)*(1+x) := by linarith
  have hcore : (1-x)*(1-(1-x)^2) ≤ (7/8)*(x*(1-x^2)) := by
    linarith only [mul_le_mul_of_nonneg_left hratio (mul_nonneg h.le hy.le)]
  have hcore0 : 0 ≤ (1-x)*(1-(1-x)^2) :=
    mul_nonneg hy.le (by nlinarith [mul_pos h hy])
  have hs : (1-x)^2 ≤ (2/3*x)^2 := pow_le_pow_left₀ hy.le hsmall _
  rw [scaled_pair hq,scaled_pair hq]
  calc
    _ ≤ (2/3*x)*(((2/3*x)^2)^(q-3)*((7/8)*(x*(1-x^2)))^2) :=
      mul_le_mul hsmall (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hs _)
        (pow_le_pow_left₀ hcore0 hcore _) (sq_nonneg _) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      unfold small
      rw [mul_pow (2/3:ℝ) x 2, mul_pow ((2/3:ℝ)^2) (x^2) (q-3)]
      ring

theorem binary_slack (hq : 3 ≤ q) (hx : 3/5 ≤ x) (hx' : x < 1) :
    ratio q x (binary q x) 0 0 * ratio q x (binary q x) 1 1 ≤ slack q := by
  have h : 0 < x := by linarith
  have h0 : ratio q x (binary q x) 0 0 ≤ 1+small q := by
    apply (div_le_iff₀ (atom_pos h hx' q 0 0)).mpr
    unfold binary
    linarith only [zero_tail q hx hx']
  have h1 : ratio q x (binary q x) 1 1 ≤ 1+small (q-3)*(7/8)^2 := by
    apply (div_le_iff₀ (atom_pos h hx' q 1 1)).mpr
    unfold binary
    linarith only [pair_tail hq hx hx']
  have hp : 0 ≤ ratio q x (binary q x) 1 1 :=
    div_nonneg ((atom_pos h hx' q 1 1).le.trans (binary_atom q hx'.le 1 1))
      (atom_pos h hx' q 1 1).le
  have hp0 := small_nn q
  have hp1 := small_nn (q-3)
  refine (mul_le_mul h0 h1 hp (by positivity)).trans ?_
  rw [slack]
  split
  next h4 =>
    refine le_min ?_ ?_
    · have ht := small_mono (show 3 ≤ q by omega)
      have ht' := small_mono (show 1 ≤ q-3 by omega)
      refine (mul_le_mul (add_le_add le_rfl ht)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht' (sq_nonneg (7/8:ℝ))))
        (by positivity) (by have := small_nn 3; positivity)).trans ?_
      norm_num [small]
    · have hA := small_allowance h4
      have h0' := (small_mono (show q-3 ≤ q by omega)).trans (le_refl _)
      have h1' := mul_le_of_le_one_right hp1 (show (7/8:ℝ)^2 ≤ 1 by norm_num)
      rw [sq (allowance q)]
      exact mul_le_mul ((add_le_add le_rfl h0').trans hA) ((add_le_add le_rfl h1').trans hA)
        (by positivity) (zero_le_one.trans (allowance_ge_one h4))
  next he =>
    have h3 : q=3 := by omega
    subst q
    norm_num [small]

theorem binary_moment (T : Table m q) (hq : 3 ≤ q) (hx : 3/5 ≤ x) (hx' : x < 1) :
    ideal m (rowReadout q (binary q x)) ^ 2 * (4:ℝ)^defects T ≤
      cost T (rowReadout q (binary q x)) ^ 2 :=
  common_moment T (by omega) (by linarith) hx' (binary_atom q hx'.le) (binary_slack hq hx hx')

/-! A finite spectrum, allowing arbitrary rank and zeros. -/

structure Spectrum where
  d : ℕ
  p : Fin d → ℝ
  nn : ∀ i, 0 ≤ p i
  trace : ∑ i, p i = 1

def mean (s : Spectrum) (f : ℝ → ℝ) : ℝ := ∑ i, s.p i * f (s.p i)
def law (s : Spectrum) (q : ℕ) : Local := fun a b => mean s (w q a b)

def two (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Spectrum where
  d := 2
  p := fun i => if i.val = 0 then x else 1-x
  nn := by
    intro i
    split
    · exact h0
    · exact sub_nonneg.mpr h1
  trace := by simp [Fin.sum_univ_two]

theorem two_law (q : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    law (two x h0 h1) q = binary q x := by
  funext a b
  simp [law,mean,two,Fin.sum_univ_two,binary]

theorem law_nonneg (s : Spectrum) (q a b : ℕ) : 0 ≤ law s q a b := by
  unfold law mean
  exact sum_nonneg fun i _ => mul_nonneg (s.nn i) (row_nonneg q a b (s.p i))

theorem entry_le_one (s : Spectrum) (i : Fin s.d) : s.p i ≤ 1 := by
  rw [←s.trace]
  exact single_le_sum (fun j _ => s.nn j) (mem_univ i)

theorem rest_mass (s : Spectrum) (i : Fin s.d) :
    ∑ j ∈ univ.erase i, s.p j = 1-s.p i := by
  rw [eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ i),s.trace]

theorem rest_bound (s : Spectrum) {i j : Fin s.d} (hj : j ∈ univ.erase i) :
    s.p j ≤ 1-s.p i := by
  rw [←rest_mass]
  exact single_le_sum (fun l _ => s.nn l) hj

theorem mean_bound (s : Spectrum) (f : ℝ → ℝ) (b : ℝ)
    (h : ∀ i, f (s.p i) ≤ b) : mean s f ≤ b := by
  calc
    _ ≤ ∑ i, s.p i * b := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (s.nn i))
    _ = b := by rw [←sum_mul,s.trace,one_mul]

theorem project (s : Spectrum) (f : ℝ → ℝ) (i : Fin s.d) (hi : 1/2 ≤ s.p i)
    (mono : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1/2 → f u ≤ f v) :
    mean s f ≤ s.p i*f (s.p i) + (1-s.p i)*f (1-s.p i) := by
  unfold mean
  rw [←sum_erase_add _ _ (mem_univ i),add_comm]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ j ∈ univ.erase i, s.p j * f (1-s.p i) := by
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (s.nn j)
      exact mono _ _ (s.nn j) (rest_bound s hj) (by linarith)
    _ = _ := by rw [←sum_mul,rest_mass]

theorem zero_mono (q : ℕ) (hx : 0 ≤ x) (hy : x ≤ y) :
    w q 0 0 x ≤ w q 0 0 y := by
  rw [row_zero,row_zero]
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hx hy _) _

theorem pair_mono (hq : 3 ≤ q) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ 1/2) :
    w q 1 1 x ≤ w q 1 1 y := by
  have hy0 := hx.trans hy
  have e : x^2 ≤ y^2 := pow_le_pow_left₀ hx hy _
  have h : x*(1-x^2) ≤ y*(1-y^2) := by
    have hs : 0 ≤ 1 - (x^2+x*y+y^2) := by
      nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy)]
    linarith only [mul_nonneg (sub_nonneg.mpr hy) hs]
  have nn : 0 ≤ x*(1-x^2) := mul_nonneg hx (by nlinarith)
  rw [scaled_pair hq,scaled_pair hq]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) e _)
    (pow_le_pow_left₀ nn h _) (sq_nonneg _) (by positivity)

theorem pair_quarter (hq : 3 ≤ q) (hx : 0 ≤ x) (hy : x ≤ 1) :
    w q 1 1 x ≤ 1/4 := by
  have g : x^2 ≤ 1 := square_range ⟨by linarith,hy⟩
  have h := pow_le_pow_of_le_one (sq_nonneg x) g (show 1 ≤ q-2 by omega)
  rw [pow_one] at h
  rw [row_pair]
  calc
    _ ≤ x^2 * (1-x^2)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ x^2 * (1-x^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr g)]
    _ ≤ _ := by nlinarith [sq_nonneg (x^2-1/2)]

theorem small_largest (s : Spectrum) (hq : 3 ≤ q) (h : ∀ i, s.p i ≤ 3/5) :
    product (law s q) ≤ ((3/5:ℝ)^2)^q * (1/4) := by
  have hu := mean_bound s (w q 0 0) (w q 0 0 (3/5)) (fun i => zero_mono q (s.nn i) (h i))
  rw [row_zero] at hu
  have hv := mean_bound s (w q 1 1) (1/4) (fun i => pair_quarter hq (s.nn i) (entry_le_one s i))
  exact mul_le_mul hu hv (law_nonneg s q 1 1) (by positivity)

theorem fixed_test (hq : 3 ≤ q) :
    ((3/5:ℝ)^2)^q * (1/4) < product (binary q (4/5)) := by
  have h0 := binary_atom q (show (4/5:ℝ) ≤ 1 by norm_num) 0 0
  have h1 := binary_atom q (show (4/5:ℝ) ≤ 1 by norm_num) 1 1
  have h2 := atom_pos (show (0:ℝ) < 4/5 by norm_num) (show (4/5:ℝ) < 1 by norm_num) q
  refine lt_of_lt_of_le ?_ (mul_le_mul h0 h1 (h2 1 1).le ((h2 0 0).le.trans h0))
  rw [row_zero,row_pair]
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hq
  have he : q-2 = n+1 := by omega
  let u : ℝ := (3/5)^2
  let z : ℝ := (4/5)^2
  have nu : 0 < u := by norm_num [u]
  have ht : u ≤ z*z := by norm_num [u,z]
  calc
    _ = (u^3*(1/4))*u^n := by rw [hn,pow_add]; unfold u; ring
    _ < (z^5*(1-z)^2)*u^n := mul_lt_mul_of_pos_right (by norm_num [u,z]) (by positivity)
    _ ≤ (z^5*(1-z)^2)*(z*z)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nu.le ht n) (by norm_num [z])
    _ = _ := by
      rw [he,hn,mul_pow]
      simp only [z,pow_add]
      ring

theorem binary_domination (hq : 3 ≤ q) :
    ∃ x : ℝ, 3/5 ≤ x ∧ x < 1 ∧ ∀ s : Spectrum, product (law s q) ≤ product (binary q x) := by
  have test : (4/5:ℝ) ∈ Set.Icc (3/5:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (3/5:ℝ) 1).Nonempty from ⟨_,test⟩)
    (binary_continuous q).continuousOn
  have h := (fixed_test hq).trans_le (hm test)
  have x1 : x < 1 := by
    refine lt_of_le_of_ne hx.2 ?_
    intro ex
    rw [ex] at h
    have zero : product (binary q 1) = 0 := by simp [product,binary,row_pair]
    change ((3/5:ℝ)^2)^q * (1/4) < product (binary q 1) at h
    rw [zero] at h
    exact (not_lt_of_ge (by positivity)) h
  refine ⟨x,hx.1,x1,?_⟩
  intro s
  by_cases hi : ∃ i, 3/5 ≤ s.p i
  · obtain ⟨i,hi⟩ := hi
    have he : 1/2 ≤ s.p i := by linarith
    have h0 := project s (w q 0 0) i he (fun _ _ hu hv _ => zero_mono q hu hv)
    have h1 := project s (w q 1 1) i he (fun _ _ => pair_mono hq)
    have h2 : product (law s q) ≤ product (binary q (s.p i)) :=
      mul_le_mul h0 h1 (law_nonneg s q 1 1) ((law_nonneg s q 0 0).trans h0)
    exact h2.trans (hm ⟨hi,entry_le_one s i⟩)
  · have hs (i) : s.p i ≤ 3/5 := le_of_not_ge (fun he => hi ⟨i,he⟩)
    exact (small_largest s hq hs).trans h.le

theorem law_product_nonneg (s : Spectrum) (q : ℕ) : 0 ≤ product (law s q) :=
  mul_nonneg (law_nonneg _ _ _ _) (law_nonneg _ _ _ _)

theorem readout_eq (m q : ℕ) (l : Local) :
    ideal m (rowReadout q l) = (peak q 1 1 * product l)^m := by
  unfold ideal rowReadout product
  rw [peak_zero]
  congr 1
  ring

theorem ideal_mono (m q : ℕ) {f g : Local}
    (hf : 0 ≤ product f) (h : product f ≤ product g) :
    ideal m (rowReadout q f) ≤ ideal m (rowReadout q g) := by
  have hp := (peak_pos q 1 1).le
  rw [readout_eq,readout_eq]
  exact pow_le_pow_left₀ (mul_nonneg hp hf) (mul_le_mul_of_nonneg_left h hp) _

theorem law_strict (T : Table m q) (hq : 2 ≤ q) (hx : 0 < x) (hx' : x < 1)
    {l : Local} (atom : ∀ a b, x*w q a b x ≤ l a b)
    (bound : ratio q x l 0 0 * ratio q x l 1 1 ≤ slack q)
    (h : ¬ paired T) :
    ideal m (rowReadout q l) < cost T (rowReadout q l) := by
  have hp := (zero_defects T).not.mpr h
  have h1 : 1 < (4:ℝ)^defects T := one_lt_pow₀ (by norm_num) hp
  have hpos (a b) : 0 < rowReadout q l a b :=
    mul_pos (peak_pos _ _ _) ((atom_pos hx hx' q a b).trans_le (atom a b))
  have hp0 : 0 < ideal m (rowReadout q l) := pow_pos (mul_pos (hpos _ _) (hpos _ _)) _
  have hp1 : 0 < cost T (rowReadout q l) := prod_pos fun _ _ => hpos _ _
  have step := (mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hp0)).trans_le
    (common_moment T hq hx hx' atom bound)
  rw [mul_one] at step
  nlinarith

/-- A single two-point spectrum maximizes the paired objective and
strictly separates every other row multiset. This uses the raw
moment numerator, before division by the common normalization. -/
theorem paired_minimax (m : ℕ) (hq : 3 ≤ q) :
    ∃ (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1), 3/5 ≤ x ∧ x < 1 ∧
      (∀ s : Spectrum, ideal m (rowReadout q (law s q)) ≤
        ideal m (rowReadout q (law (two x h0 h1) q))) ∧
      (∀ T : Table m q, ¬ paired T →
        ideal m (rowReadout q (law (two x h0 h1) q)) <
          cost T (rowReadout q (law (two x h0 h1) q))) := by
  obtain ⟨x,hx,hx',hs⟩ := binary_domination hq
  have hp : 0 < x := by linarith
  refine ⟨x,hp.le,hx'.le,hx,hx',?_,?_⟩
  · intro s
    rw [two_law]
    exact ideal_mono m q (law_product_nonneg s q) (hs s)
  · intro T ht
    rw [two_law]
    exact law_strict T (by omega) hp hx' (binary_atom q hx'.le) (binary_slack hq hx hx') ht

/-! The discontinuity at discrepancy one. The origin discrepancy
is |a+b-1| because every slot has exactly q roots. -/

def Allowed (T : Table m q) (r : ℝ) : Prop :=
  ∀ i, |(T.a i:ℝ)-1/2| ≤ r ∧ |(T.b i:ℝ)-1/2| ≤ r ∧ |(T.a i:ℝ)+T.b i-1| ≤ r

def separate (T : Table m q) : Prop := ∀ i, T.a i + T.b i = 1

theorem discrepancy_origin (T : Table m q) (i : Fin (2*m)) (hq : 1 ≤ q) :
    |((q-(T.a i+T.b i):ℕ):ℝ)-((q-1:ℕ):ℝ)| = |(T.a i:ℝ)+T.b i-1| := by
  rw [Nat.cast_sub (T.cap i),Nat.cast_sub hq,Nat.cast_one,Nat.cast_add]
  exact (congrArg abs (show (q:ℝ)-((T.a i:ℝ)+T.b i)-(q-1) =
    -((T.a i:ℝ)+T.b i-1) by ring)).trans (abs_neg _)

theorem impossible (T : Table m q) (hm : 0 < m) {r : ℝ} (hr : r < 1/2) :
    ¬ Allowed T r := by
  intro hu
  let i : Fin (2*m) := ⟨0,by omega⟩
  have h := abs_le.mp (hu i).1
  by_cases h0 : T.a i = 0
  · rw [h0,Nat.cast_zero] at h
    linarith
  have h1 : (1:ℝ) ≤ T.a i := by exact_mod_cast (show 1 ≤ T.a i by omega)
  linarith

theorem forced (T : Table m q) {r : ℝ} (hr : r < 1) (hu : Allowed T r) :
    separate T := by
  intro i
  have h := abs_le.mp (hu i).2.2
  have h1 : (0:ℝ) < ((T.a i+T.b i : ℕ):ℝ) := by rw [Nat.cast_add]; linarith
  have h2 : ((T.a i+T.b i : ℕ):ℝ) < (2:ℝ) := by rw [Nat.cast_add]; linarith
  have h3 : 0 < T.a i + T.b i := by exact_mod_cast h1
  have h4 : T.a i + T.b i < 2 := by exact_mod_cast h2
  omega

theorem paired_allowed (T : Table m q) {r : ℝ} (hr : 1 ≤ r) (h : paired T) :
    Allowed T r := by
  intro i
  rcases h i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;>
    refine ⟨?_,?_,?_⟩ <;> apply abs_le.mpr <;> constructor <;> norm_num <;> linarith

theorem separate_cases {T : Table m q} (h : separate T) (i : Fin (2*m)) :
    (T.a i = 1 ∧ T.b i = 0) ∨ (T.a i = 0 ∧ T.b i = 1) := by
  have := h i
  omega

theorem separate_allowed (T : Table m q) {r : ℝ} (hr : 1/2 ≤ r) (h : separate T) :
    Allowed T r := by
  intro i
  rcases separate_cases h i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;>
    refine ⟨?_,?_,?_⟩ <;> apply abs_le.mpr <;> constructor <;> norm_num <;> linarith

theorem separate_exists (m : ℕ) (hq : 2 ≤ q) : ∃ T : Table m q, separate T := by
  obtain ⟨P,hp⟩ := paired_exists m hq
  let c : Column m := fun i => 1 - P.a i
  have one (i) : P.a i + c i = 1 := by
    unfold c
    rcases hp i with e|e <;> omega
  have hc : ∑ i, c i = m := by
    have h : (∑ i, P.a i) + ∑ i, c i = ∑ _ : Fin (2*m), (1:ℕ) := by
      rw [←sum_add_distrib]
      exact sum_congr rfl (fun i _ => one i)
    rw [P.left,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
    omega
  exact ⟨⟨P.a,c,fun i => (one i).trans_le (by omega),P.left,hc⟩,one⟩

theorem separate_cost (T : Table m q) (f : Local) (hs : separate T) :
    cost T f = (f 1 0 * f 0 1)^m := by
  have step (i) : f (T.a i) (T.b i) = (f 1 0)^(T.a i) * (f 0 1)^(T.b i) := by
    rcases separate_cases hs i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb]
  unfold cost
  simp_rw [step]
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,T.left,T.right,mul_pow]

theorem separate_price (T : Table m q) (hs : separate T) :
    cost T (peak q) = 4^(2*m) := by
  rw [separate_cost T _ hs,peak_reflect q 0 1,peak_eq_zero_side,pow_one,pow_mul,sq]

theorem feasible_iff (hm : 0 < m) (hq : 2 ≤ q) (r : ℝ) :
    (∃ T : Table m q, Allowed T r) ↔ 1/2 ≤ r := by
  constructor
  · rintro ⟨T,h⟩
    exact le_of_not_gt (fun hr => impossible T hm hr h)
  intro hr
  obtain ⟨T,hs⟩ := separate_exists m hq
  exact ⟨T,separate_allowed T hr hs⟩

/-! With the tight radius, the only possible multiset has separate endpoints.
Here a binary spectrum suffices even for degree two. -/

def separateProduct (l : Local) : ℝ := l 1 0 * l 0 1

theorem separate_continuous (q : ℕ) :
    Continuous (fun x => separateProduct (binary q x)) := by
  unfold separateProduct binary w
  fun_prop

theorem left_form (hq : 2 ≤ q) (x : ℝ) :
    w q 1 0 x = (x^2)^(q-2) * (x*(1-x))^2 := by
  simp only [w, Nat.add_zero,pow_zero,mul_one,pow_one]
  rw [show q-1 = q-2+1 by omega, pow_succ, mul_pow]
  ring

theorem left_mono (hq : 2 ≤ q) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ 1/2) :
    w q 1 0 x ≤ w q 1 0 y := by
  have h : x*(1-x) ≤ y*(1-y) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1-x-y by linarith)]
  have nn : 0 ≤ x*(1-x) := mul_nonneg hx (by linarith)
  rw [left_form hq,left_form hq]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hx hy _) _)
    (pow_le_pow_left₀ nn h _) (sq_nonneg _) (by positivity)

theorem right_mono (q : ℕ) (hx : 0 ≤ x) (hy : x ≤ y) :
    w q 0 1 x ≤ w q 0 1 y := by
  simp only [w, pow_zero, mul_one, pow_one]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hx hy _) _)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hy) _) (sq_nonneg _) (by positivity)

theorem separate_domination (hq : 2 ≤ q) :
    ∃ x ∈ Set.Icc (1/2:ℝ) 1,
      ∀ s : Spectrum, separateProduct (law s q) ≤ separateProduct (binary q x) := by
  have half : (1/2:ℝ) ∈ Set.Icc (1/2:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (1/2:ℝ) 1).Nonempty from ⟨_,half⟩) (separate_continuous q).continuousOn
  refine ⟨x,hx,?_⟩
  intro s
  by_cases hi : ∃ i, 1/2 ≤ s.p i
  · obtain ⟨i,hi⟩ := hi
    have h0 := project s (w q 1 0) i hi (fun _ _ => left_mono hq)
    have h1 := project s (w q 0 1) i hi (fun _ _ hu hv _ => right_mono q hu hv)
    have h2 : separateProduct (law s q) ≤ separateProduct (binary q (s.p i)) :=
      mul_le_mul h0 h1 (law_nonneg s q 0 1) ((law_nonneg s q 1 0).trans h0)
    exact h2.trans (hm ⟨hi,entry_le_one s i⟩)
  have hy (i) : s.p i ≤ 1/2 := le_of_not_ge (fun he => hi ⟨i,he⟩)
  have h0 := mean_bound s (w q 1 0) (w q 1 0 (1/2))
    (fun i => left_mono hq (s.nn i) (hy i) le_rfl)
  have h1 := mean_bound s (w q 0 1) (w q 0 1 (1/2))
    (fun i => right_mono q (s.nn i) (hy i))
  have hh (a b : ℕ) : binary q (1/2) a b = w q a b (1/2) := by
    rw [binary,show (1:ℝ)-1/2=1/2 by norm_num]
    ring
  refine le_trans ?_ (hm half)
  change separateProduct (law s q) ≤ separateProduct (binary q (1/2))
  rw [separateProduct,separateProduct,hh,hh]
  exact mul_le_mul h0 h1 (law_nonneg s q 0 1) (row_nonneg _ _ _ _)

theorem separate_readout (T : Table m q) (h : separate T) (l : Local) :
    cost T (rowReadout q l) = (16 * separateProduct l)^m := by
  rw [separate_cost T _ h]
  simp only [rowReadout,peak_reflect q 0 1,peak_eq_zero_side,pow_one,separateProduct]
  congr 1
  ring

theorem separate_minimax (m : ℕ) (hq : 2 ≤ q) :
    ∃ (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1), 1/2 ≤ x ∧
      ∀ T : Table m q, separate T → ∀ s : Spectrum,
        cost T (rowReadout q (law s q)) ≤ cost T (rowReadout q (law (two x h0 h1) q)) := by
  obtain ⟨x,hx,hs⟩ := separate_domination hq
  refine ⟨x, (by linarith [hx.1]),hx.2,hx.1,?_⟩
  intro T ht s
  rw [two_law,separate_readout T ht,separate_readout T ht]
  exact pow_le_pow_left₀
    (mul_nonneg (by norm_num) (mul_nonneg (law_nonneg _ _ _ _) (law_nonneg _ _ _ _)))
    (mul_le_mul_of_nonneg_left (hs s) (by norm_num)) m

/-! Inventory, normalized multipliers and the direct raw second moment. -/

def missing (T : Table m q) : ℕ := m - ∑ i, if T.a i=1 ∧ T.b i=1 then 1 else 0

theorem defects_double (T : Table m q) : defects T = 2 * missing T := by
  let u : Fin (2*m) → ℕ := fun i => if T.a i=1 ∧ T.b i=1 then 1 else 0
  have h : defects T + 2 * (∑ i, u i) = 2*m := by
    rw [defects,mul_sum,←sum_add_distrib]
    refine Eq.trans ?_ (endpoints T)
    apply sum_congr rfl
    intro i _
    unfold u defect
    split <;> omega
  change defects T = 2 * (m - ∑ i, u i)
  rw [Nat.mul_sub]
  omega

theorem missing_zero (T : Table m q) : missing T = 0 ↔ paired T := by
  rw [←zero_defects,defects_double]
  omega

theorem inventory (T : Table m q) (hq : 2 ≤ q) (x : ℝ) :
    cost T (fun a b => w q a b x) = ((x^2)^(q-1) * (1-x^2))^(2*m) := by
  have e : q*m + (q-2)*m = (q-1)*(2*m) := by
    rw [Nat.sub_mul,Nat.sub_mul,one_mul]
    have h : 2*m ≤ q*m := Nat.mul_le_mul_right m hq
    have h1 : q*(2*m) = q*m + q*m := by ring
    omega
  have e' : (1-x^2)^(2*m) = ((1-x)^2)^m * ((1+x)^2)^m := by
    rw [pow_mul,←mul_pow,show (1-x^2)^2=(1-x)^2*(1+x)^2 by ring]
  simp only [cost,w,prod_mul_distrib,prod_pow_eq_pow_sum,zeros T hq,e,T.left,T.right]
  rw [mul_pow,e',pow_mul]
  ring

def normScale (m q : ℕ) : ℝ := (cap q 1)^(2*m)

theorem scale_pos (m : ℕ) (hq : 2 ≤ q) : 0 < normScale m q := by
  have h0 := v_pos (show 1 < q by omega)
  have h1 := sub_pos.mpr (v_bounds (show 1 ≤ q by omega) (by decide)).2
  unfold normScale cap
  positivity

def multiplier (T : Table m q) : ℝ := cost T (peak q) / normScale m q
def optimalA (m q : ℕ) : ℝ := ideal m (peak q) / normScale m q
def moment (T : Table m q) (l : Local) : ℝ :=
  cost T (rowReadout q l) / normScale m q ^ 2
def targetMoment (m q : ℕ) (l : Local) : ℝ :=
  ideal m (rowReadout q l) / normScale m q ^ 2
def raw (T : Table m q) (s : Spectrum) : ℝ := moment T (law s q)

theorem optimalA_formula (m : ℕ) (hq : 2 ≤ q) :
    optimalA m q = (cap q 2)^m / (cap q 1)^(2*m) := by
  rw [optimalA,normScale,ideal,peak_zero,peak_pair hq,one_mul]

theorem paired_multiplier (T : Table m q) (hp : paired T) :
    multiplier T = optimalA m q := by
  rw [multiplier,optimalA,paired_cost T _ hp]

theorem separate_multiplier (T : Table m q) (hs : separate T) :
    multiplier T = (4/(cap q 1))^(2*m) := by
  rw [multiplier,separate_price T hs,normScale,div_pow]

theorem price_margin (T : Table m q) (hq : 2 ≤ q) :
    optimalA m q * (4:ℝ) ^ missing T ≤ multiplier T := by
  rw [optimalA,multiplier,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (scale_pos m hq).le
  apply le_of_sq_le_sq _ (prod_nonneg fun _ _ => (peak_pos _ _ _).le)
  rw [mul_pow,←pow_mul,Nat.mul_comm (missing T),←defects_double]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (price_factor q).1 _) (sq_nonneg _)).trans
    (price_product T hq)

theorem direct_moment (T : Table m q) (s : Spectrum) :
    raw T s = (multiplier T)^2 *
      cost T (fun a b => law s q a b / peak q a b) := by
  have hP : 0 < cost T (peak q) := prod_pos fun _ _ => peak_pos _ _ _
  have eq : cost T (fun a b => law s q a b / peak q a b) =
      cost T (law s q) / cost T (peak q) := by
    simp only [cost, prod_div_distrib]
  rw [eq,raw,moment,multiplier,div_pow]
  unfold rowReadout
  rw [cost_mul]
  have he : (cost T (peak q))^2 * (cost T (law s q) / cost T (peak q)) =
      cost T (peak q) * cost T (law s q) := by
    rw [sq,mul_assoc,mul_div_cancel₀ _ hP.ne']
  rw [div_mul_eq_mul_div,he]

theorem paired_moment (T : Table m q) (hp : paired T) (l : Local) :
    moment T l = targetMoment m q l := by
  rw [moment,targetMoment,paired_cost T _ hp]

theorem moment_margin (T : Table m q) (hq : 2 ≤ q) (hx : 0 < x) (hx' : x < 1)
    {l : Local} (atom : ∀ a b, x*w q a b x ≤ l a b)
    (bound : ratio q x l 0 0 * ratio q x l 1 1 ≤ slack q) :
    targetMoment m q l * (4:ℝ) ^ missing T ≤ moment T l := by
  rw [targetMoment,moment,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hpos (a b) : 0 < rowReadout q l a b :=
    mul_pos (peak_pos _ _ _) ((atom_pos hx hx' q a b).trans_le (atom a b))
  apply le_of_sq_le_sq _ (prod_nonneg fun _ _ => (hpos _ _).le)
  rw [mul_pow,←pow_mul,Nat.mul_comm (missing T),←defects_double]
  exact common_moment T hq hx hx' atom bound

/-! Summary for the restricted optimum and the normalized product. -/

def optimumAt (m q : ℕ) (r : ℝ) :=
  if r < 1 then (4/(cap q 1))^(2*m) else optimalA m q

theorem best_multiplier (m : ℕ) (hq : 2 ≤ q) {r : ℝ} (hr : 1/2 ≤ r) :
    (∃ T : Table m q, Allowed T r ∧ multiplier T = optimumAt m q r) ∧
    ∀ T : Table m q, Allowed T r →
      optimumAt m q r ≤ multiplier T ∧
        (multiplier T = optimumAt m q r ↔ if r < 1 then separate T else paired T) := by
  by_cases h : r < 1
  · obtain ⟨T,ht⟩ := separate_exists m hq
    simp only [optimumAt, if_pos h]
    refine ⟨⟨T,separate_allowed T hr ht,separate_multiplier T ht⟩,?_⟩
    intro U hu
    have hs := forced U h hu
    have he := separate_multiplier U hs
    exact ⟨he.ge,fun _ => hs,fun _ => he⟩
  obtain ⟨T,ht⟩ := paired_exists m hq
  simp only [optimumAt,if_neg h]
  refine ⟨⟨T,paired_allowed T (le_of_not_gt h) ht,paired_multiplier T ht⟩,?_⟩
  intro U _
  by_cases hu : paired U
  · exact ⟨(paired_multiplier U hu).ge,fun _ => hu, fun hp => paired_multiplier U hp⟩
  have hlt : optimalA m q < multiplier U :=
    div_lt_div_of_pos_right (strict_price U hq hu) (scale_pos m hq)
  exact ⟨hlt.le,fun he => (hlt.ne he.symm).elim,fun hp => (hu hp).elim⟩

def response (m q : ℕ) (x : ℝ) :=
  ((x^2)^(q-1)*(1-x^2))^(2*m) / normScale m q

def effect (q : ℕ) (x : ℝ) : Local := fun a b => w q a b x / peak q a b

theorem effect_bounds (q a b : ℕ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    0 ≤ effect q x a b ∧ effect q x a b ≤ 1 := by
  have hp := peak_pos q a b
  exact ⟨div_nonneg (row_nonneg _ _ _ _) hp.le, (div_le_one hp).mpr (row_le_peak q a b hx)⟩

theorem exact_response (T : Table m q) (hq : 2 ≤ q) (x : ℝ) :
    cost T (effect q x) * multiplier T = response m q x := by
  have h : cost T (effect q x) = cost T (fun a b => w q a b x) / cost T (peak q) := by
    simp only [cost,effect,prod_div_distrib]
  have hp : 0 < cost T (peak q) := prod_pos fun _ _ => peak_pos _ _ _
  rw [h,multiplier,response,inventory T hq,←mul_div_assoc,div_mul_cancel₀ _ hp.ne']

/-! At degree two the paired row decreases on the small eigenvalues.
The sharp state reduction must account for arbitrarily diffuse tails. -/

def diffuse (q : ℕ) (x : ℝ) : Local :=
  fun a b => x * w q a b x + (1-x) * w q a b 0

def gate (x : ℝ) : ℝ := x^5 * (1 - 2*x^3 + x^5)

theorem diffuse_formula (x : ℝ) :
    product (diffuse 2 x) = gate x := by
  simp only [product,diffuse,gate,row_zero,row_pair,Nat.sub_self,pow_zero]
  ring

theorem gate_polynomial (x : ℝ) :
    gate x = (x^5 * (1-x)) * (1 + x*(1-x)*(1+x)^2) := by
  unfold gate
  ring

theorem gate_small (hx : 0 ≤ x) (h : x ≤ 3/5) :
    gate x < gate (4/5) := by
  have hi := pow_le_pow_left₀ hx h 5
  have hm := pow_le_pow_of_le_one hx (show x ≤ 1 by linarith) (show 3 ≤ 5 by decide)
  have hv : 1 - 2*x^3 + x^5 ≤ 1 := by linarith [pow_nonneg hx 3]
  refine lt_of_le_of_lt ((mul_le_of_le_one_right (pow_nonneg hx 5) hv).trans hi) ?_
  norm_num [gate]

theorem gate_large (hx : 22/25 ≤ x) (h : x ≤ 1) :
    gate x < gate (4/5) := by
  have h0 : 0 ≤ x := by linarith
  have hn : 0 ≤ 1-x := sub_nonneg.mpr h
  have hc := cap_upper (q:=6) (show 1 ≤ 6 by decide) (by decide) h0 h
  norm_num [cap,v] at hc
  have hy : x*(1-x) ≤ 22/25*(3/25) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show (0:ℝ) ≤ x-3/25 by linarith)]
  have hs : (1+x)^2 ≤ (2:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [gate_polynomial]
  refine lt_of_le_of_lt (mul_le_mul hc
    (add_le_add (le_refl 1) (mul_le_mul hy hs (sq_nonneg _) (by norm_num)))
    (by positivity) (by norm_num)) ?_
  norm_num [gate]

theorem gate_slack (hx : 3/5 ≤ x) (h : x ≤ 22/25) :
    1 ≤ 3*x*(1-x)*(1+x)^2 := by
  have hy : 0 ≤ x := by linarith
  have hh : 0 ≤ 1-x := by linarith
  have step (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (lo : a ≤ x) (hi : x ≤ b)
      (he : 1 ≤ 3*a*(1-b)*(1+a)^2) : 1 ≤ 3*x*(1-x)*(1+x)^2 :=
    he.trans (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left lo (by norm_num)) (sub_le_sub_left hi 1)
        (sub_nonneg.mpr hb) (by positivity))
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl lo) 2)
      (sq_nonneg _) (by positivity))
  by_cases h1 : x ≤ 3/4
  · exact step (3/5) (3/4) (by norm_num) (by norm_num) hx h1 (by norm_num)
  by_cases h2 : x ≤ 21/25
  · exact step (3/4) (21/25) (by norm_num) (by norm_num) (by linarith) h2 (by norm_num)
  exact step (21/25) (22/25) (by norm_num) (by norm_num) (by linarith) h (by norm_num)

theorem diffuse_ratio (hx : 3/5 ≤ x) (h : x ≤ 22/25) :
    ratio 2 x (diffuse 2 x) 0 0 * ratio 2 x (diffuse 2 x) 1 1 ≤ slack 2 := by
  have x0 : 0 < x := by linarith
  have x1 : x < 1 := by linarith
  have he : ratio 2 x (diffuse 2 x) 0 0 = 1 := by
    refine (div_eq_one_iff_eq (atom_pos x0 x1 2 0 0).ne').mpr ?_
    simp [diffuse,row_zero]
  rw [he,one_mul]
  apply (div_le_iff₀ (atom_pos x0 x1 2 1 1)).mpr
  norm_num [diffuse,row_pair,slack]
  linarith only [mul_le_mul_of_nonneg_right (gate_slack hx h) (sub_pos.mpr x1).le]

theorem diffuse_atom (hx : x ≤ 1) (q a b : ℕ) :
    x * w q a b x ≤ diffuse q x a b :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) (row_nonneg _ _ _ _))

theorem gate_max :
    ∃ x : ℝ, 3/5 < x ∧ x < 22/25 ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, gate t ≤ gate x := by
  have hu : (4/5:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hc : Continuous gate := by unfold gate; fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨_,hu⟩) hc.continuousOn
  exact ⟨x, lt_of_not_ge (fun hs => not_le_of_gt (gate_small hx.1 hs) (hm hu)),
    lt_of_not_ge (fun hs => not_le_of_gt (gate_large hs hx.2) (hm hu)), fun _ ht => hm ht⟩

def pSum (s : Spectrum) (n : ℕ) : ℝ := ∑ i, s.p i ^ n

theorem pSum_bound (s : Spectrum) :
    0 ≤ pSum s 5 ∧ pSum s 5 ≤ 1 := by
  constructor
  · exact sum_nonneg (fun i _ => pow_nonneg (s.nn i) 5)
  refine le_trans ?_ s.trace.le
  refine sum_le_sum ?_
  intro i _
  have h := pow_le_pow_of_le_one (s.nn i) (entry_le_one s i) (show 1 ≤ 5 by decide)
  rwa [pow_one] at h

theorem pSum_repr (s : Spectrum) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, pSum s 5 = x^5 := by
  have h : pSum s 5 ∈ Set.Icc (((0:ℝ)^5)) ((1:ℝ)^5) := by
    simpa only [zero_pow (show 5 ≠ 0 by decide), one_pow,Set.mem_Icc] using pSum_bound s
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    (f:=fun t : ℝ => t^5) (by fun_prop) h
  exact ⟨x,hx,e.symm⟩

theorem law_q2 (s : Spectrum) :
    product (law s 2) = pSum s 5 * (1-2*pSum s 3+pSum s 5) := by
  have h0 : law s 2 0 0 = pSum s 5 := by
    unfold law mean pSum
    refine sum_congr rfl (fun i _ => ?_)
    rw [row_zero]
    ring
  have h1 : law s 2 1 1 = 1-2*pSum s 3+pSum s 5 := by
    unfold law mean
    rw [←s.trace,pSum,pSum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [row_pair]
    ring
  rw [product,h0,h1]

theorem finite_positive {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! he
  exact not_le_of_gt h (sum_nonpos he)

theorem pSum_lt (s : Spectrum) (hx : 0 ≤ x) (hu : x < 1) (h : pSum s 5 = x^5)
    (i : Fin s.d) : s.p i < x := by
  have hi : s.p i ≤ x := by
    apply le_of_pow_le_pow_left₀ (show 5 ≠ 0 by decide) hx
    rw [← h]
    exact single_le_sum (f:=fun j => s.p j ^ 5)
      (fun j _ => pow_nonneg (s.nn j) 5) (mem_univ i)
  have ht : 0 < ∑ j ∈ univ.erase i, s.p j := by rw [rest_mass]; linarith
  obtain ⟨j,hj,hj0⟩ := finite_positive _ _ ht
  apply lt_of_pow_lt_pow_left₀ 5 hx
  rw [←h]
  exact single_lt_sum (f:=fun k => s.p k ^ 5) (mem_erase.mp hj).1
    (mem_univ i) (mem_univ j) (pow_pos hj0 5) (fun k _ _ => pow_nonneg (s.nn k) 5)

theorem pSum_strict (s : Spectrum) (hx : 0 ≤ x) (hu : x < 1) (h : pSum s 5 = x^5) :
    x^3 < pSum s 3 := by
  obtain ⟨i,hi,hp⟩ := finite_positive univ s.p (by rw [s.trace]; norm_num)
  have sm := pSum_lt s hx hu h
  have h0 := hp.trans (sm i)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg x)
  rw [show x^2 * x^3=x^5 by ring,←h,pSum,pSum,mul_sum]
  refine sum_lt_sum (fun j _ => ?_) ⟨i,hi,?_⟩
  · rw [show s.p j^5=s.p j^2*s.p j^3 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.nn j) (sm j).le _)
      (pow_nonneg (s.nn j) _)
  · rw [show s.p i^5=s.p i^2*s.p i^3 by ring]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (sm i) hp.le (by decide)) (by positivity)

theorem finite_gate_lt (s : Spectrum) (hmax : ∀ t ∈ Set.Icc (0:ℝ) 1, gate t ≤ gate x) :
    product (law s 2) < gate x := by
  obtain ⟨y,hy,he⟩ := pSum_repr s
  have h0 : 0 < y := by
    apply lt_of_pow_lt_pow_left₀ 5 hy.1
    rw [← he, zero_pow (show 5 ≠ 0 by decide)]
    obtain ⟨i,hi,hp⟩ := finite_positive univ s.p (by rw [s.trace]; norm_num)
    exact (pow_pos hp 5).trans_le (single_le_sum (f:=fun j => s.p j ^ 5)
      (fun j _ => pow_nonneg (s.nn j) 5) hi)
  rw [law_q2,he]
  rcases hy.2.eq_or_lt with e | hu
  · rw [e,one_pow]
    have h5 : pSum s 5 ≤ pSum s 3 := sum_le_sum (fun i _ =>
      pow_le_pow_of_le_one (s.nn i) (entry_le_one s i) (by decide))
    rw [e,one_pow] at he
    have hm := hmax (4/5) (by constructor <;> norm_num)
    norm_num [gate] at hm ⊢
    linarith
  · refine lt_of_lt_of_le ?_ (hmax y hy)
    unfold gate
    exact mul_lt_mul_of_pos_left (by linarith only [pSum_strict s hy.1 hu he]) (by positivity)

/-! Finite spectra that realize the diffuse limit.
Concentration across larger dimensions is handled by a sequence
of actual spectra and finite sums, with no mass at zero. -/

open Filter Topology

def dust (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) (n : ℕ) : Spectrum where
  d := n+1+1
  p := fun i => if i.val=0 then x else (1-x)/((n:ℝ)+1)
  nn := by
    intro i
    split
    · exact hx
    · exact div_nonneg (sub_nonneg.mpr h) (by positivity)
  trace := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ, Nat.succ_ne_zero, if_true, if_false,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
    ring

theorem dust_formula (hx : 0 ≤ x) (h : x ≤ 1) (n : ℕ) (f : ℝ → ℝ) :
    mean (dust x hx h n) f = x*f x + (1-x)*f ((1-x)/((n:ℝ)+1)) := by
  simp only [mean, dust]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ, Nat.succ_ne_zero, if_true, if_false,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]
  rw [←mul_assoc,mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]

theorem dust_converges (hx : 0 ≤ x) (h : x ≤ 1) (q a b : ℕ) :
    Tendsto (fun n => law (dust x hx h n) q a b) atTop (𝓝 (diffuse q x a b)) := by
  have h0 : Tendsto (fun n : ℕ => (1-x)/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x:=1-x)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [law,dust_formula,diffuse]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul
    (((row_continuous q a b).tendsto 0).comp h0))

theorem cost_converges (T : Table m q) (hx : 0 ≤ x) (h : x ≤ 1) :
    Tendsto (fun n => cost T (rowReadout q (law (dust x hx h n) q))) atTop
      (𝓝 (cost T (rowReadout q (diffuse q x)))) := by
  unfold cost rowReadout
  exact tendsto_finset_prod (f:=fun i n => peak q (T.a i) (T.b i) *
    law (dust x hx h n) q (T.a i) (T.b i)) univ
      (fun i _ => tendsto_const_nhds.mul (dust_converges hx h q (T.a i) (T.b i)))

theorem ideal_converges (m q : ℕ) (hx : 0 ≤ x) (h : x ≤ 1) :
    Tendsto (fun n => ideal m (rowReadout q (law (dust x hx h n) q))) atTop
      (𝓝 (ideal m (rowReadout q (diffuse q x)))) := by
  unfold ideal rowReadout
  exact ((tendsto_const_nhds.mul (dust_converges hx h q 0 0)).mul
    (tendsto_const_nhds.mul (dust_converges hx h q 1 1))).pow m

theorem q2_unattained (hm : 0 < m)
    (hmax : ∀ t ∈ Set.Icc (0:ℝ) 1, gate t ≤ gate x) (s : Spectrum) :
    ideal m (rowReadout 2 (law s 2)) < ideal m (rowReadout 2 (diffuse 2 x)) := by
  rw [readout_eq,readout_eq,diffuse_formula]
  have hp := peak_pos 2 1 1
  exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (finite_gate_lt s hmax) hp)
    (mul_nonneg hp.le (law_product_nonneg s 2)) hm.ne'

theorem q2_optimum (hm : 0 < m) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hmax : ∀ t ∈ Set.Icc (0:ℝ) 1, gate t ≤ gate x) :
    IsLUB (Set.range (fun s => ideal m (rowReadout 2 (law s 2))))
      (ideal m (rowReadout 2 (diffuse 2 x))) := by
  constructor
  · rintro _ ⟨s,rfl⟩
    exact (q2_unattained hm hmax s).le
  intro b hb
  exact le_of_tendsto (ideal_converges m 2 hx hu)
    (Eventually.of_forall fun n => hb ⟨dust x hx hu n,rfl⟩)

/-! One spectrum, or one common limiting sequence, tests every table. -/

def extremeLaw (q : ℕ) (x : ℝ) : Local :=
  if q=2 then diffuse q x else binary q x

structure TestAt (q : ℕ) (x : ℝ) : Prop where
  pos : 0 < x
  lt : x < 1
  atom : ∀ a b, x*w q a b x ≤ extremeLaw q x a b
  bound : ratio q x (extremeLaw q x) 0 0 * ratio q x (extremeLaw q x) 1 1 ≤ slack q
  dominates : ∀ s : Spectrum, product (law s q) ≤ product (extremeLaw q x)

theorem common_witness (hq : 2 ≤ q) : ∃ x : ℝ, TestAt q x := by
  rcases hq.eq_or_lt with eq | hq'
  · subst q
    obtain ⟨x,hx,hx',hmax⟩ := gate_max
    refine ⟨x,(by linarith),(by linarith),?_,?_,?_⟩
    · rw [extremeLaw,if_pos rfl]
      exact diffuse_atom (by linarith) 2
    · rw [extremeLaw,if_pos rfl]
      exact diffuse_ratio hx.le hx'.le
    · intro s
      rw [extremeLaw,if_pos rfl,diffuse_formula]
      exact (finite_gate_lt s hmax).le
  have h3 : 3 ≤ q := by omega
  obtain ⟨x,hx,hx',hxmax⟩ := binary_domination h3
  have h : extremeLaw q x = binary q x := if_neg (by omega)
  refine ⟨x,by linarith,hx',?_,?_,?_⟩
  · rw [h]
    exact binary_atom q hx'.le
  · rw [h]
    exact binary_slack h3 hx hx'
  · rw [h]
    exact hxmax

theorem common_positive (m : ℕ) (hq : 2 ≤ q) (h : TestAt q x) :
    0 < targetMoment m q (extremeLaw q x) := by
  have hp (a b) : 0 < rowReadout q (extremeLaw q x) a b :=
    mul_pos (peak_pos _ _ _) ((atom_pos h.pos h.lt q a b).trans_le (h.atom a b))
  exact div_pos (pow_pos (mul_pos (hp _ _) (hp _ _)) _) (sq_pos_of_pos (scale_pos m hq))

theorem common_upper (m : ℕ) (h : TestAt q x) (s : Spectrum) :
    targetMoment m q (law s q) ≤ targetMoment m q (extremeLaw q x) :=
  div_le_div_of_nonneg_right
    (ideal_mono m q (law_product_nonneg s q) (h.dominates s)) (sq_nonneg _)

theorem common_lower (T : Table m q) (hq : 2 ≤ q) (h : TestAt q x) :
    targetMoment m q (extremeLaw q x) * (4:ℝ)^missing T ≤ moment T (extremeLaw q x) :=
  moment_margin T hq h.pos h.lt h.atom h.bound

def testSeq (h : TestAt q x) (n : ℕ) : Spectrum :=
  if q=2 then dust x h.pos.le h.lt.le n else two x h.pos.le h.lt.le

theorem test_convergence (T : Table m q) (h : TestAt q x) :
    Tendsto (fun n => raw T (testSeq h n)) atTop (𝓝 (moment T (extremeLaw q x))) := by
  by_cases hq : q=2
  · simp only [raw,moment,testSeq,extremeLaw,if_pos hq,div_eq_mul_inv]
    exact (cost_converges T h.pos.le h.lt.le).mul tendsto_const_nhds
  simp only [raw,testSeq,extremeLaw,if_neg hq,two_law]
  exact tendsto_const_nhds

theorem paired_sup (T : Table m q) (h : TestAt q x) (ht : paired T) :
    IsLUB (Set.range (raw T)) (targetMoment m q (extremeLaw q x)) := by
  constructor
  · rintro _ ⟨s,rfl⟩
    rw [raw,paired_moment T ht]
    exact common_upper m h s
  intro b hb
  rw [←paired_moment T ht]
  exact le_of_tendsto (test_convergence T h)
    (Eventually.of_forall fun n => hb ⟨testSeq h n,rfl⟩)

theorem q2_nonattainment (T : Table m 2) (hm : 0 < m)
    (h : TestAt 2 x) (ht : paired T) (s : Spectrum) :
    raw T s < targetMoment m 2 (extremeLaw 2 x) := by
  obtain ⟨z,hz,hz',hmax⟩ := gate_max
  have z0 : 0 ≤ z := by linarith
  have z1 : z ≤ 1 := by linarith
  rw [raw,paired_moment T ht]
  have e : targetMoment m 2 (law s 2) < targetMoment m 2 (diffuse 2 z) :=
    div_lt_div_of_pos_right (q2_unattained hm hmax s) (sq_pos_of_pos (scale_pos m (by decide)))
  refine e.trans_le ?_
  rw [←paired_moment T ht]
  refine le_of_tendsto (x:=atTop) (f:=fun n => raw T (dust z z0 z1 n)) ?_ ?_
  · unfold raw moment
    simp only [div_eq_mul_inv]
    exact (cost_converges T z0 z1).mul tendsto_const_nhds
  exact Eventually.of_forall fun n => (paired_sup T h ht).1 ⟨dust z z0 z1 n,rfl⟩

/-! Finite randomization with one fixed law across state dimensions. -/

structure Mix (m q : ℕ) where
  n : ℕ
  T : Fin n → Table m q
  p : Fin n → ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def mixed (D : Mix m q) (s : Spectrum) := ∑ i, D.p i * raw (D.T i) s
def penalty (D : Mix m q) := ∑ i, D.p i * (4:ℝ)^missing (D.T i)
def allPaired (D : Mix m q) := ∀ i, 0 < D.p i → paired (D.T i)

theorem mix_convergence (D : Mix m q) (h : TestAt q x) :
    Tendsto (fun n => mixed D (testSeq h n)) atTop
      (𝓝 (∑ i, D.p i * moment (D.T i) (extremeLaw q x))) := by
  unfold mixed
  exact tendsto_finset_sum (f:=fun i n => D.p i * raw (D.T i) (testSeq h n))
    (a:=fun i => D.p i * moment (D.T i) (extremeLaw q x)) univ
    (fun i _ => tendsto_const_nhds.mul (test_convergence (D.T i) h))

theorem mix_penalty (D : Mix m q) (hq : 2 ≤ q) (h : TestAt q x)
    {U : ℝ} (upper : ∀ s : Spectrum, mixed D s ≤ U) :
    targetMoment m q (extremeLaw q x) * penalty D ≤ U := by
  have lim := le_of_tendsto (mix_convergence D h)
    (Eventually.of_forall fun n => upper (testSeq h n))
  rw [penalty,mul_sum]
  refine le_trans (sum_le_sum (fun i _ => ?_)) lim
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (common_lower (D.T i) hq h) (D.nn i)

theorem penalty_strict (D : Mix m q) (hs : ¬allPaired D) : 1 < penalty D := by
  unfold allPaired at hs
  push_neg at hs
  obtain ⟨j,hp,hj⟩ := hs
  have hne := (missing_zero (D.T j)).not.mpr hj
  have hg : 1 < (4:ℝ)^missing (D.T j) := one_lt_pow₀ (by norm_num) hne
  calc
    _ = ∑ i, D.p i := D.total.symm
    _ < _ := by
      unfold penalty
      refine sum_lt_sum (fun i _ => ?_) ⟨j,mem_univ _,?_⟩
      · exact le_mul_of_one_le_right (D.nn i) (one_le_pow₀ (by norm_num))
      · exact lt_mul_of_one_lt_right hp hg

theorem mixed_paired (D : Mix m q) (hs : allPaired D) (s : Spectrum) :
    mixed D s = targetMoment m q (law s q) := by
  calc
    _ = ∑ i, D.p i * targetMoment m q (law s q) := by
      unfold mixed
      refine sum_congr rfl ?_
      intro i _
      rcases (D.nn i).eq_or_lt with e | p
      · rw [←e,zero_mul,zero_mul]
      · rw [raw,paired_moment _ (hs i p)]
    _ = _ := by rw [←sum_mul,D.total,one_mul]

/-- Sharp minimax comparison, including randomized tables.
Every universal upper bound for a fixed finite mixture must pay
its average penalty. Exactly the laws supported on paired tables
achieve the paired minimum. -/
theorem raw_minimax (m : ℕ) (hq : 2 ≤ q) :
    ∃ V : ℝ, 0 < V ∧
      (∃ T : Table m q, paired T ∧ IsLUB (Set.range (raw T)) V) ∧
      (∀ D : Mix m q, ∀ U : ℝ, (∀ s : Spectrum, mixed D s ≤ U) → V * penalty D ≤ U) ∧
      (∀ D : Mix m q, (∀ s : Spectrum, mixed D s ≤ V) ↔ allPaired D) := by
  obtain ⟨x,h⟩ := common_witness hq
  obtain ⟨T,ht⟩ := paired_exists m hq
  have hpos := common_positive m hq h
  refine ⟨_,hpos,⟨T,ht,paired_sup T h ht⟩,fun D _ => mix_penalty D hq h,?_⟩
  intro D
  constructor
  · intro upper
    by_contra hbad
    have hlt := mul_lt_mul_of_pos_left (penalty_strict D hbad) hpos
    rw [mul_one] at hlt
    exact not_le_of_gt hlt (mix_penalty D hq h upper)
  · intro good s
    rw [mixed_paired D good s]
    exact common_upper m h s

/-! Why four is the largest universal base.
For q ≥ 8 take two slots of each endpoint, in a single 22 row
and three pure rows. Compare with two 11 and two pure rows. -/

def merged (hq : 4 ≤ q) : Table 2 q where
  a := fun i => if i = 0 then 2 else 0
  b := fun i => if i = 0 then 2 else 0
  cap := by
    intro i
    split <;> omega
  left := by simp
  right := by simp

theorem merged_missing (hq : 4 ≤ q) : missing (merged hq) = 2 := by
  have h (i : Fin (2*2)) : (merged hq).a i ≠ 1 := by
    unfold merged
    simp only
    split <;> decide
  simp [missing,h]

theorem merged_cost (hq : 4 ≤ q) (f : Local) :
    cost (merged hq) f = f 0 0 ^ 3 * f 2 2 := by
  change (∏ i : Fin 4, f (if i=0 then 2 else 0) (if i=0 then 2 else 0)) = _
  rw [Fin.prod_univ_succ]
  simp
  ring

theorem row_quad (q : ℕ) (x : ℝ) :
    w q 2 2 x = (x^2)^(q-4) * (1-x^2)^4 := by
  simp only [w, Nat.reduceAdd]
  ring

theorem peak_quad (hq : 4 ≤ q) : peak q 2 2 = cap q 4 := by
  obtain ⟨z,hz,he,hu⟩ := row_max q 2 2
  obtain ⟨x,hx,hv⟩ := cap_witness hq (by decide)
  rw [row_quad] at he
  have h := hu x hx
  rw [row_quad,hv] at h
  exact le_antisymm (he.symm.trans_le
    (cap_upper hq (by decide) (sq_nonneg z) (square_range hz))) h

theorem peak_comparison (hq : 4 ≤ q) :
    (v q 2)^4 * peak q 2 2 ≤ 16 * peak q 1 1 ^ 2 := by
  have hv := v_bounds hq (by decide)
  have he : 1 - v q 4 = 2 * (1 - v q 2) := by
    unfold v
    push_cast
    ring
  have hu : v q 4 ≤ (v q 2)^2 := by nlinarith [sq_nonneg (1-v q 2)]
  have ht := pow_le_pow_left₀ hv.1 hu (q-4)
  rw [peak_quad hq,peak_pair (by omega),cap,cap,he]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)) ?_
  rw [show q-2 = q-4+2 by omega,pow_add]
  have hr : (((v q 2)^2)^(q-4)) = ((v q 2)^(q-4))^2 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
  rw [hr]
  exact le_of_eq (by ring)

theorem peak_comparison_cost (hq : 4 ≤ q) :
    (v q 2)^4 * multiplier (merged hq) ≤ 16 * optimalA 2 q := by
  have hp := peak_comparison hq
  rw [multiplier,optimalA,merged_cost,ideal,peak_zero,one_pow,one_mul,one_mul,←mul_div_assoc,
    ←mul_div_assoc]
  exact div_le_div_of_nonneg_right hp (scale_pos 2 (by omega)).le

theorem quad_pair (h : 6 ≤ q) (x : ℝ) :
    w q 2 2 x = (x^2)^(q-6) * (x*(1-x^2))^4 := by
  rw [row_quad,show q-4=q-6+2 by omega,pow_add]
  ring

theorem quad_mono (hq : 6 ≤ q) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ 1/2) :
    w q 2 2 x ≤ w q 2 2 y := by
  have h : ((x*(1-x^2))^2)^2 ≤ ((y*(1-y^2))^2)^2 := by
    have hp := pair_mono (q:=3) (by decide) hx hy hz
    rw [scaled_pair (by decide),scaled_pair (by decide),Nat.sub_self,
      pow_zero,pow_zero,one_mul,one_mul] at hp
    exact pow_le_pow_left₀ (sq_nonneg _) hp 2
  rw [←pow_mul,←pow_mul] at h
  rw [quad_pair hq,quad_pair hq]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hx hy _) _)
    h (by positivity) (by positivity)

theorem quad_identity (hq : 4 ≤ q) (x : ℝ) :
    w q 0 0 x * w q 2 2 x = (w q 1 1 x)^2 := by
  rw [row_zero,row_quad,row_pair,←mul_assoc,←pow_add,mul_pow,
    ←pow_mul (x^2) (q-2),←pow_mul (1-x^2) 2,show q+(q-4)=(q-2)*2 by omega]

theorem quad_tail (hq : 6 ≤ q) (hx : 3/5 ≤ x) (h : x ≤ 1) :
    (1-x)*w q 2 2 (1-x) ≤ small (q-6)*(x*w q 2 2 x) := by
  have h0 : 0 < x := by linarith
  have hy := sub_nonneg.mpr h
  have hsmall : 1-x ≤ 2/3*x := by linarith
  have hcore : (1-x)*(1-(1-x)^2) ≤ x*(1-x^2) := by
    linarith only [mul_le_mul_of_nonneg_left (show 1+(1-x) ≤ 1+x by linarith)
      (mul_nonneg h0.le hy)]
  have hcore0 : 0 ≤ (1-x)*(1-(1-x)^2) :=
    mul_nonneg hy (by nlinarith [mul_nonneg h0.le hy])
  have hs : (1-x)^2 ≤ (2/3*x)^2 := pow_le_pow_left₀ hy hsmall _
  rw [quad_pair hq,quad_pair hq]
  calc
    _ ≤ (2/3*x)*(((2/3*x)^2)^(q-6)*(x*(1-x^2))^4) :=
      mul_le_mul hsmall (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hs _)
        (pow_le_pow_left₀ hcore0 hcore _) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      unfold small
      rw [mul_pow (2/3:ℝ) x 2, mul_pow ((2/3:ℝ)^2) (x^2) (q-6)]
      ring

theorem tail_absorb (hq : 8 ≤ q) :
    v q 2 * (1+small (q-6)) ≤ 1 := by
  have hh := small_times (q-6)
  rw [Nat.cast_sub (show 6 ≤ q by omega),Nat.cast_ofNat] at hh
  have hp := (v_identity q 2 (by omega)).1
  norm_num at hp
  have h8 : (8:ℝ) ≤ q := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by linarith)
  linarith only [hp,hh,congrArg (fun u => u * small (q-6)) hp,
    mul_le_mul_of_nonneg_right (show (q:ℝ)-2 ≤ 2*((q:ℝ)-6+1) by linarith)
      (small_nn (q-6))]

theorem atom_control (hq : 8 ≤ q) (hx : 3/5 ≤ x) (h : x ≤ 1) :
    v q 2 * binary q x 0 0 ≤ x*w q 0 0 x ∧
    v q 2 * binary q x 2 2 ≤ x*w q 2 2 x := by
  have hv := (v_bounds (show 2 ≤ q by omega) (by decide)).1
  have hp : 0 ≤ x := by linarith
  have ht (a b : ℕ) (tail :
      (1-x)*w q a b (1-x) ≤ small (q-6)*(x*w q a b x)) :
      v q 2 * binary q x a b ≤ x * w q a b x := by
    have ee : binary q x a b ≤ (1+small (q-6)) * (x * w q a b x) := by
      rw [binary,add_mul,one_mul]
      exact add_le_add le_rfl tail
    refine (mul_le_mul_of_nonneg_left ee hv).trans ?_
    rw [←mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hp (row_nonneg _ _ _ _)) (tail_absorb hq)
  refine ⟨ht _ _ ?_,ht _ _ (quad_tail (by omega) hx h)⟩
  rcases h.eq_or_lt with e | h1
  · rw [e,sub_self,zero_mul]
    exact mul_nonneg (small_nn _) (mul_nonneg zero_le_one (row_nonneg _ _ _ _))
  exact (zero_tail q hx h1).trans
    (mul_le_mul_of_nonneg_right (small_mono (by omega)) (mul_nonneg hp (row_nonneg _ _ _ _)))

theorem merged_law_compare {f g : Local} (hf : ∀ a b, 0 ≤ f a b)
    (h0 : f 0 0 ≤ g 0 0) (h2 : f 2 2 ≤ g 2 2) :
    (f 0 0)^3 * f 2 2 ≤ (g 0 0)^3 * g 2 2 :=
  mul_le_mul (pow_le_pow_left₀ (hf _ _) h0 _) h2 (hf _ _) (pow_nonneg ((hf _ _).trans h0) _)

theorem binary_quad_bound (hq : 8 ≤ q) (hx : 3/5 ≤ x) (h : x ≤ 1) :
    v q 2 ^ 2 * (binary q x 0 0 ^ 3 * binary q x 2 2)
      ≤ product (binary q x) ^ 2 := by
  obtain ⟨h0,h2⟩ := atom_control hq hx h
  have hx0 : 0 ≤ x := by linarith
  have hn (a b) := (mul_nonneg hx0 (row_nonneg q a b x)).trans (binary_atom q h a b)
  have hv := (v_bounds (show 2 ≤ q by omega) (by decide)).1
  have h11 := binary_atom q h 1 1
  calc
    _ = binary q x 0 0 ^ 2 * ((v q 2 * binary q x 0 0) * (v q 2 * binary q x 2 2)) := by ring
    _ ≤ binary q x 0 0 ^ 2 * ((x*w q 0 0 x) * (x*w q 2 2 x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h0 h2 (mul_nonneg hv (hn _ _)) (mul_nonneg hx0 (row_nonneg _ _ _ _)))
        (sq_nonneg _)
    _ = binary q x 0 0 ^ 2 * (x*w q 1 1 x)^2 := by
      rw [mul_mul_mul_comm x _ x _,quad_identity (by omega),mul_pow,sq x]
    _ ≤ _ := by
      rw [product,mul_pow (binary q x 0 0) _ 2]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hx0 (row_nonneg _ _ _ _)) h11 2) (sq_nonneg _)

theorem uniform_quad_bound (hq : 8 ≤ q) (h : TestAt q x) (s : Spectrum) :
    v q 2 ^ 2 * (law s q 0 0 ^ 3 * law s q 2 2) ≤
      product (extremeLaw q x) ^ 2 := by
  have hq4 : 4 ≤ q := by omega
  have hq6 : 6 ≤ q := by omega
  have hq3 : 3 ≤ q := by omega
  by_cases hi : ∃ i, 3/5 ≤ s.p i
  · obtain ⟨i,hi⟩ := hi
    have he : 1/2 ≤ s.p i := by linarith
    have h0 : law s q 0 0 ≤ binary q (s.p i) 0 0 :=
      project s (w q 0 0) i he (fun _ _ hu hv _ => zero_mono q hu hv)
    have h2 : law s q 2 2 ≤ binary q (s.p i) 2 2 :=
      project s (w q 2 2) i he (fun _ _ => quad_mono hq6)
    refine le_trans (mul_le_mul_of_nonneg_left
      (merged_law_compare (law_nonneg s q) h0 h2) (sq_nonneg _)) ?_
    refine (binary_quad_bound hq hi (entry_le_one s i)).trans ?_
    rw [←two_law q (s.nn i) (entry_le_one s i)]
    exact pow_le_pow_left₀ (law_product_nonneg _ _) (h.dominates _) _
  let z : ℝ := ((3/5:ℝ)^2)^q
  have hu : 0 ≤ z := by unfold z; positivity
  have hs (i) : s.p i ≤ 3/5 := le_of_not_ge (fun he => hi ⟨i,he⟩)
  have h0 : law s q 0 0 ≤ z := by
    have hn := mean_bound s (w q 0 0) (w q 0 0 (3/5)) (fun i => zero_mono q (s.nn i) (hs i))
    rw [row_zero] at hn
    exact hn
  have h2 : law s q 2 2 ≤ 1 := by
    apply mean_bound
    intro i
    rw [row_quad]
    have he : s.p i ^ 2 ≤ 1 := square_range ⟨by linarith [s.nn i],entry_le_one s i⟩
    have t := pow_le_one₀ (n:=4) (sub_nonneg.mpr he) (sub_le_self 1 (sq_nonneg (s.p i)))
    exact (mul_le_of_le_one_right (by positivity) t).trans
      (pow_le_one₀ (sq_nonneg _) he)
  have hsmall : z ≤ (1/4:ℝ)^2 := by
    have hl := pow_le_pow_of_le_one (show (0:ℝ) ≤ (3/5)^2 by norm_num)
      (by norm_num) (show 3 ≤ q by omega)
    exact hl.trans (by norm_num)
  have hv := v_bounds (show 2 ≤ q by omega) (by decide)
  have hl : z * (1/4) ≤ product (extremeLaw q x) := by
    have b := h.dominates (two (4/5) (by norm_num) (by norm_num))
    rw [two_law] at b
    exact (fixed_test hq3).le.trans b
  calc
    _ ≤ law s q 0 0 ^ 3 * law s q 2 2 :=
      mul_le_of_le_one_left (mul_nonneg (pow_nonneg (law_nonneg s q 0 0) _)
        (law_nonneg s q 2 2)) (pow_le_one₀ hv.1 hv.2.le)
    _ ≤ z ^ 3 * 1 := mul_le_mul (pow_le_pow_left₀ (law_nonneg s q 0 0) h0 _)
      h2 (law_nonneg _ _ _ _) (by positivity)
    _ ≤ (z * (1/4))^2 := by
      rw [mul_one,mul_pow,pow_succ z 2]
      exact mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 2

theorem finite_sharp_bound (hq : 8 ≤ q) (h : TestAt q x) (s : Spectrum) :
    v q 2 ^ 6 * raw (merged (by omega : 4 ≤ q)) s ≤
      16 * targetMoment 2 q (extremeLaw q x) := by
  have ht := peak_comparison (q:=q) (by omega)
  have hp := uniform_quad_bound hq h s
  have hnn : 0 ≤ law s q 0 0 ^ 3 * law s q 2 2 :=
    mul_nonneg (pow_nonneg (law_nonneg _ _ _ _) _) (law_nonneg _ _ _ _)
  rw [raw,moment,targetMoment,←mul_div_assoc,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  unfold rowReadout
  rw [cost_mul,ideal_mul,merged_cost,merged_cost,peak_zero,one_pow,one_mul]
  calc
    _ = (v q 2 ^ 4 * peak q 2 2) *
        (v q 2 ^ 2 * (law s q 0 0 ^ 3 * law s q 2 2)) := by ring
    _ ≤ (16 * peak q 1 1 ^ 2) * product (extremeLaw q x) ^ 2 :=
      mul_le_mul ht hp (mul_nonneg (sq_nonneg _) hnn) (by positivity)
    _ = _ := by
      rw [ideal,peak_zero,one_mul,ideal,product]
      ring

theorem nearby_one {c : ℝ} (hc : 4 < c) (N : ℕ) :
    ∃ q : ℕ, 8 ≤ q ∧ N ≤ q ∧ 16 < (v q 2)^6 * c^2 := by
  have hv : Tendsto (fun n : ℕ => v n 2) atTop (𝓝 1) := by
    simpa only [v, Nat.cast_ofNat, sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat 2)
  have hu : Tendsto (fun n : ℕ => (v n 2)^6*c^2) atTop (𝓝 (c^2)) := by
    simpa only [one_pow,one_mul] using (hv.pow 6).mul (tendsto_const_nhds (x:=c^2))
  have hw : ∀ᶠ n : ℕ in atTop, 16 < (v n 2)^6 * c^2 :=
    hu.eventually (lt_mem_nhds (show 16 < c^2 by nlinarith))
  exact ((eventually_ge_atTop 8).and ((eventually_ge_atTop N).and hw)).exists

/-- No base c larger than four is valid for all degrees.
One competitor simultaneously rules it out for the squared
norm cost and the worst raw second moment. -/
theorem sharp_base {c : ℝ} (hc : 4 < c) (N : ℕ) :
    ∃ (q : ℕ) (T B : Table 2 q) (V U : ℝ), 8 ≤ q ∧ N ≤ q ∧
      paired B ∧ missing T = 2 ∧
      multiplier T < multiplier B * c ^ missing T ∧
      IsLUB (Set.range (raw B)) V ∧
      (∀ s : Spectrum, raw T s ≤ U) ∧ U < V * c ^ missing T := by
  obtain ⟨q,hq,hn,hc'⟩ := nearby_one hc N
  have hq2 : 2 ≤ q := by omega
  have hq4 : 4 ≤ q := by omega
  have h0 := v_pos (show 2 < q by omega)
  have hv := (v_bounds hq2 (by decide)).2
  obtain ⟨B,hb⟩ := paired_exists 2 hq2
  obtain ⟨x,h⟩ := common_witness hq2
  let V := targetMoment 2 q (extremeLaw q x)
  have vp : 0 < V := common_positive 2 hq2 h
  have up : 0 < optimalA 2 q := div_pos
    (pow_pos (mul_pos (peak_pos _ _ _) (peak_pos _ _ _)) _) (scale_pos 2 hq2)
  have hh := pow_le_pow_of_le_one h0.le hv.le (show 4 ≤ 6 by decide)
  refine ⟨q,merged hq4,B,V,16*V/(v q 2)^6,hq,hn,hb,merged_missing hq4,?_,
    paired_sup B h hb,?_,?_⟩
  · rw [paired_multiplier B hb,merged_missing]
    have hle := hc'.trans_le (mul_le_mul_of_nonneg_right hh (sq_nonneg c))
    apply lt_of_mul_lt_mul_left _ (pow_nonneg h0.le 4)
    refine (peak_comparison_cost hq4).trans_lt ?_
    rw [mul_left_comm _ (optimalA 2 q) _,mul_comm (16:ℝ)]
    exact mul_lt_mul_of_pos_left hle up
  · intro s
    apply (le_div_iff₀ (pow_pos h0 6)).mpr
    rw [mul_comm]
    exact finite_sharp_bound hq h s
  · rw [merged_missing]
    apply (div_lt_iff₀ (pow_pos h0 6)).mpr
    rw [mul_assoc, mul_comm (c^2),mul_comm (16:ℝ)]
    exact mul_lt_mul_of_pos_left hc' vp

/-! Declaration dependencies -/

#print axioms row_nonneg
#print axioms row_continuous
#print axioms row_max
#print axioms row_le_peak
#print axioms peak_pos
#print axioms row_reflect
#print axioms row_zero
#print axioms row_pair
#print axioms square_range
#print axioms peak_zero
#print axioms peak_eq_zero_side
#print axioms peak_reflect
#print axioms v_identity
#print axioms v_bounds
#print axioms v_pos
#print axioms weighted_bound
#print axioms cap_upper
#print axioms cap_witness
#print axioms peak_pair
#print axioms scale_peak
#print axioms geometric_probe
#print axioms probe_price
#print axioms paired_price_le_one
#print axioms price_4
#print axioms allowance_ge_one
#print axioms slack_bound
#print axioms slack_pos
#print axioms price_factor
#print axioms price_allowance
#print axioms off_pair
#print axioms high_exponent
#print axioms high_factor
#print axioms high_price
#print axioms side_price
#print axioms three_price
#print axioms price_defect
#print axioms zero_defects
#print axioms paired_cost
#print axioms paired_exists
#print axioms endpoints
#print axioms zeros
#print axioms point_cost
#print axioms price_product
#print axioms strict_price
#print axioms sharp_price
#print axioms cost_mul
#print axioms ideal_mul
#print axioms transfer_row
#print axioms transfer_product
#print axioms atom_pos
#print axioms ratio_repr
#print axioms transfer_mean
#print axioms common_moment
#print axioms binary_continuous
#print axioms binary_atom
#print axioms scaled_pair
#print axioms small_nn
#print axioms small_mono
#print axioms small_times
#print axioms small_allowance
#print axioms zero_tail
#print axioms pair_tail
#print axioms binary_slack
#print axioms binary_moment
#print axioms two_law
#print axioms law_nonneg
#print axioms entry_le_one
#print axioms rest_mass
#print axioms rest_bound
#print axioms mean_bound
#print axioms project
#print axioms zero_mono
#print axioms pair_mono
#print axioms pair_quarter
#print axioms small_largest
#print axioms fixed_test
#print axioms binary_domination
#print axioms law_product_nonneg
#print axioms readout_eq
#print axioms ideal_mono
#print axioms law_strict
#print axioms paired_minimax
#print axioms discrepancy_origin
#print axioms impossible
#print axioms forced
#print axioms paired_allowed
#print axioms separate_cases
#print axioms separate_allowed
#print axioms separate_exists
#print axioms separate_cost
#print axioms separate_price
#print axioms feasible_iff
#print axioms separate_continuous
#print axioms left_form
#print axioms left_mono
#print axioms right_mono
#print axioms separate_domination
#print axioms separate_readout
#print axioms separate_minimax
#print axioms defects_double
#print axioms missing_zero
#print axioms inventory
#print axioms scale_pos
#print axioms optimalA_formula
#print axioms paired_multiplier
#print axioms separate_multiplier
#print axioms price_margin
#print axioms direct_moment
#print axioms paired_moment
#print axioms moment_margin
#print axioms best_multiplier
#print axioms effect_bounds
#print axioms exact_response
#print axioms diffuse_formula
#print axioms gate_polynomial
#print axioms gate_small
#print axioms gate_large
#print axioms gate_slack
#print axioms diffuse_ratio
#print axioms diffuse_atom
#print axioms gate_max
#print axioms pSum_bound
#print axioms pSum_repr
#print axioms law_q2
#print axioms finite_positive
#print axioms pSum_lt
#print axioms pSum_strict
#print axioms finite_gate_lt
#print axioms dust_formula
#print axioms dust_converges
#print axioms cost_converges
#print axioms ideal_converges
#print axioms q2_unattained
#print axioms q2_optimum
#print axioms common_witness
#print axioms common_positive
#print axioms common_upper
#print axioms common_lower
#print axioms test_convergence
#print axioms paired_sup
#print axioms q2_nonattainment
#print axioms mix_convergence
#print axioms mix_penalty
#print axioms penalty_strict
#print axioms mixed_paired
#print axioms raw_minimax
#print axioms merged_missing
#print axioms merged_cost
#print axioms row_quad
#print axioms peak_quad
#print axioms peak_comparison
#print axioms peak_comparison_cost
#print axioms quad_pair
#print axioms quad_mono
#print axioms quad_identity
#print axioms quad_tail
#print axioms tail_absorb
#print axioms atom_control
#print axioms merged_law_compare
#print axioms binary_quad_bound
#print axioms uniform_quad_bound
#print axioms finite_sharp_bound
#print axioms nearby_one
#print axioms sharp_base


end SpectralWindow
