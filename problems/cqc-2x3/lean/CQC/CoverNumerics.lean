import CQC.CoverLog
import CQC.CoverGeometry

/-!
Integer comparisons sufficient to certify the lower-left corner of a
supporting-plane region. The Taylor bounds and their integral meaning are
proved in CoverLog. All Boolean calculations below use natural numbers.
-/
namespace CQC.Cover.Numerics
open CQC.Cover.Log CQC.Cover.Geometry

structure Fr where
  n : Nat
  d : Nat
  pos : 0 < d

namespace Fr
noncomputable def val (x : Fr) : ℝ := (x.n : ℝ) / (x.d : ℝ)
def int (n : Nat) : Fr := ⟨n,1,Nat.one_pos⟩
def plus (x y : Fr) : Fr :=
  ⟨x.n*y.d + y.n*x.d, x.d*y.d, Nat.mul_pos x.pos y.pos⟩
def prod (x y : Fr) : Fr := ⟨x.n*y.n,x.d*y.d,Nat.mul_pos x.pos y.pos⟩
def less (x y : Fr) := decide (x.n*y.d < y.n*x.d)
theorem positive (x : Fr) : 0 < (x.d : ℝ) := by exact_mod_cast x.pos
theorem nonnegative (x : Fr) : 0 ≤ x.val := div_nonneg (by positivity) x.positive.le
theorem int_val (n : Nat) : (int n).val = n := by simp [int,val]
theorem plus_val (x y : Fr) : (x.plus y).val = x.val + y.val := by
  have a := x.positive
  have b := y.positive
  simp only [plus, val, Nat.cast_add, Nat.cast_mul]
  field_simp
theorem prod_val (x y : Fr) : (x.prod y).val = x.val * y.val := by
  simp only [prod, val, Nat.cast_mul, div_mul_div_comm]
theorem less_val {x y : Fr} (h : less x y = true) : x.val < y.val := by
  simp only [less, decide_eq_true_eq] at h
  apply (div_lt_div_iff₀ x.positive y.positive).mpr
  exact_mod_cast h
theorem under {x : Fr} (h : x.n < x.d) : x.val < 1 := by
  apply (div_lt_one x.positive).mpr
  exact_mod_cast h

def poly (x : Fr) (m : Nat) : Nat → Fr
  | 0 => int 0
  | k+1 => plus ⟨x.n,x.d*(2*m+1),Nat.mul_pos x.pos (by omega)⟩
        ((x.prod x).prod (poly x (m+1) k))

theorem poly_val (x : Fr) (m k : Nat) :
    partialSum x.val m k = x.val^(2*m) * (x.poly m k).val := by
  induction k generalizing m with
  | zero => simp [poly, partialSum, int_val]
  | succ k ih =>
    rw [partialSum, ih, poly, plus_val, prod_val, prod_val]
    have s : (⟨x.n,x.d*(2*m+1),Nat.mul_pos x.pos (by omega)⟩ : Fr).val =
        x.val / ((2*m+1:Nat):ℝ) := by
      simp only [val, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [s, show 2*(m+1) = 2*m+2 by omega, pow_add x.val (2*m) 2,
        pow_add x.val (2*m) 1]
    ring

def lower (x : Fr) := x.poly 0 23
def upper (x : Fr) (hx : x.n < x.d) :=
  plus (lower x)
    ⟨x.n^47, x.d^46*(x.d-x.n), Nat.mul_pos (pow_pos x.pos _) (Nat.sub_pos_of_lt hx)⟩

theorem bounds {x : Fr} (hx : x.n < x.d) :
    x.lower.val ≤ atanh x.val ∧ atanh x.val ≤ (x.upper hx).val := by
  have h := partial_bounds x.nonnegative (under hx) 23
  rw [poly_val] at h
  simp only [Nat.mul_zero, pow_zero, one_mul] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  unfold upper lower
  rw [plus_val]
  congr 1
  have hd := x.positive
  have hn : (x.n:ℝ) < x.d := by exact_mod_cast hx
  have he : 0 < (x.d:ℝ) - x.n := sub_pos.mpr hn
  simp only [val, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hx.le]
  rw [show 1 - (x.n:ℝ) / x.d = (x.d - (x.n:ℝ))/x.d by field_simp]
  norm_num
  field_simp
  ring

end Fr

def third : Fr := ⟨1,3,by decide⟩
def shift (x : Fr) (k : Nat) := 2^k*(x.d-x.n)
def reduced (x : Fr) (k : Nat) : Fr :=
  ⟨x.d+x.n-shift x k,x.d+x.n+shift x k,
    by have := x.pos; omega⟩

theorem reduced_lt (x : Fr) (k : Nat) (h : x.n < x.d) :
    (reduced x k).n < (reduced x k).d := by
  have h0 : 0 < shift x k := Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt h)
  simp only [reduced]
  omega

theorem split_log {x y : ℝ} {k : Nat} (hx : 0 ≤ x) (hx' : x < 1)
    (hy : 0 ≤ y) (hy' : y < 1)
    (h : (1+x)/(1-x) = 2^k*((1+y)/(1-y))) :
    atanh x = (k:ℝ)*atanh third.val + atanh y := by
  have eq : ∀ t : ℝ, 0 ≤ t → t < 1 → atanh t = Real.log ((1+t)/(1-t))/2 := by
    intro t h0 h1
    unfold atanh
    rw [Real.log_div (by positivity) (by linarith)]
  rw [eq x hx hx', eq y hy hy', eq third.val third.nonnegative (Fr.under (by decide)), h,
      Real.log_mul (by positivity) (div_ne_zero (by positivity) (by linarith)),
      Real.log_pow, show (1+third.val)/(1-third.val) = 2 by norm_num [third, Fr.val]]
  ring

theorem reduced_log {x : Fr} {k : Nat} (hx : x.n < x.d)
    (hk : shift x k ≤ x.d+x.n) :
    atanh x.val = (k:ℝ)*atanh third.val + atanh (reduced x k).val := by
  apply split_log x.nonnegative (Fr.under hx) (reduced x k).nonnegative
        (Fr.under (reduced_lt x k hx))
  have hd := x.positive
  have hn : (x.n:ℝ) < x.d := by exact_mod_cast hx
  have he : 0 < (x.d:ℝ) - x.n := sub_pos.mpr hn
  have ht : 0 < (shift x k:ℝ) := by
    unfold shift
    exact_mod_cast Nat.mul_pos (by positivity : 0 < (2:Nat)^k) (Nat.sub_pos_of_lt hx)
  have hu : 0 < (x.d:ℝ)+x.n+shift x k := by positivity
  have ht' : (shift x k:ℝ) = 2^k*((x.d:ℝ)-x.n) := by
    simp only [shift, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hx.le]
  simp only [Fr.val, reduced, Nat.cast_sub hk, Nat.cast_add]
  rw [show 1 - (x.n:ℝ) / x.d = (x.d - (x.n:ℝ))/x.d by field_simp,
      show 1 + (x.n:ℝ) / x.d = (x.d + (x.n:ℝ))/x.d by field_simp]
  have eq : ∀ (a b : ℝ), 0 < a → 0 < b →
      (1+(a-b)/(a+b))/(1-(a-b)/(a+b)) = a/b := by
    intro a b ha hb
    have hpos : 0 < a+b := by positivity
    rw [show 1-(a-b)/(a+b) = (2*b)/(a+b) by field_simp; ring]
    field_simp
    ring
  rw [eq _ _ (by positivity) ht, ht']
  field_simp
  ring

def low (x : Fr) (k : Nat) := ((Fr.int k).prod third.lower).plus (reduced x k).lower
def high (x : Fr) (k : Nat) (h : x.n < x.d) :=
  ((Fr.int k).prod (third.upper (by decide))).plus ((reduced x k).upper (reduced_lt x k h))

theorem log_bounds {x : Fr} {k : Nat} (hx : x.n < x.d)
    (hk : shift x k ≤ x.d+x.n) :
    (low x k).val ≤ atanh x.val ∧ atanh x.val ≤ (high x k hx).val := by
  have h := Fr.bounds (x:=third) (by decide)
  have a := Fr.bounds (reduced_lt x k hx)
  unfold low high
  simp only [Fr.plus_val, Fr.prod_val, Fr.int_val, reduced_log hx hk]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left h.1 (by positivity)) a.1,
         add_le_add (mul_le_mul_of_nonneg_left h.2 (by positivity)) a.2⟩

end CQC.Cover.Numerics
