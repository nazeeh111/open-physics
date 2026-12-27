import Angular
import Position

/-! Directed factors for a pair of evaluation points. -/
noncomputable section
open Finset
namespace Tradeoffs.Exchange

def sideOf (x : ℝ) : Bool := decide (0 ≤ x)
def depth (q : ℕ) (x : ℝ) := -Real.log (height q x)
def base (q : ℕ) := 192*(q:ℝ)*loss q

variable {k q : ℕ}

lemma base_pos (hq : 1 ≤ q) : 0 < base q := by
  have hl : 0 < loss q := by linarith [loss_one q]
  unfold base
  positivity

lemma depth_bounds (hq : 1 ≤ q) (x : ℝ) : 0 ≤ depth q x ∧ depth q x ≤ Real.log q := by
  obtain ⟨ha,hb,hc⟩ := height_bounds hq x
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hh := Real.log_le_log (by positivity) hb
  rw [Real.log_inv] at hh
  exact ⟨neg_nonneg.mpr (Real.log_nonpos ha.le hc),by unfold depth; linarith⟩

private lemma same_side (q : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hs : sideOf y = sideOf x) :
    |x-y| ≤ (max (height q x) (height q y))^2 := by
  have h (t : ℝ) (ht : |t| ≤ 1) : 1-|t| ≤ (height q t)^2 := by
    calc
      _ = (Real.sqrt (1-|t|))^2 := (Real.sq_sqrt (sub_nonneg.mpr ht)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have h1 := (h x hx).trans (pow_le_pow_left₀
    (show 0 ≤ height q x from le_max_of_le_right (Real.sqrt_nonneg _))
    (le_max_left _ (height q y)) 2)
  have h2 := (h y hy).trans (pow_le_pow_left₀
    (show 0 ≤ height q y from le_max_of_le_right (Real.sqrt_nonneg _))
    (le_max_right (height q x) _) 2)
  have e : 0 ≤ y ↔ 0 ≤ x := by simpa [sideOf] using hs
  apply abs_le.mpr
  by_cases h₀ : 0 ≤ x
  · rw [abs_of_nonneg h₀] at hx h1
    rw [abs_of_nonneg (e.mpr h₀)] at hy h2
    constructor <;> linarith
  · rw [abs_of_neg (lt_of_not_ge h₀)] at hx h1
    rw [abs_of_neg (lt_of_not_ge (mt e.mp h₀))] at hy h2
    constructor <;> linarith

def peakPenalty (q : ℕ) (x : Fin k → ℝ) (i j : Fin k) :=
  penalty (fun r => sideOf (x r)) (fun r => depth q (x r)) i j

def factorAt (q : ℕ) (x : Fin k → ℝ) (i j : Fin k) :=
  (if j = i then (1:ℝ) else base q) * Real.exp (peakPenalty q x i j)

@[simp] lemma factor_self (q : ℕ) (x : Fin k → ℝ) (i : Fin k) :
    factorAt q x i i = 1 := by simp [factorAt,peakPenalty,penalty]

lemma factor_pos (hq : 1 ≤ q) (x : Fin k → ℝ) (i j : Fin k) :
    0 < factorAt q x i j := by
  unfold factorAt
  exact mul_pos (by split <;> first | exact base_pos hq | norm_num) (Real.exp_pos _)

private lemma depth_exp (hq : 1 ≤ q) (x y : ℝ) :
    Real.exp (2*min (depth q x) (depth q y)) =
       ((max (height q x) (height q y))^2)⁻¹ := by
  have hx := (height_bounds hq x).1
  have hy := (height_bounds hq y).1
  have h : min (depth q x) (depth q y) = -Real.log (max (height q x) (height q y)) := by
    unfold depth
    rcases le_total (height q x) (height q y) with e|e
    · rw [max_eq_right e,min_eq_right (neg_le_neg (Real.log_le_log hx e))]
    · rw [max_eq_left e,min_eq_left (neg_le_neg (Real.log_le_log hy e))]
  rw [h,mul_neg,Real.exp_neg,two_mul,Real.exp_add,Real.exp_log (lt_max_of_lt_left hx),sq]

lemma factor_bounds (hq : 1 ≤ q) (x : Fin k → ℝ) (hx : ∀ i, |x i| ≤ 1)
    {i j : Fin k} (hne : i ≠ j) :
    1 ≤ factorAt q x i j ∧ |x i - x j| ≤ factorAt q x i j * width q (x i) := by
  have hi := (height_bounds hq (x i)).1
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hl := loss_one q
  have hl' : 0 < loss q := by linarith
  have he : factorAt q x i j * width q (x i) =
      if sideOf (x j) = sideOf (x i)
      then 2 * (max (height q (x i)) (height q (x j)))^2 else 2 := by
    unfold factorAt peakPenalty penalty width base
    rw [if_neg hne.symm,if_neg hne,Real.exp_sub]
    have he : Real.exp (depth q (x i)) = (height q (x i))⁻¹ := by
      rw [depth,Real.exp_neg,Real.exp_log hi]
    rw [he]
    by_cases hs : sideOf (x j) = sideOf (x i)
    · rw [if_pos hs,if_pos hs,depth_exp hq]
      field_simp
      ring
    · rw [if_neg hs,if_neg hs,Real.exp_zero]
      field_simp
      ring
  constructor
  · apply le_of_mul_le_mul_right _ (width_pos hq (x i))
    rw [one_mul,he]
    have small : width q (x i) ≤ (height q (x i))^2 := by
      rw [width,div_le_iff₀ (by positivity),sq,mul_assoc]
      refine le_mul_of_one_le_right hi.le ?_
      have he1 : 1 ≤ height q (x i) * q :=
        (inv_le_iff_one_le_mul₀ hp).mp (height_bounds hq (x i)).2.1
      linarith [mul_le_mul_of_nonneg_left hl
        (show 0 ≤ height q (x i)*q by positivity)]
    split
    · exact small.trans (by
        have := pow_le_pow_left₀ hi.le (le_max_left _ (height q (x j))) 2
        linarith [sq_nonneg (height q (x i))])
    · exact small.trans (by linarith [pow_le_one₀ hi.le (height_bounds hq (x i)).2.2 (n := 2)])
  · rw [he]
    split
    · next hs => linarith [same_side q (hx i) (hx j) hs,abs_nonneg (x i-x j)]
    · linarith [abs_sub (x i) (x j),hx i,hx j]

def extra (k q : ℕ) := 2*(bonus k:ℝ)*Real.log q

theorem total_penalty (hq : 1 ≤ q) (x : Fin k → ℝ) :
    ∑ i, ∑ j, peakPenalty q x i j ≤ extra k q :=
  two_sides (fun r => sideOf (x r)) (fun r => depth q (x r)) (Real.log q)
    (Real.log_nonneg (by exact_mod_cast hq)) (fun i => depth_bounds hq _)

end Tradeoffs.Exchange
