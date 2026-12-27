import Interior
import Inflation
import Harmonic
import Matrix

/-! The simultaneous enlargement uses the distance of each test
point from the two endpoints. -/
noncomputable section
open Finset PQSP PQSP.Exchange
namespace Tradeoffs.Exchange

def height (q : ℕ) (x : ℝ) := max ((q:ℝ)⁻¹) (Real.sqrt (1-|x|))
def width (q : ℕ) (x : ℝ) := height q x / (96*q*loss q)
def angularCost (k : ℕ) := ((16:ℝ) * Real.exp 1)^k

lemma height_bounds {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    0 < height q x ∧ (q:ℝ)⁻¹ ≤ height q x ∧ height q x ≤ 1 := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by linarith
  unfold height
  exact ⟨lt_max_of_lt_left (by positivity),le_max_left _ _,
    max_le (inv_le_one_of_one_le₀ h)
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [abs_nonneg x]⟩)⟩

lemma width_pos {q : ℕ} (hq : 1 ≤ q) (x : ℝ) : 0 < width q x := by
  have hp := (height_bounds hq x).1
  have hl : 0 < loss q := by linarith [loss_one q]
  unfold width
  positivity

variable {ι : Type} {k q : ℕ}

private lemma inner_enlargement {s : Finset ι} {z : ι → ℂ} {B : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → values z s t ≤ B)
    {x : ℝ} (hx : |x| ≤ 1)
    (hn : s.card = k*q) (hk : 0 < k) (hq : 1 ≤ q)
    (hs : height q x ≤ Real.sqrt (1-|x|)) :
    enlarged z s x (width q x) ≤ angularCost k * B := by
  let d := fun i => ‖(x:ℂ)-z i‖
  let a := height q x
  have ha : 0 < a := (height_bounds hq x).1
  let T := fun t : ℝ => a*t/8
  have hd := ranked_bound (h _ hx) T (by
    intro u v _ huv
    unfold T
    gcongr) (by
      intro t j hp _ he
      rw [show 2*T t = a*t/4 by unfold T; ring]
      exact interior_disk h hx ha hs hp he)
  have hl : 0 < loss q := by linarith [loss_one q]
  have ht : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hsqp := square_product d s k hk
  have hh := harmonic_bound s d hn hk
  have hp := mul_le_mul hsqp hh (by positivity) (by positivity)
  unfold angularCost
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul hp hd
    (prod_nonneg fun _ _ => le_max_of_le_left (norm_nonneg _)) (by positivity))
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod (fun i _ => add_nonneg (norm_nonneg _) (width_pos hq x).le) fun i hi => ?_
  let j : ℝ := (lower s d i).card
  have hj : 0 < j := rank_pos d hi
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have H := linear_charge hj hk' (loss_one q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right H
    (le_max_of_le_left (norm_nonneg _) : 0 ≤ max (d i) (ranked T s d i)))
  rw [add_mul,one_mul]
  refine add_le_add (le_max_left _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  change a/(96*q*loss q) ≤ (k:ℝ)/(12*loss q*j) * (a*(j/s.card)/8)
  rw [hn,Nat.cast_mul]
  apply le_of_eq
  field_simp
  ring

theorem angular_enlargement {s : Finset ι} {z : ι → ℂ} {B : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → values z s t ≤ B)
    {x : ℝ} (hx : |x| ≤ 1)
    (hn : s.card = k*q) (hk : 0 < k) (hq : 1 ≤ q) :
    enlarged z s x (width q x) ≤ angularCost k * B := by
  rcases le_total (Real.sqrt (1-|x|)) ((q:ℝ)⁻¹) with hs|hs
  · have ht : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    have hw : width q x ≤ radius s.card k := by
      unfold width height radius
      rw [max_eq_left hs,hn,Nat.cast_mul]
      refine le_trans (div_le_div_of_nonneg_left (by positivity)
         (show 0 < 96*(q:ℝ)*1 by positivity)
         (mul_le_mul_of_nonneg_left (loss_one q) (by positivity))) ?_
      apply le_of_eq
      field_simp
      ring
    refine le_trans ?_ ((simultaneous h hx k hk).trans ?_)
    · exact prod_le_prod (fun i _ => add_nonneg (norm_nonneg _) (width_pos hq x).le)
        (fun i _ => add_le_add le_rfl hw)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
        (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (by norm_num))) _)
        ((prod_nonneg fun _ _ => norm_nonneg _).trans (h _ hx))
  · apply inner_enlargement h hx hn hk hq
    unfold height
    rw [max_eq_right hs]

end Tradeoffs.Exchange
