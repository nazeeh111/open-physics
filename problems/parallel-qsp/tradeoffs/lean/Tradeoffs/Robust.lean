import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The rational correction used by the program planner. -/
noncomputable section
namespace Tradeoffs
open Real Finset

def soft (x : ℝ) : ℝ := 6*x / (6+x^2)

theorem soft_neg (x : ℝ) : soft (-x) = -soft x := by
  simp [soft, neg_div]

private def loss (x : ℝ) : ℝ := log (1+x+x^2/2) - soft x

private lemma pos_quad (x : ℝ) : 0 < 1+x+x^2/2 := by
  nlinarith [sq_nonneg (x+1)]

private lemma loss_diff (x : ℝ) :
    HasDerivAt loss
      (x^3 * ((x+2)^2+14) / ((1+x+x^2/2)*(6+x^2)^2)) x := by
  have hp := (pos_quad x).ne'
  have hr : 6+x^2 ≠ 0 := by positivity
  have id' : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  have l := (((id'.const_add 1).add ((id'.pow 2).div_const 2)).log hp)
  have r := (id'.const_mul 6).div ((id'.pow 2).const_add 6) hr
  convert l.sub r using 1
  generalize he : 1+x+x^2/2 = z at hp ⊢
  field_simp [hp,hr]
  rw [← he]
  ring

theorem soft_exp (x : ℝ) : exp (soft x) ≤ 1+x+x^2/2 := by
  have hc : Continuous loss := continuous_iff_continuousAt.mpr fun y =>
    (loss_diff y).continuousAt
  have h : loss 0 ≤ loss x := by
    rcases le_total 0 x with hx | hx
    · have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
        hc.continuousOn (fun y _ => (loss_diff y).hasDerivWithinAt) (by
          intro y hy
          have h : 0 ≤ y := (show y ∈ Set.Ici (0:ℝ) from interior_subset hy)
          have := pos_quad y
          positivity)
      exact hm (Set.left_mem_Ici) hx hx
    · have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic (0:ℝ))
        hc.continuousOn (fun y _ => (loss_diff y).hasDerivWithinAt) (by
          intro y hy
          have h : y ≤ 0 := (show y ∈ Set.Iic (0:ℝ) from interior_subset hy)
          have := pos_quad y
          have hn : y^3 ≤ 0 := by
            rw [show y^3 = y^2 * y by ring]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)) (by positivity))
      exact hm hx (Set.right_mem_Iic) hx
  have h0 : loss 0 = 0 := by simp [loss,soft]
  rw [h0,loss,sub_nonneg] at h
  exact (exp_le_exp.mpr h).trans_eq (exp_log (pos_quad x))

theorem soft_moment {α : Type*} [Fintype α] (w X : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (t V : ℝ)
    (hv : ∑ i, w i * (X i)^2 ≤ V) :
    (∑ i, w i * exp (soft (t * X i))) ≤
      exp (t * (∑ i, w i * X i) + t^2 * V / 2) := by
  calc
    _ ≤ ∑ i, w i * (1 + t*X i + (t*X i)^2/2) :=
       sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (soft_exp _) (hw i)
    _ = (∑ i, w i) + t * (∑ i, w i * X i) +
          t^2/2 * (∑ i, w i * (X i)^2) := by
      rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    _ ≤ t * (∑ i, w i * X i) + t^2 * V / 2 + 1 := by
      rw [hs]
      linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]
    _ ≤ _ := Real.add_one_le_exp _

/-- Moment bound for a finite independent sample with replacement. -/
theorem soft_samples {α : Type*} [Fintype α] (w X : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (t V : ℝ)
    (hv : ∑ i, w i * (X i)^2 ≤ V) (n : ℕ) :
    (∑ p : Fin n → α, (∏ j, w (p j)) * exp (∑ j, soft (t * X (p j)))) ≤
      exp ((n:ℝ) * (t * (∑ i, w i * X i) + t^2 * V / 2)) := by
  classical
  have h := pow_le_pow_left₀
    (sum_nonneg (s:=univ) (f:=fun i => w i * exp (soft (t*X i)))
      (fun i _ => mul_nonneg (hw i) (exp_pos _).le))
    (soft_moment w X hw hs t V hv) n
  rw [Fintype.sum_pow] at h
  rw [Real.exp_nat_mul]
  simpa only [Real.exp_sum, prod_mul_distrib] using h

/-- One-sided deviation. Reversing the sign of X gives the other tail. -/
theorem soft_tail {α : Type*} [Fintype α] (w X : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (t V : ℝ)
    (hv : ∑ i, w i * (X i)^2 ≤ V) (n : ℕ) :
    (∑ p : Fin n → α, if (n:ℝ) * (t * (∑ i, w i * X i) + t^2 * V) ≤
      ∑ j, soft (t * X (p j)) then ∏ j, w (p j) else 0) ≤
      exp (-(n:ℝ)*t^2*V/2) := by
  classical
  let E := (n:ℝ) * (t * (∑ i, w i * X i) + t^2 * V)
  apply le_of_mul_le_mul_right _ (exp_pos E)
  rw [Finset.sum_mul, ← exp_add]
  have H : -(n:ℝ)*t^2*V/2 + E =
      (n:ℝ) * (t * (∑ i, w i * X i) + t^2 * V / 2) := by unfold E; ring
  rw [H]
  refine le_trans ?_ (soft_samples w X hw hs t V hv n)
  apply sum_le_sum
  intro p _
  have pos : 0 ≤ ∏ j, w (p j) := prod_nonneg fun j _ => hw _
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) pos
  · rw [zero_mul]
    exact mul_nonneg pos (exp_pos _).le

/-- Two-sided finite-sample bound. For the choice t = e/V the threshold
is e on the average of the transformed observations soft(t X)/t. -/
theorem soft_confidence {α : Type*} [Fintype α] (w X : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (t V : ℝ)
    (hv : ∑ i, w i * (X i)^2 ≤ V) (n : ℕ) :
    (∑ p : Fin n → α, if (n:ℝ)*t^2*V ≤
      |(∑ j, soft (t * X (p j))) - n*t*(∑ i, w i * X i)|
      then ∏ j, w (p j) else 0) ≤
      2 * exp (-(n:ℝ)*t^2*V/2) := by
  classical
  have h := soft_tail w X hw hs t V hv n
  have g := soft_tail w X hw hs (-t) V hv n
  simp only [neg_mul,soft_neg,sum_neg_distrib,neg_sq] at g
  rw [show -((n:ℝ)*t^2*V) = -(n:ℝ)*t^2*V by ring] at g
  rw [two_mul]
  refine le_trans ?_ (add_le_add h g)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have pos : 0 ≤ ∏ j, w (p j) := prod_nonneg fun j _ => hw _
  split
  · rename_i ha
    rw [le_abs] at ha
    rcases ha with ha | ha
    · rw [if_pos (by linarith)]
      apply le_add_of_nonneg_right
      split <;> simp [pos]
    · have hc : (n:ℝ) * (-(t * ∑ i, w i * X i) + t^2 * V) ≤
          -(∑ j, soft (t * X (p j))) := by linarith
      rw [if_pos hc]
      apply le_add_of_nonneg_left
      split <;> simp [pos]
  · split_ifs <;> linarith

end Tradeoffs
