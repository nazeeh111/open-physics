import PQSP.PeakBound

/-! A diagonal estimate from independent cross bounds, and the cost of
paying for a single reciprocal sum by an additive enlargement. -/
noncomputable section
open Finset PQSP PQSP.Exchange
namespace Tradeoffs.Exchange

theorem diagonal_product {k : ℕ} (v a : Fin k → Fin k → ℝ)
    (hv : ∀ i, 0 ≤ v i i) (ha : ∀ i j, 0 ≤ a i j)
    (cross : ∀ i j, v i i * v j j ≤ a i j * a j i) :
    (∏ i, v i i)^k ≤ ∏ i, ∏ j, a i j := by
  apply le_of_sq_le_sq _ (prod_nonneg fun i _ => prod_nonneg fun j _ => ha i j)
  have h : (∏ i, ∏ j, v i i * v j j) ≤ ∏ i, ∏ j, a i j * a j i :=
    prod_le_prod (fun i _ => prod_nonneg fun j _ => mul_nonneg (hv i) (hv j))
      (fun i _ => prod_le_prod (fun j _ => mul_nonneg (hv i) (hv j))
        (fun j _ => cross i j))
  have l : (∏ i, ∏ j : Fin k, v i i * v j j) =
      ((∏ i, v i i)^k)^2 := by
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow,sq]
  have r : (∏ i, ∏ j, a i j * a j i) = (∏ i, ∏ j, a i j)^2 := by
    simp only [prod_mul_distrib]
    rw [prod_comm (f:=fun i j => a j i),sq]
  rw [l,r] at h
  exact h

theorem diagonal {k : ℕ} (hk : 0 < k) (v a : Fin k → Fin k → ℝ)
    (hv : ∀ i, 0 ≤ v i i) (ha : ∀ i j, 0 ≤ a i j)
    (cross : ∀ i j, v i i * v j j ≤ a i j * a j i)
    {B : ℝ} (hb : 0 ≤ B) (rows : ∀ i, ∏ j, a i j ≤ B) :
    ∏ i, v i i ≤ B := by
  have hp : 0 ≤ ∏ i, v i i := prod_nonneg fun i _ => hv i
  apply (pow_le_pow_iff_left₀ hp hb hk.ne').mp
  refine (diagonal_product v a hv ha cross).trans ?_
  exact (prod_le_prod (fun i _ => prod_nonneg fun j _ => ha i j)
    (fun i _ => rows i)).trans_eq (by simp)

variable {ι : Type} {z : ι → ℂ}

lemma sum_to_prod (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    1 + ∑ i ∈ s, w i ≤ ∏ i ∈ s, (1+w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith [hw i]))
    linarith [mul_nonneg (hw i) (sum_nonneg (s:=s) fun j _ => hw j)]

def enlarged (z : ι → ℂ) (s : Finset ι) (x h : ℝ) :=
  ∏ i ∈ s, (‖(x:ℂ)-z i‖+h)

lemma pay (s : Finset ι) {x h C : ℝ} (hx : ∀ i, (x:ℂ) ≠ z i)
    (hh : 0 < h) (hc : 1+(s.card:ℝ) ≤ C) (hp : 2 ≤ C*h) :
    (1+costRow z s (x:ℂ))*values z s x ≤ C * enlarged z s x h := by
  let d := fun i => ‖(x:ℂ)-z i‖
  have hd (i : ι) : 0 < d i := norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))
  have h0 : 0 ≤ C := by linarith
  have e : enlarged z s x h = (∏ i ∈ s, (1+h/d i))*values z s x := by
    rw [enlarged,values,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      change d i+h=(1+h/d i)*d i
      rw [add_mul,one_mul,div_mul_cancel₀ _ (hd i).ne']
  rw [e,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ values z s x from row_nonneg _ _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_to_prod s (fun i => h/d i) fun i => div_nonneg hh.le (hd i).le) h0)
  unfold costRow
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← add_assoc,
      mul_add,mul_one,mul_sum]
  apply add_le_add hc
  exact sum_le_sum fun i _ => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hp (hd i).le

lemma cross_pay (A B : Finset ι) {x y h C : ℝ}
    (hx : ∀ i, (x:ℂ) ≠ z i) (hy : ∀ i, (y:ℂ) ≠ z i)
    (hh : 0 < h) (ha : 1+(A.card:ℝ) ≤ C) (hb : 1+(B.card:ℝ) ≤ C) (hp : 2 ≤ C*h)
    (cross : row z A (x:ℂ) / row z B (x:ℂ) * (row z B (y:ℂ) / row z A (y:ℂ)) ≤
       1 + costRow z A (y:ℂ) * costRow z B (x:ℂ)) :
    values z A x * values z B y ≤
       C * enlarged z B x h * (C * enlarged z A y h) := by
  have pb : 0 < values z B x := positive_at _ hx
  have pa : 0 < values z A y := positive_at _ hy
  have c1 := cost_nonneg z B (x:ℂ)
  have c2 := cost_nonneg z A (y:ℂ)
  have hh' : values z A x / values z B x * (values z B y / values z A y) ≤
      (1+costRow z B (x:ℂ)) * (1+costRow z A (y:ℂ)) :=
    cross.trans (by nlinarith)
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos pb pa)] at hh'
  have h1 := pay B hx hh hb hp
  have h2 := pay A hy hh ha hp
  refine le_trans hh' ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

end Tradeoffs.Exchange
