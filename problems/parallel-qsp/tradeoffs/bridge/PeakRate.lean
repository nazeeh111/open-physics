import Charge
import LocalPayment
import Assignment

/-! All k evaluation points, with the local enlargement charged at
each point and the remaining powers counted over the two sides. -/
noncomputable section
open Finset PQSP PQSP.Exchange
namespace Tradeoffs.Exchange

def peakRate (k q : ℕ) :=
  angularCost k * base q ^ (k-1) * Real.exp (extra k q / k)

variable {k q : ℕ}

lemma peakRate_pos (k : ℕ) (hq : 1 ≤ q) : 0 < peakRate k q := by
  have ht := base_pos hq
  unfold peakRate angularCost
  positivity

private lemma single_product (q : ℕ) (x : Fin k → ℝ) (i : Fin k) :
    (∏ j, factorAt q x i j) =
    base q ^ (k-1) * Real.exp (∑ j, peakPenalty q x i j) := by
  unfold factorAt
  rw [prod_mul_distrib,← Real.exp_sum]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i),if_pos rfl,one_mul]
  calc
    _ = ∏ _j ∈ (univ.erase i), base q :=
      prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    _ = _ := by simp

private lemma aggregate (x : Fin k → ℝ) (hk : 0 < k) (hq : 1 ≤ q)
    (B : ℝ) (hb : 0 ≤ B) :
    (∏ i, ((∏ j, factorAt q x i j)*(angularCost k * B))) ≤
         (peakRate k q * B)^k := by
  simp_rw [single_product]
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,
      Fintype.card_fin,← Real.exp_sum]
  have ht := base_pos hq
  have hu : 0 < angularCost k := by unfold angularCost; positivity
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (total_penalty hq x))
       (pow_nonneg (pow_nonneg ht.le _) _)) (pow_nonneg (mul_nonneg hu.le hb) _)) ?_
  unfold peakRate
  simp only [mul_pow,← Real.exp_nat_mul]
  rw [mul_div_cancel₀ _ (show (k:ℝ) ≠ 0 from (Nat.cast_pos.mpr hk).ne')]
  exact le_of_eq (by ring)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem local_on_generic {z : ι → ℂ} (hk : 0 < k) (hq : 1 ≤ q)
    (hsize : Fintype.card ι = k*q)
    (hz : Function.Injective z) (hv : ∀ i, (z i).im ≠ 0)
    {c : ι → Fin k} (full : Full c q) (stable : Stable z c)
    {B : ℝ} (hb : 0 ≤ B) (bound : ∀ t : ℝ, |t| ≤ 1 → values z univ t ≤ B)
    (x : Fin k → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∏ i, values z (cell c i) (x i) ≤ peakRate k q * B := by
  let v (i j : Fin k) := values z (cell c j) (x i)
  let a (i j : Fin k) := factorAt q x i j *
    enlarged z (cell c j) (x i) (width q (x i))
  have hv' (i : Fin k) : 0 ≤ v i i := row_nonneg _ _ _
  have ha (i j : Fin k) : 0 ≤ a i j := by
    refine mul_nonneg (factor_pos hq x i j).le ?_
    exact prod_nonneg fun _ _ => add_nonneg (norm_nonneg _) (width_pos hq _).le
  have real_ne (t : ℝ) (i : ι) : (t:ℂ) ≠ z i := by
    intro e
    exact hv i (by rw [← e,Complex.ofReal_im])
  apply (pow_le_pow_iff_left₀ (prod_nonneg fun i _ => hv' i)
    (mul_nonneg (peakRate_pos k hq).le hb) hk.ne').mp
  refine le_trans (diagonal_product v a hv' ha ?_) ?_
  · intro i j
    by_cases hij : i = j
    · subst j
      have inc : v i i ≤ a i i := by
        unfold a v
        rw [factor_self,one_mul]
        exact prod_le_prod (fun _ _ => norm_nonneg _)
          (fun _ _ => le_add_of_nonneg_right (width_pos hq _).le)
      exact mul_le_mul inc inc (hv' _) (ha _ _)
    exact paid_pair hz (separate c hij) ((full i).trans (full j).symm)
      (stable i j hij) (real_ne _) (real_ne _) (width_pos hq _) (width_pos hq _)
      (factor_bounds hq x hx hij) (factor_bounds hq x hx (Ne.symm hij))
  · refine le_trans ?_ (aggregate x hk hq B hb)
    refine prod_le_prod (fun i _ => prod_nonneg fun j _ => ha i j) fun i _ => ?_
    unfold a enlarged cell
    rw [prod_mul_distrib,prod_fiberwise univ c
      (fun r => ‖(x i:ℂ)-z r‖ + width q (x i))]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => (factor_pos hq x i j).le)
    exact angular_enlargement bound (hx i) (by rw [card_univ,hsize]) hk hq

end Tradeoffs.Exchange
