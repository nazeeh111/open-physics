import PQSP.Cross
import PQSP.Omit

/-! The exchange ratio and the summed single deletions give a quadratic estimate. -/
noncomputable section
namespace PQSP.Exchange
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {z : ι → ℂ}

omit [Fintype ι] [DecidableEq ι] in
lemma row_nonneg (z : ι → ℂ) (A : Finset ι) (t : ℂ) : 0 ≤ row z A t :=
  prod_nonneg fun _ _ => norm_nonneg _

omit [Fintype ι] [DecidableEq ι] in
lemma positive_at (A : Finset ι) {x : ℂ} (hx : ∀ i, x ≠ z i) : 0 < row z A x :=
  prod_pos fun i _ => norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))

lemma cost_times_product {x : ℝ} (hx : ∀ i, (x:ℂ) ≠ z i) :
    costRow z univ (x:ℂ) * values z univ x = Fintype.card ι * values z univ x +
        2*∑ i, values z (univ.erase i) x := by
  have hh (i : ι) :
      (1+2/‖(x:ℂ)-z i‖)*values z univ x =
        values z univ x + 2*values z (univ.erase i) x := by
    have he : values z univ x = ‖(x:ℂ)-z i‖*values z (univ.erase i) x :=
      (mul_prod_erase univ _ (mem_univ i)).symm
    rw [add_mul,one_mul,he,← mul_assoc,div_mul_cancel₀ _
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx _)))]
  rw [costRow,sum_mul]
  simp_rw [hh]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_sum]

lemma cost_factor {n : ℕ} (hn : Fintype.card ι = n) (hn' : 0 < n)
    (A : Finset ι) {B : ℝ} (hb : 0 ≤ B) (h : ∀ t : ℝ, |t| ≤ 1 → values z univ t ≤ B)
    {x : ℝ} (hx : |x| ≤ 1) (hx' : ∀ i, (x:ℂ) ≠ z i) :
    (1+costRow z A (x:ℂ)) * values z univ x ≤ 98*(n:ℝ)^2*B := by
  have child : costRow z A (x:ℂ) ≤ costRow z univ (x:ℂ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by positivity)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hm : ∑ i, values z (univ.erase i) x ≤ 48*(n:ℝ)^2*B := by
    simpa only [card_univ,hn] using sum_deletions hb h hx
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl child)
    (show 0 ≤ values z univ x from row_nonneg _ _ _)).trans ?_
  rw [add_mul,one_mul,cost_times_product hx',hn]
  have hh := mul_le_mul_of_nonneg_left (h x hx) (show 0 ≤ (n:ℝ) by positivity)
  have hq : 1+(n:ℝ) ≤ 2*(n:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hq hb,h x hx]

private lemma combine {A B C D X Y K : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (hc : 0 < C) (hd : 0 ≤ D) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hk : 0 ≤ K)
    (h : A/B*(D/C) ≤ 1+Y*X) (h1 : (1+X)*(A*B) ≤ K) (h2 : (1+Y)*(C*D) ≤ K) :
    A*D ≤ K := by
  have h' : A/B*(D/C) ≤ (1+X)*(1+Y) := h.trans (by nlinarith)
  apply le_of_sq_le_sq _ hk
  calc
    _ = A/B*(D/C)*((A*B)*(C*D)) := by field_simp; ring
    _ ≤ (1+X)*(1+Y)*((A*B)*(C*D)) := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = ((1+X)*(A*B))*((1+Y)*(C*D)) := by ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul h1 h2 (by positivity) hk

lemma pair_bound {n : ℕ} (hn : Fintype.card ι = n) (hn' : 0 < n)
    (hz : Function.Injective z) (hv : ∀ i, (z i).im ≠ 0)
    {A : Finset ι} (hc : A.card = Aᶜ.card)
    (he : ∀ i ∈ A, ∀ j ∈ Aᶜ, row z (A.erase i) (z j)*row z (Aᶜ.erase j) (z i) ≤
      row z (A.erase i) (z i)*row z (Aᶜ.erase j) (z j))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ t : ℝ, |t| ≤ 1 → values z univ t ≤ B)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    values z A x * values z Aᶜ y ≤ 98*(n:ℝ)^2*B := by
  have real_ne (t : ℝ) (i : ι) : (t:ℂ) ≠ z i := by
    intro e
    exact hv i (by rw [← e,Complex.ofReal_im])
  have hxy : ‖(x:ℂ)-y‖ ≤ 2 := by
    have e := norm_sub_le (x:ℂ) (y:ℂ)
    rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at e
    linarith
  have mul (t : ℝ) : values z univ t = row z A (t:ℂ)*row z Aᶜ (t:ℂ) :=
    (prod_mul_prod_compl A (fun i => ‖(t:ℂ)-z i‖)).symm
  have h1 := cost_factor hn hn' Aᶜ hb h hx (real_ne _)
  have h2 := cost_factor hn hn' A hb h hy (real_ne _)
  rw [mul] at h1 h2
  exact combine (row_nonneg _ _ _) (positive_at _ (real_ne x)) (positive_at _ (real_ne y))
    (row_nonneg _ _ _) (cost_nonneg _ _ _) (cost_nonneg _ _ _) (by positivity)
    (cross_ratio hz disjoint_compl_right hc he hxy
      (fun i _ => real_ne x i) (fun i _ => real_ne y i)) h1 h2
end PQSP.Exchange
