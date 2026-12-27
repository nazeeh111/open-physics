import Assignment
import Inflation
import Matrix
import PQSP.Closure

/-! The k-row argument. All locations of evaluation are independent. -/
noncomputable section
open Finset PQSP PQSP.Exchange Filter Topology
namespace Tradeoffs.Exchange

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k q : ℕ}

def rate (k q : ℕ) : ℝ := (12288*(q:ℝ)^2)^(k-1)

private lemma charge (i : Fin k) (C : ℝ) :
    (∏ j, if j = i then (1:ℝ) else C) = C^(k-1) := by
  rw [← mul_prod_erase _ _ (mem_univ i),if_pos rfl,one_mul]
  calc
    _ = ∏ _j ∈ (univ.erase i), C :=
      prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    _ = _ := by simp

private lemma params (hk : 2 ≤ k) (hq : 1 ≤ q) :
    0 < radius (k*q) (k-1) ∧ 1+(q:ℝ) ≤ 768*(q:ℝ)^2 ∧
    2 ≤ 768*(q:ℝ)^2 * radius (k*q) (k-1) := by
  have hu : 0 < (↑(k-1) : ℝ) := by exact_mod_cast (by omega : 0 < k-1)
  have hb : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hc : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have he : (k:ℝ) ≤ 2*↑(k-1) := by exact_mod_cast (by omega : k ≤ 2*(k-1))
  unfold radius
  push_cast only [Nat.cast_mul]
  refine ⟨by positivity, by nlinarith, ?_⟩
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le he 2)
    (sq_nonneg (q:ℝ))]

theorem on_generic {z : ι → ℂ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hsize : Fintype.card ι = k*q)
    (hz : Function.Injective z) (hv : ∀ i, (z i).im ≠ 0)
    {c : ι → Fin k} (full : Full c q) (stable : Stable z c)
    {B : ℝ} (hb : 0 ≤ B) (bound : ∀ t : ℝ, |t| ≤ 1 → values z univ t ≤ B)
    (x : Fin k → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∏ i, values z (cell c i) (x i) ≤ rate k q * B := by
  let C := 768*(q:ℝ)^2
  let h := radius (k*q) (k-1)
  let v (i j : Fin k) := values z (cell c j) (x i)
  let a (i j : Fin k) := (if j=i then (1:ℝ) else C) * enlarged z (cell c j) (x i) h
  obtain ⟨hh,hc,hp⟩ := params hk hq
  have hh' : 0 < h := hh
  have ht : 0 ≤ C := by unfold C; positivity
  have hv' (i : Fin k) : 0 ≤ v i i := row_nonneg _ _ _
  have ha (i j : Fin k) : 0 ≤ a i j := by
    refine mul_nonneg (by split <;> first | exact zero_le_one | exact ht) ?_
    exact prod_nonneg fun _ _ => by positivity
  have real_ne (t : ℝ) (i : ι) : (t:ℂ) ≠ z i := by
    intro e
    exact hv i (by rw [← e,Complex.ofReal_im])
  have rowcost (i : Fin k) : 1+((cell c i).card:ℝ) ≤ C := by
    rw [full i]
    exact hc
  refine diagonal (by omega : 0 < k) v a hv' ha ?_ (by unfold rate; positivity) ?_
  · intro i j
    by_cases hij : i = j
    · subst j
      have inc : v i i ≤ a i i := by
        unfold a v
        rw [if_pos rfl,one_mul]
        exact prod_le_prod (fun _ _ => norm_nonneg _)
          (fun _ _ => le_add_of_nonneg_right hh'.le)
      exact mul_le_mul inc inc (hv' _) (ha _ _)
    have hxy : ‖(x i:ℂ)-x j‖ ≤ 2 := by
      have e := norm_sub_le (x i:ℂ) (x j:ℂ)
      rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at e
      linarith [hx i,hx j]
    have pair := cross_ratio hz (separate c hij) ((full i).trans (full j).symm)
      (stable i j hij) hxy (fun l _ => real_ne _ l) (fun l _ => real_ne _ l)
    unfold a
    rw [if_neg (Ne.symm hij),if_neg hij]
    exact cross_pay _ _ (real_ne _) (real_ne _) hh (rowcost i) (rowcost j) hp pair
  · intro i
    have hs := simultaneous bound (hx i) (k-1) (by omega)
    rw [card_univ,hsize] at hs
    unfold a enlarged cell
    rw [prod_mul_distrib, charge, prod_fiberwise univ c
      (fun r => ‖(x i:ℂ)-z r‖ + h)]
    refine (mul_le_mul_of_nonneg_left hs (pow_nonneg ht _)).trans_eq ?_
    rw [← mul_assoc,← mul_pow]
    unfold C rate
    ring

end Tradeoffs.Exchange
