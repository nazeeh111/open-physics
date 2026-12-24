import PQSP.Fractions
import PQSP.Volume

/-! From an exchange inequality to a two-point bound. -/
noncomputable section
namespace PQSP.Exchange
open Finset Polynomial Lagrange
variable {ι : Type*} [DecidableEq ι]
variable {z : ι → ℂ} {A B : Finset ι}

omit [DecidableEq ι] in
lemma norm_nodal (z : ι → ℂ) (A : Finset ι) (x : ℂ) :
    ‖eval x (nodal A z)‖ = row z A x := by rw [eval_nodal,norm_prod]; rfl

lemma norm_res {i j : ι} (hj : j ∈ B) :
    ‖res z A B i‖ =
      ‖z i-z j‖ * row z (B.erase j) (z i) / row z (A.erase i) (z i) := by
  rw [res,nodalWeight_eq_eval_nodal_erase_inv,norm_mul,norm_inv,
      norm_nodal,norm_nodal,div_eq_mul_inv,mul_comm]
  congr 1
  exact (mul_prod_erase B (fun u => ‖z i-z u‖) hj).symm

lemma norm_swap (hz : Function.Injective z) (hd : Disjoint A B)
    {i j : ι} (hi : i ∈ A) (hj : j ∈ B)
    (he : row z (A.erase i) (z j)*row z (B.erase j) (z i) ≤
      row z (A.erase i) (z i)*row z (B.erase j) (z j)) :
    ‖res z A B i*res z B A j/(z j-z i)^2‖ ≤ 1 := by
  have hn : z j ≠ z i := fun h => disjoint_left.mp hd hi (hz h ▸ hj)
  have hp : 0 < ‖z j-z i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have ha : 0 < row z (A.erase i) (z i) := row_pos hz (by simp)
  have hb : 0 < row z (B.erase j) (z j) := row_pos hz (by simp)
  rw [norm_div,norm_mul,norm_pow,norm_res hj,norm_res hi,norm_sub_rev (z i),
      div_le_iff₀ (by positivity),one_mul,div_mul_div_comm,div_le_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left he (sq_nonneg ‖z j-z i‖) using 1
  ring

lemma fraction_cost {x y a b : ℂ} (hxy : ‖x-y‖ ≤ 2)
    (hx : x ≠ b) (hy : y ≠ a) :
    ‖(x-y)*(b-a)/((x-b)*(y-a))‖ ≤ (1+2/‖y-a‖)*(1+2/‖x-b‖) := by
  have h₁ : 0 < ‖x-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h₂ : 0 < ‖y-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have h : ‖b-a‖ ≤ ‖x-b‖+2+‖y-a‖ := by
    have h3 := norm_add_le (b-x) (x-y)
    rw [sub_add_sub_cancel,norm_sub_rev b x] at h3
    have h5 := norm_add_le (b-y) (y-a)
    rw [sub_add_sub_cancel] at h5
    linarith
  rw [norm_div,norm_mul,norm_mul,div_le_iff₀ (by positivity)]
  have he : (1+2/‖y-a‖)*(1+2/‖x-b‖)*(‖x-b‖*‖y-a‖) =
      (‖x-b‖+2)*(‖y-a‖+2) := by field_simp; ring
  rw [he]
  nlinarith [mul_le_mul hxy h (norm_nonneg _) (by norm_num)]

def costRow (z : ι → ℂ) (A : Finset ι) (x : ℂ) := ∑ i ∈ A, (1+2/‖x-z i‖)

omit [DecidableEq ι] in
lemma cost_nonneg (z : ι → ℂ) (A : Finset ι) (x : ℂ) :
    0 ≤ costRow z A x := sum_nonneg fun _ _ => by positivity

lemma cross_ratio (hz : Function.Injective z) (hd : Disjoint A B) (hc : A.card = B.card)
    (he : ∀ i ∈ A, ∀ j ∈ B, row z (A.erase i) (z j)*row z (B.erase j) (z i) ≤
      row z (A.erase i) (z i)*row z (B.erase j) (z j))
    {x y : ℂ} (hxy : ‖x-y‖ ≤ 2) (hx : ∀ j ∈ B, x ≠ z j) (hy : ∀ i ∈ A, y ≠ z i) :
    row z A x / row z B x * (row z B y / row z A y) ≤ 1 + costRow z A y * costRow z B x := by
  have eq := congrArg norm (product_identity hz hc hd hx hy)
  simp only [norm_mul,norm_div,norm_nodal] at eq
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans ?_
  unfold costRow
  rw [sum_mul]
  refine sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_swap hz hd hi hj (he i hi j hj))).trans
    (fraction_cost hxy (hx j hj) (hy i hi))

end PQSP.Exchange
