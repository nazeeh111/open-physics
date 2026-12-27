import Matrix

/-! The signed exchange matrix is the negative entrywise product of
two changes of Lagrange basis, with the second matrix transposed. -/
noncomputable section
open Finset PQSP PQSP.Exchange Polynomial Lagrange
namespace Tradeoffs.Exchange

variable {ι : Type} [DecidableEq ι] {A B : Finset ι} {z : ι → ℂ}

def entry (z : ι → ℂ) (A B : Finset ι) (i j : ι) :=
  res z A B i * res z B A j / (z j - z i)^2

lemma row_sum (hz : Function.Injective z) (hd : Disjoint A B)
    (hc : A.card = B.card) {i : ι} (hi : i ∈ A) :
    ∑ j ∈ B, entry z A B i j = -1 := by
  have hl : (Lagrange.basis A z i).degree < (B.card : WithBot ℕ) := by
    rw [degree_basis hz.injOn hi, hc]
    have hp := card_pos.mpr ⟨i,hi⟩
    exact_mod_cast (by omega : B.card - 1 < B.card)
  have hv := congrArg (eval (z i)) (eq_interpolate (s := B) (v := z) hz.injOn hl)
  rw [eval_basis_self hz.injOn hi,interpolate_apply,eval_finset_sum] at hv
  rw [hv,← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hn : z i ≠ z j := fun h => disjoint_left.mp hd hi ((hz h).symm ▸ hj)
  rw [eval_mul,eval_C,eval_basis_not_at_node hi hn.symm,
      eval_basis_not_at_node hj hn,show z i-z j= -(z j-z i) by ring]
  unfold entry res
  rw [inv_neg,div_eq_mul_inv,← inv_pow]
  ring

lemma col_sum (hz : Function.Injective z) (hd : Disjoint A B)
    (hc : A.card = B.card) {j : ι} (hj : j ∈ B) :
    ∑ i ∈ A, entry z A B i j = -1 := by
  refine Eq.trans ?_ (row_sum hz hd.symm hc.symm hj)
  exact sum_congr rfl fun i _ => by unfold entry; rw [mul_comm,sub_sq_comm]

private lemma rewrite_kernel {a b x y : ℂ} (hx : x ≠ b) (hy : y ≠ a) :
    (x-y)*(b-a)/((x-b)*(y-a)) =
      (x-y)/(x-b) - (x-y)/(y-a) + (x-y)/(y-a)*((x-y)/(x-b)) := by
  have h₁ := sub_ne_zero.mpr hx
  have h₂ := sub_ne_zero.mpr hy
  field_simp
  ring

lemma signed_identity (hz : Function.Injective z) (hd : Disjoint A B) (hc : A.card = B.card)
    {x y : ℂ} (hx : ∀ j ∈ B, x ≠ z j) (hy : ∀ i ∈ A, y ≠ z i) :
    let r := fun i => (x-y)/(y-z i)
    let s := fun j => (x-y)/(x-z j)
    eval x (nodal A z) / eval x (nodal B z) *
      (eval y (nodal B z) / eval y (nodal A z)) =
       1 + ((-(∑ j ∈ B, s j) - -(∑ i ∈ A, r i)) +
        ∑ i ∈ A, ∑ j ∈ B, entry z A B i j * (r i * s j)) := by
  intro r s
  have hr : (∑ i ∈ A, ∑ j ∈ B, entry z A B i j * r i) = -(∑ i ∈ A, r i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_mul,row_sum hz hd hc hi,neg_one_mul]
  have hs : (∑ i ∈ A, ∑ j ∈ B, entry z A B i j * s j) = -(∑ j ∈ B, s j) := by
    rw [sum_comm,← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_mul,col_sum hz hd hc hj,neg_one_mul]
  rw [product_identity hz hc hd hx hy,← hr,← hs]
  simp only [← sum_sub_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [rewrite_kernel (hx j hj) (hy i hi),mul_add,mul_sub]
  rfl

lemma local_cross (hz : Function.Injective z) (hd : Disjoint A B) (hc : A.card = B.card)
    (he : ∀ i ∈ A, ∀ j ∈ B, row z (A.erase i) (z j)*row z (B.erase j) (z i) ≤
      row z (A.erase i) (z i)*row z (B.erase j) (z j))
    {x y : ℂ} (hx : ∀ j ∈ B, x ≠ z j) (hy : ∀ i ∈ A, y ≠ z i) :
    row z A x / row z B x * (row z B y / row z A y) ≤
      (1+∑ i ∈ A, ‖x-y‖/‖y-z i‖)*(1+∑ j ∈ B, ‖x-y‖/‖x-z j‖) := by
  let r := fun i => (x-y)/(y-z i)
  let s := fun j => (x-y)/(x-z j)
  have hquad :
      ‖∑ i ∈ A, ∑ j ∈ B, entry z A B i j * (r i * s j)‖ ≤
       (∑ i ∈ A, ‖r i‖) * ∑ j ∈ B, ‖s j‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul,norm_mul]
    exact mul_le_of_le_one_left (by positivity) (norm_swap hz hd hi hj (he i hi j hj))
  have eq := congrArg norm (signed_identity hz hd hc hx hy)
  rw [norm_mul,norm_div,norm_div,norm_nodal,norm_nodal,norm_nodal,norm_nodal] at eq
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  have hlin : ‖-(∑ j ∈ B, s j) - -(∑ i ∈ A, r i)‖ ≤
      (∑ j ∈ B, ‖s j‖) + ∑ i ∈ A, ‖r i‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_neg]
    exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
  refine (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add hlin hquad))).trans ?_
  simp only [r,s,norm_div]
  exact le_of_eq (by ring)

end Tradeoffs.Exchange
