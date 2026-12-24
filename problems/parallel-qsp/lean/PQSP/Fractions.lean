import Mathlib.LinearAlgebra.Lagrange
import PQSP.Pivot

/-! A rational identity detecting single exchanges of two nodes. -/
noncomputable section
namespace PQSP.Exchange
open Finset Polynomial Lagrange

variable {ι : Type*} [DecidableEq ι]
variable {A B : Finset ι} {z : ι → ℂ}

def res (z : ι → ℂ) (A B : Finset ι) (i : ι) :=
  nodalWeight A z i * eval (z i) (nodal B z)

lemma partial_fraction (hz : Function.Injective z) (hc : A.card = B.card)
    {x : ℂ} (hx : ∀ i ∈ A, x ≠ z i) :
    eval x (nodal B z) / eval x (nodal A z) =
      1 + ∑ i ∈ A, res z A B i / (x-z i) := by
  have ha : (nodal A z).Monic := nodal_monic
  have hb : (nodal B z).Monic := nodal_monic
  have hd : (nodal B z - nodal A z).degree < A.card := by
    have hh : (nodal B z).degree = (nodal A z).degree := by
      rw [degree_nodal,degree_nodal,hc]
    have he := degree_sub_lt hh hb.ne_zero (hb.trans ha.symm)
    rwa [degree_nodal,← hc] at he
  have H := congrArg (eval x) (eq_interpolate (v := z) (s := A) hz.injOn hd)
  rw [eval_sub,eval_interpolate_not_at_node _ hx] at H
  rw [div_eq_iff (eval_nodal_not_at_node hx),add_mul,one_mul,← sub_eq_iff_eq_add',
    H,mul_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [res,eval_sub,eval_nodal_at_node hi,sub_zero,div_eq_mul_inv]
  ac_rfl

lemma partial_at_root (hz : Function.Injective z) (hc : A.card = B.card)
    (hAB : Disjoint A B) {j : ι} (hj : j ∈ B) :
    (∑ i ∈ A, res z A B i / (z j-z i)) = -1 := by
  have hx : ∀ i ∈ A, z j ≠ z i := by
    rintro i hi h
    exact disjoint_left.mp hAB hi (hz h ▸ hj)
  have e := partial_fraction hz hc hx
  rw [eval_nodal_at_node hj,zero_div] at e
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm,← e])

lemma term_identity (a b u v x y : ℂ) (hab : a ≠ b) (hxb : x ≠ b) (hya : y ≠ a) :
    u/(y-a)*(v/(x-b)) - u/(y-a)*(v/(a-b)) - v/(x-b)*(u/(b-a)) =
    (u*v/(b-a)^2)*((x-y)*(b-a)/((x-b)*(y-a))) := by
  rw [show a-b=-(b-a) by ring]
  have h₁ := sub_ne_zero.mpr hab.symm
  have h₂ := sub_ne_zero.mpr hxb
  have h₃ := sub_ne_zero.mpr hya
  rw [div_neg, show x-y = (x-b)-(y-a)+(b-a) by ring]
  generalize b-a = D at h₁ ⊢
  generalize x-b = S at h₂ ⊢
  generalize y-a = T at h₃ ⊢
  field_simp
  ring

lemma product_identity (hz : Function.Injective z) (hc : A.card = B.card)
    (hAB : Disjoint A B) {x y : ℂ} (hx : ∀ j ∈ B, x ≠ z j) (hy : ∀ i ∈ A, y ≠ z i) :
    eval x (nodal A z) / eval x (nodal B z) *
      (eval y (nodal B z) / eval y (nodal A z)) =
      1 + ∑ i ∈ A, ∑ j ∈ B,
        (res z A B i*res z B A j/(z j-z i)^2)*((x-y)*(z j-z i)/((x-z j)*(y-z i))) := by
  let u (i : ι) := res z A B i
  let v (j : ι) := res z B A j
  let r (i : ι) := u i / (y-z i)
  let s (j : ι) := v j / (x-z j)
  have D : (∑ i ∈ A, ∑ j ∈ B, r i*(v j/(z i-z j))) = -(∑ i ∈ A, r i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum,show (∑ j ∈ B, v j/(z i-z j)) = -1 from
      partial_at_root hz hc.symm hAB.symm hi,mul_neg_one]
  have E : (∑ i ∈ A, ∑ j ∈ B, s j*(u i/(z j-z i))) = -(∑ j ∈ B, s j) := by
    rw [sum_comm,← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum,show (∑ i ∈ A, u i/(z j-z i)) = -1 from
      partial_at_root hz hc hAB hj,mul_neg_one]
  rw [partial_fraction hz hc.symm hx, partial_fraction hz hc hy]
  calc
    _ = 1 + ∑ i ∈ A, ∑ j ∈ B, (r i*s j - r i*(v j/(z i-z j)) - s j*(u i/(z j-z i))) := by
      simp only [sum_sub_distrib]
      rw [D,E]
      simp only [← mul_sum,← sum_mul]
      unfold r s u v
      ring
    _ = _ := by
      congr 1
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      have hn : z i ≠ z j := fun h => disjoint_left.mp hAB hi ((hz h).symm ▸ hj)
      exact term_identity (z i) (z j) (u i) (v j) x y hn (hx j hj) (hy i hi)
end PQSP.Exchange
