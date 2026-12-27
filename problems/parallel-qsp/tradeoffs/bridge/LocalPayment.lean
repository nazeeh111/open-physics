import Cancellation

/-! Pay for a reciprocal sum in proportion to the distance between
the two selected arguments. -/
noncomputable section
open Finset PQSP PQSP.Exchange
namespace Tradeoffs.Exchange
variable {ι : Type} {z : ι → ℂ}

def bill (z : ι → ℂ) (s : Finset ι) (x δ : ℝ) :=
  1 + ∑ i ∈ s, δ / ‖(x:ℂ) - z i‖

lemma payment (s : Finset ι) {x h C δ : ℝ} (hx : ∀ i, (x:ℂ) ≠ z i)
    (hh : 0 < h) (hc : 1 ≤ C) (hp : δ ≤ C*h) :
    bill z s x δ * values z s x ≤ C * enlarged z s x h := by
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
  rw [mul_add,mul_one,mul_sum]
  refine add_le_add hc (sum_le_sum fun i _ => ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hp (hd i).le

lemma paid_pair [DecidableEq ι] {A B : Finset ι}
    (hz : Function.Injective z) (hd : Disjoint A B) (hc : A.card = B.card)
    (he : ∀ i ∈ A, ∀ j ∈ B, row z (A.erase i) (z j)*row z (B.erase j) (z i) ≤
      row z (A.erase i) (z i)*row z (B.erase j) (z j))
    {x y u v C D : ℝ} (hx : ∀ i, (x:ℂ) ≠ z i) (hy : ∀ i, (y:ℂ) ≠ z i)
    (hu : 0 < u) (hv : 0 < v)
    (h1 : 1 ≤ C ∧ |x-y| ≤ C*u) (h2 : 1 ≤ D ∧ |y-x| ≤ D*v) :
    values z A x * values z B y ≤
       C * enlarged z B x u * (D * enlarged z A y v) := by
  have pb : 0 < values z B x := positive_at _ hx
  have pa : 0 < values z A y := positive_at _ hy
  have cross := local_cross hz hd hc he (fun i _ => hx i) (fun i _ => hy i)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      mul_comm (1+∑ i ∈ A, |x-y|/‖(y:ℂ)-z i‖)] at cross
  have eq : values z A x / values z B x * (values z B y / values z A y) ≤
      bill z B x |x-y| * bill z A y |x-y| := cross
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos pb pa)] at eq
  have h3 := payment B hx hu h1.1 h1.2
  have h4 := payment A hy hv h2.1 h2.2
  rw [abs_sub_comm y x] at h4
  have hb : 0 ≤ bill z B x |x-y| := by unfold bill; positivity
  have ha : 0 ≤ bill z A y |x-y| := by unfold bill; positivity
  refine eq.trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul h3 h4 (mul_nonneg ha pa.le) ((mul_nonneg hb pb.le).trans h3)

end Tradeoffs.Exchange
