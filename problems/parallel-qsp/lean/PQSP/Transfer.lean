import PQSP.Maximum
import PQSP.Tree

/-! Discrepancy on the exterior circle implies a direct product bound on the interval. -/
noncomputable section
namespace PQSP
open Finset Complex
open scoped ComplexConjugate

def Controls {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) (s : Finset ι)
    (p R H : ℝ) : Prop :=
  ∀ t : ℂ, ‖t‖ = R → |∑ i, (label s i-p)*Real.log ‖t-w i‖| ≤ H

variable {ι : Type*} {w z : ι → ℂ} {R p H B : ℝ}

theorem distance_pos (hw : ∀ i, ‖w i‖ ≤ 1) {t : ℂ} (ht : 1 < ‖t‖) (i : ι) :
    0 < ‖t-w i‖ := by
  linarith [norm_sub_norm_le t (w i),hw i]

theorem factor_pos (hw : ∀ i, ‖w i‖ ≤ 1) {t : ℂ} (ht : 1 < ‖t‖) (i : ι) :
    0 < factor (w i) t :=
  mul_pos (distance_pos hw ht _) (distance_pos hw (t := conj t) (by simpa using ht) _)

theorem energy_pos (hw : ∀ i, ‖w i‖ ≤ 1) (s : Finset ι)
    {t : ℂ} (ht : 1 < ‖t‖) : 0 < energy w s t :=
  prod_pos fun i _ => factor_pos hw ht i

theorem energy_log (hw : ∀ i, ‖w i‖ ≤ 1) (a : Finset ι)
    {t : ℂ} (ht : 1 < ‖t‖) :
    Real.log (energy w a t) = ∑ i ∈ a, (Real.log ‖t-w i‖ + Real.log ‖conj t-w i‖) := by
  unfold energy
  rw [Real.log_prod _ _ (fun i _ => (factor_pos hw ht i).ne')]
  exact sum_congr rfl fun i _ =>
    Real.log_mul (distance_pos hw ht i).ne' (distance_pos hw (t := conj t) (by simpa using ht) i).ne'

variable [Fintype ι] [DecidableEq ι] {s : Finset ι}

theorem controlled_product (hw : ∀ i, ‖w i‖ ≤ 1) (hs : Controls w s p R H)
    (hr : 1 < R) {t : ℂ} (ht : ‖t‖ = R) :
    |Real.log (energy w s t) - p*Real.log (energy w univ t)| ≤ 2*H := by
  have h := (abs_add_le _ _).trans (add_le_add (hs t ht) (hs (conj t) (by simpa using ht)))
  have ht' : 1 < ‖t‖ := by rw [ht]; exact hr
  rw [energy_log hw _ ht', energy_log hw _ ht', sum_add_distrib, sum_add_distrib]
  have aux (g : ι → ℝ) : ∑ i, (label s i - p)*g i = ∑ i ∈ s, g i - p*∑ i, g i := by
    simp [label, sub_mul, sum_sub_distrib, ← sum_filter, ← mul_sum]
  rw [aux, aux] at h
  rw [show 2*H = H+H by ring, show
    (∑ i ∈ s, Real.log ‖t-w i‖)+(∑ i ∈ s, Real.log ‖conj t-w i‖) -
      p*((∑ i, Real.log ‖t-w i‖)+(∑ i, Real.log ‖conj t-w i‖)) =
    ((∑ i ∈ s, Real.log ‖t-w i‖)-p*(∑ i, Real.log ‖t-w i‖))+
    ((∑ i ∈ s, Real.log ‖conj t-w i‖)-p*(∑ i, Real.log ‖conj t-w i‖)) by ring]
  exact h

theorem two_points (hw : ∀ i, ‖w i‖ ≤ 1) (hs : Controls w s p R H)
    (hp : 0 ≤ p ∧ p ≤ 1) (hr : 1 < R) {t u : ℂ} (ht : ‖t‖ = R) (hu : ‖u‖ = R)
    (htop : energy w univ t ≤ B) (huop : energy w univ u ≤ B) :
    energy w s t * energy w sᶜ u ≤ Real.exp (4*H)*B := by
  have ht' : 1 < ‖t‖ := by rw [ht]; exact hr
  have hu' : 1 < ‖u‖ := by rw [hu]; exact hr
  have htpos := energy_pos hw univ ht'
  have hupos := energy_pos hw univ hu'
  have hB := htpos.trans_le htop
  have hE : energy w sᶜ u * energy w s u = energy w univ u :=
    prod_compl_mul_prod _ _
  have hsum := congrArg Real.log hE
  rw [Real.log_mul (energy_pos hw _ hu').ne' (energy_pos hw _ hu').ne'] at hsum
  rw [← Real.log_le_log_iff (mul_pos (energy_pos hw _ ht') (energy_pos hw _ hu'))
      (mul_pos (Real.exp_pos _) hB),
    Real.log_mul (energy_pos hw _ ht').ne' (energy_pos hw _ hu').ne',
    Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp]
  linarith only [hsum, (abs_le.mp (controlled_product hw hs hr ht)).2,
    (abs_le.mp (controlled_product hw hs hr hu)).1,
    mul_le_mul_of_nonneg_left (Real.log_le_log htpos htop) hp.1,
    mul_le_mul_of_nonneg_left (Real.log_le_log hupos huop) (sub_nonneg.mpr hp.2)]

theorem interval_cost (hw : ∀ i, Lift (z i) (w i)) (hs : Controls w s p R H)
    (hp : 0 ≤ p ∧ p ≤ 1) (hr : 1 < R)
    (h : ∀ x : ℝ, |x| ≤ 1 → values z univ x ≤ B)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    values z s x * values z sᶜ y ≤ Real.exp (4*H)*(R^2)^(Fintype.card ι)*B := by
  obtain ⟨t,ht,rfl⟩ := unit_point hx
  obtain ⟨u,hu,rfl⟩ := unit_point hy
  have h0 : 0 < R := by linarith
  have normR (v : ℂ) (hv : ‖v‖ = 1) : ‖(R : ℂ)*v‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0,hv,mul_one]
  have top (v : ℂ) (hv : ‖v‖ = R) :
      energy w univ v ≤ (R^2)^(Fintype.card ι)*(weight w univ*B) := by
    simpa only [hv, card_univ] using growth hw h (t := v) (by rw [hv]; exact hr.le)
  have hw' := fun i => (hw i).2.1
  have he := two_points hw' hs hp hr (normR t ht) (normR u hu)
    (top _ (normR t ht)) (top _ (normR u hu))
  have hmul := mul_le_mul (outward_prod hw' s ht hr.le)
    (outward_prod hw' sᶜ hu hr.le)
    (show 0 ≤ energy w sᶜ u from prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (energy_pos hw' s (t := (R:ℂ)*t) (by rw [normR t ht]; exact hr)).le
  have hh := hmul.trans he
  rw [boundary hw _ ht, boundary hw _ hu] at hh
  have eq : weight w sᶜ * weight w s = weight w univ := prod_compl_mul_prod _ _
  rw [← eq] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (weight_pos hw sᶜ) (weight_pos hw s))
  convert hh using 1 <;> ring

end PQSP
