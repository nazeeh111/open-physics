import CQC.HiddenPlane
import CQC.HiddenQuadratic

/-! From the off-axis matrix test, the sharp scalar root equation
and the open interval bounds on both constants to the two entropy
inequalities, for every finite interior ensemble. -/

open CQC.MomentLift
noncomputable section
namespace CQC.Hidden

theorem horizontal {u x v c : ℝ} (hc : c < 1) (hQ : MinorTest c)
    (hA : ∀ s : ℝ, 0 < s → s < 1 → c ≤ axis s)
    (hs : x^2+0^2 < 1) (hr : u^2+v^2 < 1) :
    1/M c u v ≤ 1/M c x 0 + (u-x)*uGrad c x 0 := by
  by_cases hx : x = 0
  · subst x
    have h : M c 0 0 = 1-c := by norm_num [M,f,H]
    rw [h]
    have he : uGrad c 0 0 = 0 := by simp [uGrad]
    rw [he,mul_zero,add_zero]
    exact one_div_le_one_div_of_le (sub_pos.mpr hc) (M_lower hc hr)
  have h₁ : |x|^2+(0:ℝ)^2 < 1 := by simpa using hs
  have h₂ : |u|^2+(0:ℝ)^2 < 1 := by
    rw [sq_abs]; linarith only [hr,sq_nonneg v]
  have hm : M c u 0 = M c |u| 0 := by simp [M]
  have hn : M c |x| 0 = M c x 0 := by simp [M]
  have hh := supports hc hQ hA h₁ h₂ (Or.inr ⟨rfl,rfl,abs_pos.mpr hx,abs_nonneg u⟩)
  have hp := M_pos hc h₂
  rw [← hm] at hp
  rw [← hm,hn,sub_self,zero_mul,add_zero] at hh
  refine le_trans (one_div_le_one_div_of_le hp (M_axis hc hr)) (le_trans hh ?_)
  refine add_le_add le_rfl ?_
  unfold uGrad
  rw [hn,sq_abs,← mul_div_assoc,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hl : u*x ≤ |u| * |x| := by rw [← abs_mul]; exact le_abs_self _
  have hf := fp_pos (show 0 < x^2+0^2 by simpa using sq_pos_of_ne_zero hx) hs
  have he := congrArg (fun r => r*fp (x^2+0^2)) (sq_abs x)
  dsimp only at he
  linarith only [mul_le_mul_of_nonneg_right hl hf.le,he]

theorem upper_test {c : ℝ} (hc : c < 1) (hQ : MinorTest c)
    (hA : ∀ s : ℝ, 0 < s → s < 1 → c ≤ axis s) : Upper c := by
  refine ⟨fun _ _ h => M_pos hc h,?_⟩
  intro x z hz hs
  have hb := v_sign hc hz hs
  refine ⟨uGrad c x z,vGrad c x z,hb,?_⟩
  intro u v hr
  rcases hz.eq_or_lt with he|hp
  · subst z
    simpa [vGrad] using horizontal hc hQ hA hs hr
  have h₂ : u^2+|v|^2 < 1 := by simpa using hr
  have hh := supports hc hQ hA hs h₂ (Or.inl ⟨hp,abs_nonneg _⟩)
  rw [show M c u |v| = M c u v by simp [M]] at hh
  exact le_trans hh (add_le_add le_rfl
    (mul_le_mul_of_nonpos_right (sub_le_sub (le_abs_self v) (le_refl z)) hb))

theorem root_upper {s : ℝ} (hs : 0 < s) (hs' : s < 1) (he : D s = 3/8)
    (hc : optimal s < 1) (hQ : MinorTest (optimal s)) : Upper (optimal s) :=
  upper_test hc hQ (fun _ h h' => minimum hs hs' he h h')

variable {ι : Type*} [Fintype ι] {x z y s : ℝ}

theorem sharp_ensemble (hs : 0 < s) (hs' : s < 1) (he : D s = 3/8)
    (hc : optimal s < 1) (hQ : MinorTest (optimal s)) (Q : Ensemble ι x z y) :
    optimal s * (holevo Q.p (fun i => Q.v i^2+Q.w i^2) (z^2+y^2) -
         holevo Q.p (fun i => Q.v i^2) (z^2)) ≤
    holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+z^2+y^2) -
    holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2) ∧
    optimal s*((∑ i, Q.p i*(Q.w i^2*f (Q.v i^2))) - y^2*f (z^2)) ≤
      2*(holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+z^2+y^2) -
        holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2)) := by
  have h := root_upper hs hs' he hc hQ
  exact ⟨holevo_gain Q h,quadratic_gain Q (by
    have hp := sub_pos.mpr hs'
    unfold optimal
    positivity) h⟩

end CQC.Hidden
