import CQC.HiddenAxis
import CQC.HiddenEnsemble

/-! Directional derivatives of the reciprocal denominator. At a point
on the horizontal axis the second direction is required to be zero.
The definitions of the radial derivative quotients at zero are
immaterial under that restriction. -/

open Set Filter Topology CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def fp (s : ℝ) := D s/(1-s)
def fpp (s : ℝ) := E s/(1-s)^2

theorem deriv_fp {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    HasDerivAt fp (fpp s) s := by
  have h := sub_pos.mpr hs'
  apply ((deriv_D hs hs').div ((hasDerivAt_id' s).const_sub 1) h.ne').congr_deriv
  unfold fpp E dD
  field_simp
  ring

theorem fp_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    0 < fp s := div_pos (strip hs hs').1 (sub_pos.mpr hs')

theorem fp_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    fp s ≤ fp t := by
  rcases hst.eq_or_lt with h|h
  · rw [h]
  unfold fp
  rw [div_le_div_iff₀ (sub_pos.mpr (h.trans ht)) (sub_pos.mpr ht)]
  exact mul_le_mul (D_strict hs h ht).le (by linarith) (sub_pos.mpr ht).le
    (strip (hs.trans h) ht).1.le

def firstD (c u v a b : ℝ) :=
  (u*a+v*b)*fp (u^2+v^2) - c*(v*b*fp (v^2))

def secondD (c u v a b : ℝ) :=
  (a^2+b^2)*fp (u^2+v^2) + 2*(u*a+v*b)^2*fpp (u^2+v^2)
    - c*(b^2*fp (v^2) + 2*(v*b)^2*fpp (v^2))

def diskQ (c u v a b h : ℝ) :=
  M c u v*h^2 + 4*firstD c u v a b*h + secondD c u v a b

def MinorTest (c : ℝ) : Prop :=
  ∀ u v : ℝ, v ≠ 0 → u^2+v^2 < 1 → ∀ a b h : ℝ, 0 ≤ diskQ c u v a b h

def slopeD (c u v a b : ℝ) := -2*firstD c u v a b/(M c u v)^2

def bendD (c u v a b : ℝ) := -2*diskQ c u v a b (slopeD c u v a b*M c u v)/(M c u v)^2

theorem tangent_radial {U V : ℝ → ℝ} {t a b : ℝ}
    (hu : HasDerivAt U a t) (hv : HasDerivAt V b t)
    (hs : 0 < U t^2+V t^2 ∨ (U t = 0 ∧ a = 0 ∧ V t = 0 ∧ b = 0 ∧
      (∀ r, U r = 0) ∧ ∀ r, V r = 0))
    (ht : U t^2+V t^2 < 1) :
    HasDerivAt (fun r => f (U r^2+V r^2))
        (2*((U t*a+V t*b)*fp (U t^2+V t^2))) t ∧
    HasDerivAt (fun r => (U r*a+V r*b)*fp (U r^2+V r^2))
        ((a^2+b^2)*fp (U t^2+V t^2) + 2*(U t*a+V t*b)^2*fpp (U t^2+V t^2)) t := by
  rcases hs with hp|⟨_,ha,_,hb,hU,hV⟩
  · have hs' := (hu.pow 2).add (hv.pow 2)
    constructor
    · apply ((deriv_f hp ht).comp t hs').congr_deriv
      unfold fp
      ring
    · apply (((hu.mul_const a).add (hv.mul_const b)).mul
        ((deriv_fp hp ht).comp t hs')).congr_deriv
      simp only [Function.comp_apply]
      ring
  · simp only [ha,hb,hU,hV,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem tangent_pair {U V : ℝ → ℝ} {t a b c : ℝ}
    (hu : HasDerivAt U a t) (hv : HasDerivAt V b t)
    (hs : 0 < U t^2+V t^2) (ht : U t^2+V t^2 < 1)
    (hz : V t ≠ 0 ∨ (b = 0 ∧ ∀ r, V r = 0)) :
    HasDerivAt (fun r => M c (U r) (V r)) (2*firstD c (U t) (V t) a b) t ∧
    HasDerivAt (fun r => firstD c (U r) (V r) a b) (secondD c (U t) (V t) a b) t := by
  have hq : (0:ℝ)^2+V t^2 < 1 := by nlinarith
  have hr : 0 < (0:ℝ)^2+V t^2 ∨ ((0:ℝ) = 0 ∧ (0:ℝ) = 0 ∧ V t = 0 ∧ b = 0 ∧
        (∀ _ : ℝ, (0:ℝ) = 0) ∧ ∀ r, V r = 0) := by
    rcases hz with hn|⟨hb,hV⟩
    · left; simpa using sq_pos_of_ne_zero hn
    · exact Or.inr ⟨rfl,rfl,hV _,hb,fun _ => rfl,hV⟩
  obtain ⟨h₁,h₂⟩ := tangent_radial hu hv (Or.inl hs) ht
  obtain ⟨h₃,h₄⟩ := tangent_radial (hasDerivAt_const t (0:ℝ)) hv hr hq
  norm_num at h₃ h₄
  constructor
  · apply (h₁.sub (h₃.const_mul c)).congr_deriv
    unfold firstD
    ring
  · exact h₂.sub (h₄.const_mul c)

theorem tangent_derivs {U V : ℝ → ℝ} {t a b c : ℝ}
    (hu : HasDerivAt U a t) (hv : HasDerivAt V b t)
    (hs : 0 < U t^2+V t^2) (ht : U t^2+V t^2 < 1)
    (hz : V t ≠ 0 ∨ (b = 0 ∧ ∀ r, V r = 0)) (hm : 0 < M c (U t) (V t)) :
    HasDerivAt (fun r => 1/M c (U r) (V r)) (slopeD c (U t) (V t) a b) t ∧
    HasDerivAt (fun r => slopeD c (U r) (V r) a b) (bendD c (U t) (V t) a b) t := by
  obtain ⟨h₁,h₂⟩ := tangent_pair (c := c) hu hv hs ht hz
  constructor
  · apply ((hasDerivAt_const t (1:ℝ)).div h₁ hm.ne').congr_deriv
    unfold slopeD
    ring
  · apply ((h₂.const_mul (-2:ℝ)).div (h₁.pow 2) (sq_pos_of_pos hm).ne').congr_deriv
    unfold bendD diskQ slopeD
    field_simp
    ring

end CQC.Hidden
