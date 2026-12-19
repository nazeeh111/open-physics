import CQC.WeightPoly
import CQC.HiddenSupport

/-! From the polynomial tests to the radial Hessian of two weighted
binary entropy terms. No division by an individual coordinate. -/

noncomputable section
namespace CQC.Hidden.Weights

theorem ql_le_pl {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) : ql y ≤ pl y := by
  have hid : pl y - ql y =
      (1-y)*(73744+550968*y+568722*y^2+82841*y^3) := by
    unfold pl ql pol
    ring
  rw [← sub_nonneg,hid]
  exact mul_nonneg (sub_nonneg.mpr hy') (by positivity)

theorem square_sum {x y t u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : t^2 ≤ 4*u*v) :
    0 ≤ x^2*u+y^2*v+x*y*t := by
  have hs : 0 ≤ x^2*u+y^2*v := add_nonneg (mul_nonneg (sq_nonneg _) hu)
    (mul_nonneg (sq_nonneg _) hv)
  have hq : (x*y*t)^2 ≤ (x^2*u+y^2*v)^2 := by
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (x*y)),
      sq_nonneg (x^2*u-y^2*v)]
  nlinarith only [hs,hq]

theorem left_nonneg {a b d : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1) : 0 ≤ left a b d := by
  exact mul_nonneg (mul_nonneg hd (sub_nonneg.mpr ha)) (sub_nonneg.mpr
    ((mul_le_of_le_one_left (ql_pos hd).le hb).trans (ql_le_pl hd hd')))

theorem quad_nonneg {a b d p q : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (test : Good a b) :
    0 ≤ p^2*left a b d+q^2*left b a d+p*q*h a b d := by
  have h₁ := left_nonneg ha hb hd hd'
  have h₂ := left_nonneg hb ha hd hd'
  rcases test d hd hd' with ht|ht
  · exact add_nonneg
      (add_nonneg (mul_nonneg (sq_nonneg _) h₁) (mul_nonneg (sq_nonneg _) h₂))
      (mul_nonneg (mul_nonneg hp hq) ht)
  exact square_sum h₁ h₂ (sub_nonneg.mp ht)

def affine (a b p q s F : ℝ) :=
  p*(1-s)*(1-a)*(F-b)+q*(1-s)*(1-b)*(F-a) -
    p*q*((a+b)*(1-(1-s)*F)-s*F)

theorem affine_bound {a b p q s : ℝ}
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ≤ 1) (hb : b ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s) (hs' : s < 1)
    (he : s = p+q) (test : Good a b) : 0 ≤ affine a b p q s (f s) := by
  have hd := sub_pos.mpr hs'
  have hd' : 1-s ≤ 1 := by linarith only [hs]
  have hg := ql_pos hd.le
  have h₁ := quad_nonneg ha hb hd.le hd' hp hq test
  have h₂ : 0 ≤ affine a b p q s (pl (1-s)/ql (1-s)) := by
    apply le_of_mul_le_mul_left _ (mul_pos hs hg)
    rw [mul_zero]
    refine h₁.trans (le_of_eq ?_)
    unfold affine h slope left
    rw [sub_sub_cancel]
    field_simp
    subst s
    ring
  have h₃ := (f_bounds hs.le hs').1
  have h₄ : 0 ≤ p*(1-s)*(1-a)+q*(1-s)*(1-b)+p*q*((a+b)*(1-s)+s) := by
    have hw := sub_nonneg.mpr ha
    have ht := sub_nonneg.mpr hb
    positivity
  unfold affine at h₂ ⊢
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ h₄]

theorem fp_identity {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (1-s)*(f s+2*s*fp s) = 1 := by
  have hp := sub_pos.mpr hs'
  calc
    _ = (1-s)*f s + 2*s*D s := by unfold fp; field_simp; ring
    _ = 1 := by rw [rel hs]; ring

theorem diag_nonneg {a t s : ℝ} (ha : a ≤ 1) (ht : 0 ≤ t)
    (hs : 0 < s) (hs' : s < 1) (ht' : t ≤ s) :
    0 ≤ f s + 2*fp s*t - a/(1-t) := by
  have hf : 1 ≤ f s := by
    have h₁ := f_mono le_rfl hs.le hs'
    simpa [f,CQC.MomentLift.H] using h₁
  have hd := sub_pos.mpr hs'
  have hu := sub_pos.mpr (ht'.trans_lt hs')
  have hv := fp_identity hs hs'
  rw [sub_nonneg,div_le_iff₀ hu]
  refine ha.trans ?_
  apply le_of_mul_le_mul_left _ (mul_pos hs hd)
  have h₀ := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hf)
  have h₁ := mul_nonneg (mul_nonneg hd.le hu.le) h₀
  have h₂ := mul_nonneg (mul_nonneg hs.le ht) (sub_nonneg.mpr ht')
  have hh := congrArg (fun z => (1-t)*t*z) hv
  dsimp only at hh
  linarith only [h₁,h₂,hh]

end CQC.Hidden.Weights
