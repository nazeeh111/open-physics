import CQC.WeightDeriv
import CQC.WeightLift
import CQC.HiddenClosed

/-! Supporting planes for the weighted potential on a Bloch ball. -/

open CQC.MomentLift
noncomputable section
namespace CQC.Hidden.Weights

def pot (a b x y z : ℝ) := a*MomentLift.g x+b*MomentLift.g y+b*MomentLift.g z
    - MomentLift.g (Real.sqrt (x^2+y^2+z^2))

def first (a b x y z u v w t : ℝ) :=
  a*(A (line x u t)*u)+b*(A (line y v t)*v)+b*(A (line z w t)*w)-
    slopeE x y z u v w t

def second (a b x y z u v w t : ℝ) :=
  a*(1/(1-line x u t^2)*u*u)+b*(1/(1-line y v t^2)*v*v)+b*(1/(1-line z w t^2)*w*w)-
    curveE x y z u v w t

theorem variations {x y z u v w t : ℝ} (ht : r2 x y z u v w t < 1) (a b : ℝ) :
    HasDerivAt (fun s => pot a b (line x u s) (line y v s) (line z w s))
      (first a b x y z u v w t) t ∧
    HasDerivAt (first a b x y z u v w) (second a b x y z u v w t) t := by
  obtain ⟨h₁,h₂⟩ := radial_derivs ht
  unfold r2 at ht
  have hx : line x u t^2 < 1 := by linarith only [ht,sq_nonneg (line y v t),sq_nonneg (line z w t)]
  have hy : line y v t^2 < 1 := by linarith only [ht,sq_nonneg (line x u t),sq_nonneg (line z w t)]
  have hz : line z w t^2 < 1 := by linarith only [ht,sq_nonneg (line x u t),sq_nonneg (line y v t)]
  have hA := line_deriv x u t
  have hB := line_deriv y v t
  have hC := line_deriv z w t
  constructor
  · exact (((((deriv_g hx).comp t hA).const_mul a).add
      (((deriv_g hy).comp t hB).const_mul b)).add
      (((deriv_g hz).comp t hC).const_mul b)).sub h₁
  · exact ((((((signed_deriv hx).comp t hA).mul_const u).const_mul a).add
      ((((signed_deriv hy).comp t hB).mul_const v).const_mul b)).add
      ((((signed_deriv hz).comp t hC).mul_const w).const_mul b)).sub h₂

theorem concave_along {a b x y z u v w t : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (ha' : a ≤ 1) (test : PairTest a b) (ht : r2 x y z u v w t < 1) :
    second a b x y z u v w t ≤ 0 := by
  rcases (r2_pos x y z u v w t).eq_or_lt with h₀ | hp
  · have hs := h₀
    unfold r2 at hs
    have hx : line x u t = 0 := by nlinarith only [hs,sq_nonneg (line y v t),sq_nonneg (line z w t)]
    have hy : line y v t = 0 := by nlinarith only [hs,sq_nonneg (line x u t),sq_nonneg (line z w t)]
    have hz : line z w t = 0 := by nlinarith only [hs,sq_nonneg (line x u t),sq_nonneg (line y v t)]
    unfold second curveE
    rw [← h₀]
    simp only [dot,hx,hy,hz]
    norm_num [f,H]
    linarith only [mul_nonneg (sub_nonneg.mpr ha') (sq_nonneg u),
      mul_nonneg (sub_nonneg.mpr (ha.trans ha')) (add_nonneg (sq_nonneg v) (sq_nonneg w))]
  · have hh := three_axes hb ha ha' hp ht
      (show r2 x y z u v w t = line x u t^2+line y v t^2+line z w t^2 from rfl) test u v w
    unfold tripleQ diagonal at hh
    unfold second curveE dot
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]

theorem through_ball {x y z p q r t : ℝ}
    (hs : x^2+y^2+z^2 < 1) (hr : p^2+q^2+r^2 < 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    r2 x y z (p-x) (q-y) (r-z) t < 1 := by
  have h : 0 < (1-t)*(1-(x^2+y^2+z^2))+t*(1-(p^2+q^2+r^2)) := by
    rcases ht.1.eq_or_lt with he|hp
    · rw [← he]; simpa using hs
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hs).le)
      (mul_pos hp (sub_pos.mpr hr))
  unfold r2 line
  linarith only [h,mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (add_nonneg (add_nonneg (sq_nonneg (x-p)) (sq_nonneg (y-q))) (sq_nonneg (z-r)))]

def coeff (a s x : ℝ) := a*A x-x*f s

theorem support {x y z p q r a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (ha' : a ≤ 1) (test : PairTest a b) (hs : x^2+y^2+z^2 < 1) (hr : p^2+q^2+r^2 < 1) :
    pot a b p q r ≤ pot a b x y z + (p-x)*coeff a (x^2+y^2+z^2) x +
      (q-y)*coeff b (x^2+y^2+z^2) y + (r-z)*coeff b (x^2+y^2+z^2) z := by
  have hv := fun t h => variations (through_ball hs hr (t := t) h) a b
  have hh := line_test (F := fun t => pot a b (line x (p-x) t) (line y (q-y) t) (line z (r-z) t))
    (L := first a b x y z (p-x) (q-y) (r-z)) (K := second a b x y z (p-x) (q-y) (r-z))
    (fun t ht => (hv t ht).1.continuousAt.continuousWithinAt) (by
      intro t ht
      have h₀ : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
      exact ⟨(hv t h₀).1,(hv t h₀).2,concave_along hb ha ha' test (through_ball hs hr h₀)⟩)
  have el (c d : ℝ) : line c (d-c) 1 = d := by simp [line]
  have ez (c d : ℝ) : line c d 0 = c := by simp [line]
  simp only [first,slopeE,dot,r2,el,ez] at hh
  apply hh.trans
  apply le_of_eq
  unfold coeff
  ring

end CQC.Hidden.Weights
