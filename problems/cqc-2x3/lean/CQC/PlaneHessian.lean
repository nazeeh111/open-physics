import CQC.PlaneSector

/-! A lower bound for the second variation of the entropy difference.
Two scalar completions of squares give the dual radial estimate.
The comparison with the two binary entropies then needs only the
explicit inverse quadratic form and its diagonal weights. -/
noncomputable section
namespace CQC.Cover.Plane
open CQC.Hidden CQC.MomentLift

def mixed (x z a b : ℝ) := z^2*a^2+x^2*b^2

def variation (x z a b : ℝ) :=
  (f (x^2+z^2)-1/(1-x^2))*a + 2*fp (x^2+z^2)*x*(x*a+z*b)

def curvature (x z a b : ℝ) := a*variation x z a b + b*variation z x b a

theorem f_positive {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) : 0 < f s := by
  have h := f_mono le_rfl hs ht
  rw [show f 0 = 1 by norm_num [f,H]] at h
  exact zero_lt_one.trans_le h

theorem delta_le_one {s : ℝ} (hs : 0 < s) (ht : s < 1) : delta s ≤ 1 := by
  rw [delta,div_le_iff₀ hs,one_mul, sub_le_comm,le_div_iff₀ (f_positive hs.le ht)]
  linarith only [rel hs, mul_pos hs (strip hs ht).1]

theorem radial_identity {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    2*s*fp s = 1/(1-s) - f s := by
  have h := sub_pos.mpr ht
  rw [fp]
  field_simp
  linarith only [rel hs]

private theorem dual {t : ℝ} (ht : 0 < t) (a u : ℝ) :
    2*a*u ≤ a^2/t + t*u^2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ ht]
  linarith only [sq_nonneg (a-t*u)]

theorem radial_dual {x z : ℝ} (hs : 0 < x^2+z^2) (ht : x^2+z^2 < 1) (a b u v : ℝ) :
    (x^2+z^2)*(2*(a*u+b*v)) ≤
      (x^2+z^2)*(f (x^2+z^2)*(a^2+b^2) + 2*fp (x^2+z^2)*(x*a+z*b)^2) +
      ((1-(x^2+z^2))*(x*u+z*v)^2 + (1/f (x^2+z^2))*(z*u-x*v)^2) := by
  have h := dual (sub_pos.mpr ht) (x*a+z*b) (x*u+z*v)
  have k := dual (f_positive hs.le ht) (z*u-x*v) (z*a-x*b)
  have e := congrArg (fun r : ℝ => r*(x*a+z*b)^2) (radial_identity hs ht)
  dsimp only at e
  simp only [div_eq_mul_inv] at h k e ⊢
  linarith only [h,k,e]

theorem inverse_identity {x z : ℝ} (hs : 0 < x^2+z^2) (u v : ℝ) :
    (x^2+z^2)*((1-x^2)*u^2+(1-z^2)*v^2) -
       ((1-(x^2+z^2))*(x*u+z*v)^2 + (1/f (x^2+z^2))*(z*u-x*v)^2) =
    (x^2+z^2)*((1-delta (x^2+z^2))*(z*u+x*v)^2 +
      (2*delta (x^2+z^2)-1)*mixed x z u v) := by
  have e : (x^2+z^2)*delta (x^2+z^2) = 1-1/f (x^2+z^2) :=
    mul_div_cancel₀ _ hs.ne'
  have h := congrArg (fun r : ℝ => r*(z*u-x*v)^2) e
  dsimp only at h
  unfold mixed
  linarith only [h]

private theorem choose_dual {x : ℝ} (hx : x^2 < 1) (a : ℝ) :
    2*a*(a/(1-x^2)) - (1-x^2)*(a/(1-x^2))^2 = 1/(1-x^2)*a^2 ∧
    a^2 ≤ (a/(1-x^2))^2 := by
  have ht := sub_pos.mpr hx
  constructor
  · field_simp
    ring
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos ht)]
  exact mul_le_of_le_one_right (sq_nonneg a)
    (by nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) ht.le])

theorem curvature_bound {x z : ℝ} (hs : 0 < x^2+z^2) (hd : x^2+z^2 < 1)
    (hc : 1/2 ≤ delta (x^2+z^2)) (a b : ℝ) :
    (2*delta (x^2+z^2)-1)*mixed x z a b ≤ curvature x z a b := by
  let u := a/(1-x^2)
  let v := b/(1-z^2)
  obtain ⟨e1,h1⟩ := choose_dual (x := x) (by linarith only [hd,sq_nonneg z]) a
  obtain ⟨e2,h2⟩ := choose_dual (x := z) (by linarith only [hd,sq_nonneg x]) b
  have h : mixed x z a b ≤ mixed x z u v :=
    add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg z))
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg x))
  have l := mul_le_mul_of_nonneg_left h (by linarith only [hc] : 0 ≤ 2*delta (x^2+z^2)-1)
  refine l.trans ?_
  have hp := mul_nonneg (sub_nonneg.mpr (delta_le_one hs hd)) (sq_nonneg (z*u+x*v))
  have hr := radial_dual hs hd a b u v
  have hi := inverse_identity hs u v
  have cmp : 2*(a*u+b*v)-((1-x^2)*u^2+(1-z^2)*v^2) +
      (2*delta (x^2+z^2)-1)*mixed x z u v ≤
      f (x^2+z^2)*(a^2+b^2) + 2*fp (x^2+z^2)*(x*a+z*b)^2 := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hr,hi,mul_nonneg hs.le hp]
  rw [curvature,variation,variation,add_comm (z^2)]
  unfold u v at cmp ⊢
  linarith only [cmp,e1,e2]

theorem curve_positive {x z a b : ℝ} (hs : Sector x z) (ha : a ≠ 0 ∨ b ≠ 0) :
    0 < curvature x z a b := by
  have hx := hs.lo
  have hz := hs.lo.trans hs.lt
  have hp : 0 < mixed x z a b := by
    unfold mixed
    rcases ha with h|h <;> positivity
  have h := delta_gt hs
  exact (mul_pos (by linarith only [h] : 0 < 2*delta (x^2+z^2)-1) hp).trans_le
    (curvature_bound (by positivity) hs.disk h.le a b)

end CQC.Cover.Plane
