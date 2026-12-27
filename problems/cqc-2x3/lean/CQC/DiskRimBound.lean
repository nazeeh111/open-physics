import CQC.DiskRim
import CQC.DiskRimPolynomial

/-! The reciprocal tangent gives an additional support test near the
outer circle. The comparison of costs only uses a strictly positive
second coordinate at the contact. The probe can have vertical coordinate
zero and either sign of the horizontal coordinate. -/

noncomputable section
namespace CQC.Cover.Vertical.Rim
open CQC.Cover
variable {s t x y : ℝ}

theorem reciprocal (p : Edge.High s t) :
    Edge.reciprocal s t*Edge.coef s t = 1 := by
  rw [Edge.reciprocal,← Edge.coef_eq p.pos]
  have h := p.pos
  have k := p.pos_coef
  field_simp

theorem square_bound (p : Edge.High (x^2) (t*y^2)) (ht : 0 < t) (b : ℝ) :
    2*x*y*b-b^2*Edge.reciprocal (x^2) (t*y^2) ≤ x^2*y^2*K (x^2) (t*y^2) := by
  by_cases e : y = 0
  · rw [e]
    have h := Edge.reciprocal_pos p.pos p.pos_coef
    rw [e] at h
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_sub] at h ⊢
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) h.le)
  rw [← same_cost p.pos (mul_pos ht (sq_pos_of_ne_zero e)) p.2.2]
  apply le_of_mul_le_mul_right _ p.pos_coef
  linarith only [sq_nonneg (x*y*Edge.coef (x^2) (t*y^2)-b),
    congrArg (fun u : ℝ => b^2*u) (reciprocal p)]

set_option maxHeartbeats 750000 in
theorem price_bound (p : Edge.High s t) (ht : 0 < t)
    (q : Edge.High (x^2) (t*y^2)) :
    s*(K s t)^2*Edge.reciprocal (x^2) (t*y^2) ≤
      price s (x^2) (K s t) (D s t) (W s t) y := by
  have e := Edge.tangent p q
  have m := reciprocal p
  rw [same_cost p.pos ht p.2.2] at m
  refine (mul_le_mul_of_nonneg_left e (mul_nonneg p.pos.le (sq_nonneg _))).trans_eq ?_
  unfold price
  linear_combination (s*K s t)*m - (x^2-s)*(left_eq p ht) - (s*(y^2-1))*(right_eq p ht)

set_option maxHeartbeats 700000 in
theorem combined (p : Edge.High s t) (ht : 0 < t)
    (q : Edge.High (x^2) (t*y^2)) (b : ℝ) :
    s*(K s t)^2*(2*x*y*b)-b^2*price s (x^2) (K s t) (D s t) (W s t) y ≤
      s*(K s t)^2*(x^2*y^2*K (x^2) (t*y^2)) := by
  have h := mul_le_mul_of_nonneg_left (price_bound p ht q) (sq_nonneg b)
  have a := mul_le_mul_of_nonneg_left (square_bound q ht b)
    (mul_nonneg p.pos.le (sq_nonneg (K s t)))
  linarith only [h,a]

set_option maxHeartbeats 1500000 in
theorem support_case {S : Shape} (hh : S.h = 1) (hf : S.delta = 0)
    (hz : 0 < S.Z) (p : Edge.High (S.X^2) (S.Z^2))
    (q : Edge.High (x^2) (S.Z^2*y^2))
    (h : Test S.X x (K (S.X^2) (S.Z^2)) (D (S.X^2) (S.Z^2))
      (W (S.X^2) (S.Z^2)) S.q (S.pi (x-S.X))) : 0 ≤ S.E x y := by
  have e := combined p (sq_pos_of_pos hz) q (score S.X x (K (S.X^2) (S.Z^2)) S.q)
  have v := checked (W_bound p.pos.le p.2.1 p.2.2) h y
  have hm : 0 < K (S.X^2) (S.Z^2) :=
    lt_of_lt_of_le (by norm_num) (K_positive p.pos.le p.2.1 p.2.2)
  apply nonneg_of_mul_nonneg_right _ (mul_pos p.pos (sq_pos_of_pos hm))
  simp only [Shape.E,vertical,Shape.B,Shape.T,hh,hf,zero_mul,sub_zero,one_mul]
  dsimp only at v
  linarith only [v,e]

end CQC.Cover.Vertical.Rim
