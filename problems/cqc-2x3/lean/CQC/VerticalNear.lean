import CQC.VerticalCost

/-! A supporting line in the squared vertical argument is valid
at any interior pivot. The displacement need not be nonzero. -/
noncomputable section
namespace CQC.Cover.Vertical
open CQC.Cover

theorem support_scaled {s t y r : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hd : s+t*r^2 < 1) (he : s+t*y^2 < 1) :
    r^2*K s (t*r^2) + W s (t*r^2)*(y^2-r^2) ≤ y^2*K s (t*y^2) := by
  have h := support hs (mul_nonneg ht.le (sq_nonneg _))
    (mul_nonneg ht.le (sq_nonneg _)) hd he
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

namespace Shape
variable {S : Shape} {u y r a L C : ℝ}

theorem pivot (hh : 0 < S.h) (hz : 0 < S.Z)
    (hr : u^2+S.Z^2*r^2 < 1) (hy : u^2+S.Z^2*y^2 < 1)
    (value : S.E u r = a^2*L)
    (slope : S.h*u^2*r*W (u^2) (S.Z^2*r^2) - S.T u = a*C)
    (hl : 0 ≤ L) (det : C^2 ≤ L*(S.h*u^2*W (u^2) (S.Z^2*r^2))) :
    0 ≤ S.E u y := by
  have ha := mul_nonneg hh.le (sq_nonneg u)
  have hw : 0 ≤ W (u^2) (S.Z^2*r^2) := by
    have ht := mul_nonneg (sq_nonneg S.Z) (sq_nonneg r)
    linarith only [W_bound (sq_nonneg u) ht hr,K_positive (sq_nonneg u) ht hr]
  exact support_from_tangent ha (support_scaled (sq_nonneg u) (sq_pos_of_pos hz) hr hy)
    value slope hl (mul_nonneg ha hw) det

def curvature (S : Shape) (u f : ℝ) :=
  S.h*(D (S.X^2) (S.Z^2)+(u+S.X)^2*f)-S.pi (u-S.X)

def crossSlope (S : Shape) (u m : ℝ) :=
  S.h*(W (u^2) (S.Z^2)+S.X*(u+S.X)*m)-S.q

theorem at_one {f : ℝ}
    (hd : u^2*K (u^2) (S.Z^2)-S.X^2*K (S.X^2) (S.Z^2) =
      (u^2-S.X^2)*D (S.X^2) (S.Z^2) + (u^2-S.X^2)^2*f) :
    S.E u 1 = (u-S.X)^2*S.curvature u f := by
  have he := value_at_one S.h S.X u _ _ _ _ (S.pi (u-S.X)) hd
  rw [E,B,vertical,one_pow,mul_one,mul_one,curvature]
  linarith only [he]

theorem slope_at_one {m : ℝ}
    (hd : W (u^2) (S.Z^2)-W (S.X^2) (S.Z^2) = (u^2-S.X^2)*m) :
    S.h*u^2*W (u^2) (S.Z^2)-S.T u = (u-S.X)*(u*S.crossSlope u m+S.delta) :=
  first_difference S.h S.X u _ _ _ S.q S.delta hd

theorem contact_test {f m : ℝ} (hh : 0 < S.h) (hz : 0 < S.Z)
    (hr : u^2+S.Z^2 < 1) (hy : u^2+S.Z^2*y^2 < 1)
    (hF : u^2*K (u^2) (S.Z^2)-S.X^2*K (S.X^2) (S.Z^2) =
      (u^2-S.X^2)*D (S.X^2) (S.Z^2) + (u^2-S.X^2)^2*f)
    (hW : W (u^2) (S.Z^2)-W (S.X^2) (S.Z^2) = (u^2-S.X^2)*m)
    (hl : 0 ≤ S.curvature u f)
    (hdet : (u*S.crossSlope u m+S.delta)^2 ≤
      S.curvature u f*(S.h*u^2*W (u^2) (S.Z^2))) :
    0 ≤ S.E u y := by
  apply pivot (r := 1) (C := u*S.crossSlope u m+S.delta) hh hz _ hy (at_one hF) _ hl
  · simpa using hdet
  · simpa using hr
  simpa only [one_pow,mul_one] using slope_at_one hW

end Shape
end CQC.Cover.Vertical
