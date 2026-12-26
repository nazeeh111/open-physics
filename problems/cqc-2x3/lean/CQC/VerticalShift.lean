import CQC.VerticalNear

/-! A moving vertical pivot. The test retains the displacement
factor even when the two real contact coordinates agree. -/
noncomputable section
namespace CQC.Cover.Vertical.Shape

variable {S : Shape} {u y d l m b r : ℝ}

def moved (S : Shape) (u d : ℝ) := 1+d*(u-S.X)

def movedValue (S : Shape) (u d l m b : ℝ) :=
  l+2*d*m+S.h*u^2*d^2*(W (u^2) (S.Z^2)+S.Z^2*(2+d*(u-S.X))^2*b)

def movedSlope (S : Shape) (u d m r : ℝ) :=
  m+S.h*u^2*d*(W (u^2) (S.Z^2*(S.moved u d)^2)+S.Z^2*(2+d*(u-S.X))*r)

theorem shift_test (hh : 0 < S.h) (hz : 0 < S.Z)
    (hr : u^2+S.Z^2*(S.moved u d)^2 < 1) (hy : u^2+S.Z^2*y^2 < 1)
    (h₀ : S.E u 1 = (u-S.X)^2*l)
    (h₁ : S.h*u^2*W (u^2) (S.Z^2) - S.T u = (u-S.X)*m)
    (hb : (S.moved u d)^2*K (u^2) (S.Z^2*(S.moved u d)^2) -
      K (u^2) (S.Z^2) - W (u^2) (S.Z^2)*((S.moved u d)^2-1) =
      S.Z^2*((S.moved u d)^2-1)^2*b)
    (hd : W (u^2) (S.Z^2*(S.moved u d)^2) - W (u^2) (S.Z^2) =
      S.Z^2*((S.moved u d)^2-1)*r)
    (hl : 0 ≤ S.movedValue u d l m b)
    (hdet : (S.movedSlope u d m r)^2 ≤
      S.movedValue u d l m b*(S.h*u^2*W (u^2) (S.Z^2*(S.moved u d)^2))) :
    0 ≤ S.E u y := by
  have he : vertical S.h (u^2) (K (u^2) (S.Z^2)) 1 (S.T u) (S.B u) =
      (u-S.X)^2*l := by simpa only [E,one_pow,mul_one] using h₀
  apply pivot (a := u-S.X) hh hz hr hy _ _ hl hdet
  · exact shifted_value _ _ _ _ _ _ _ _ _ _ _ _ d he h₁ hb
  exact shifted_slope _ _ _ _ _ _ _ _ _ d h₁ hd

theorem reflect {S : Shape} {u y : ℝ} (ht : 0 ≤ S.T u) :
    S.E u |y| ≤ S.E u y := by
  simp only [E,vertical,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self y) ht]

theorem monotone_W {w t v : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) (hv : t ≤ v)
    (hd : w+v < 1) : W w t ≤ W w v := by
  rcases hv.eq_or_lt with h|h
  · rw [h]
  have he : w+t < 1 := by linarith
  have a := support hw ht (ht.trans hv) he hd
  have b := support hw (ht.trans hv) ht hd he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [a,b]

theorem move_right (hh : 0 < S.h) (hz : 0 < S.Z)
    (hr : u^2+S.Z^2*r^2 < 1) (hy : u^2+S.Z^2*y^2 < 1)
    (hb : y ≤ r)
    (hs : S.h*u^2*r*W (u^2) (S.Z^2*r^2) ≤ S.T u) :
    S.E u r ≤ S.E u y := by
  have hx := support_scaled (sq_nonneg u) (sq_pos_of_pos hz) hr hy
  have hp := mul_nonneg hh.le (sq_nonneg u)
  have hw : 0 ≤ W (u^2) (S.Z^2*r^2) := by
    have ht := mul_nonneg (sq_nonneg S.Z) (sq_nonneg r)
    linarith only [W_bound (sq_nonneg u) ht hr,K_positive (sq_nonneg u) ht hr]
  have hn : 0 ≤ r-y := sub_nonneg.mpr hb
  rw [E,E,vertical,vertical]
  linarith only [mul_le_mul_of_nonneg_left hx hp,mul_le_mul_of_nonneg_right hs hn,
    mul_nonneg (mul_nonneg hp hw) (sq_nonneg (y-r))]

end CQC.Cover.Vertical.Shape
