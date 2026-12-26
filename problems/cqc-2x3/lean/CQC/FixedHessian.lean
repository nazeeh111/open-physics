import CQC.FixedPolynomial

/-! A one-coordinate correction of 107/500 suffices on the whole disk.
The determinant comparison reduces to one scalar threshold and a square.
The proof does not divide by either component of the Bloch vector. -/
noncomputable section
namespace CQC.Cover.Plane.Fixed
open CQC.Hidden

theorem k_pos : 0 < kappa := by norm_num [kappa]
theorem k_lt : kappa < 1 := by norm_num [kappa]

theorem price_pos (x : ℝ) : 0 < 1-kappa*(1-x^2) := by
  linarith only [k_lt,mul_nonneg k_pos.le (sq_nonneg x)]

theorem factor_pos (s : ℝ) : 0 < factor s := by
  unfold factor
  positivity

theorem delta_pos {s : ℝ} (hs : 0 < s) (hu : s < 1) : 0 < delta s := by
  have h : 0 < 1-kappa*(1-s) := by
    linarith only [k_lt,mul_pos k_pos hs]
  exact pos_of_mul_pos_right ((sq_pos_of_pos h).trans_le (threshold hs hu)) (factor_pos _).le

def schur (x z d : ℝ) :=
  (2*d-1)*(1-kappa*(1-x^2))*z^2 + d*kappa*(1-x^2)^2

theorem minor {x z : ℝ} (hs : 0 < x^2+z^2) (hu : x^2+z^2 < 1) :
    0 ≤ schur x z (delta (x^2+z^2)) := by
  let s := x^2+z^2
  let t := 1-s
  let v := 2*(1-kappa*(1-x^2))*z^2 + kappa*(1-x^2)^2
  have hv : 0 ≤ v := add_nonneg
    (mul_nonneg (by have := price_pos x; positivity) (sq_nonneg z))
    (mul_nonneg k_pos.le (sq_nonneg _))
  have he : factor s * schur x z (delta s) =
      (factor s * delta s - numerator s)*v +
      kappa * (t*(1-kappa*t) - z^2*(1+kappa*t))^2 := by
    unfold schur v numerator factor t s
    ring
  apply nonneg_of_mul_nonneg_right _ (factor_pos s)
  rw [show delta (x^2+z^2) = delta s by rfl,he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (threshold hs hu)) hv)
    (mul_nonneg k_pos.le (sq_nonneg _))

theorem dual_price {x z : ℝ} (hs : 0 < x^2+z^2) (hu : x^2+z^2 < 1) (a b u v : ℝ) :
    let d := delta (x^2+z^2)
    d*mixed x z u v + 2*(1-d)*x*z*u*v +
    (2*a*u - (1-x^2)*u^2 - 1/(1-x^2)*a^2) +
    (2*b*v - (1-z^2)*v^2 - 1/(1-z^2)*b^2) ≤ curvature x z a b := by
  have h := radial_dual hs hu a b u v
  have g := inverse_identity hs u v
  dsimp only
  rw [curvature,variation,variation,add_comm (z^2) (x^2)]
  apply le_of_mul_le_mul_left _ hs
  unfold mixed at g ⊢
  linarith only [h,g]

theorem dual_substitute {x : ℝ} (hx : x^2 < 1) (a k : ℝ) :
    let u := (1-k*(1-x^2))*a/(1-x^2)
    2*a*u - (1-x^2)*u^2 - 1/(1-x^2)*a^2 = -k^2*(1-x^2)*a^2 := by
  have h := sub_pos.mpr hx
  dsimp only
  field_simp
  ring

theorem complete {x z d : ℝ} (hx : x^2 < 1) (hd : 0 < d) (hm : 0 ≤ schur x z d)
    (a v : ℝ) :
    let u := (1-kappa*(1-x^2))*a/(1-x^2)
    0 ≤ d*mixed x z u v + 2*(1-d)*x*z*u*v + kappa*(1-kappa*(1-x^2))*a^2 := by
  intro u
  have ha := sub_pos.mpr hx
  have h : d*(d*mixed x z u v + 2*(1-d)*x*z*u*v + kappa*(1-kappa*(1-x^2))*a^2) =
      (d*x*v+(1-d)*z*u)^2 + (1-kappa*(1-x^2))*(a/(1-x^2))^2*schur x z d := by
    unfold u mixed schur
    field_simp
    ring
  apply nonneg_of_mul_nonneg_right _ hd
  rw [h]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (price_pos x).le (sq_nonneg _)) hm)

theorem fixed_curvature {x z : ℝ} (hs : 0 < x^2+z^2) (hu : x^2+z^2 < 1) (a b : ℝ) :
    0 ≤ curvature x z a b + kappa*a^2 := by
  have hx : x^2 < 1 := by linarith only [hu,sq_nonneg z]
  have hz : z^2 < 1 := by linarith only [hu,sq_nonneg x]
  let u := (1-kappa*(1-x^2))*a/(1-x^2)
  let v := (1-0*(1-z^2))*b/(1-z^2)
  have h := dual_price hs hu a b u v
  have g := complete hx (delta_pos hs hu) (minor hs hu) a v
  have h1 : 2*a*u - (1-x^2)*u^2 - 1/(1-x^2)*a^2 = -kappa^2*(1-x^2)*a^2 :=
    dual_substitute hx a kappa
  have h2 : 2*b*v - (1-z^2)*v^2 - 1/(1-z^2)*b^2 = -(0:ℝ)^2*(1-z^2)*b^2 :=
    dual_substitute hz b 0
  dsimp only at h g
  unfold u at h h1
  linarith only [h,g,h1,h2]

end CQC.Cover.Plane.Fixed
