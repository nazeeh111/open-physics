import CQC.Radial

/-! A global support on the closed disk for each reciprocal kernel
in the mixed third moment bound. -/

noncomputable section
namespace CQC.MomentLift

def kernel (a b : ℝ) := (1-a)*(1-b)*(1-a-b)/(2-a-b)
def slope (a b : ℝ) := (1-b)^2/(2-a-b)^2-(1-b)

theorem kernel_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b < 1) :
    0 < kernel a b := by
  have h₁ : 0 < 1-a := by linarith
  have h₂ : 0 < 1-b := by linarith
  have h₃ : 0 < 1-a-b := by linarith
  have h₄ : 0 < 2-a-b := by linarith
  unfold kernel
  positivity

theorem slope_bound {a b : ℝ} (ha : a ≤ 1/25) (hb : b ≤ 1/25) (hb₀ : 0 ≤ b) :
    slope a b ≤ -(2/3) := by
  have h : (48/25 : ℝ) ≤ 2-a-b := by linarith
  have hp : 0 < 2-a-b := by linarith
  have hk : (1-b)^2/(2-a-b)^2 ≤ 7/25 := by
    rw [div_le_iff₀ (sq_pos_of_pos hp)]
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 48/25) h 2
    have hv := pow_le_pow_left₀ (by linarith : 0 ≤ 1-b) (by linarith : 1-b ≤ 1) 2
    linarith
  unfold slope
  linarith

set_option maxHeartbeats 1500000 in
theorem remainder {a b p q : ℝ} (h : a+b < 1) (hk : a+p+(b+q) ≤ 1) :
    kernel (a+p) (b+q) =
      kernel a b + slope a b*p + slope b a*q + p*q +
        ((1-b)*p-(1-a)*q)^2/((2-a-b)^2*(2-(a+p)-(b+q))) := by
  have h₁ : 2-a-b ≠ 0 := by linarith
  have h₂ : 2-(a+p)-(b+q) ≠ 0 := by linarith
  unfold kernel slope
  rw [show 2-b-a = 2-a-b by ring]
  field_simp
  ring

private theorem rem_num {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (p q : ℝ) :
    p*q*(2-a-b)^2+((1-b)*p-(1-a)*q)^2 ≤ (|p|+|q|)^2 := by
  have h₁ : (1-a)^2 ≤ 1 := by nlinarith
  have h₂ : (1-b)^2 ≤ 1 := by nlinarith
  have h₃ : 0 ≤ (1-a)^2+(1-b)^2 := by positivity
  have hp : p*q ≤ |p| * |q| := by simpa only [abs_mul] using le_abs_self (p*q)
  have h₄ := mul_le_mul_of_nonneg_left hp h₃
  have h₅ := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (mul_nonneg (abs_nonneg p) (abs_nonneg q))
  linarith only [h₄,h₅, mul_le_mul_of_nonneg_right h₂ (sq_nonneg p),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg q),sq_abs p,sq_abs q]

theorem curvature {a b p q : ℝ}
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ≤ 1/25) (hb : b ≤ 1/25)
    (hk : a+p+(b+q) ≤ 1) :
    kernel (a+p) (b+q) ≤ kernel a b + slope a b*p + slope b a*q +
        7/25*(|p|+|q|)^2 := by
  have h : (48/25 : ℝ) ≤ 2-a-b := by linarith
  have hp : 0 < 2-a-b := by linarith
  have hx : (2-a-b)^2 ≤ (2-a-b)^2*(2-(a+p)-(b+q)) :=
    le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  have hy := div_le_div_of_nonneg_left (sq_nonneg ((1-b)*p-(1-a)*q))
    (sq_pos_of_pos hp) hx
  have hn := rem_num ha₀ (by linarith : a ≤ 1) hb₀ (by linarith : b ≤ 1) p q
  have hz : 1 ≤ 7/25*(2-a-b)^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 48/25) h 2]
  have hu : ((1-b)*p-(1-a)*q)^2/(2-a-b)^2 ≤ 7/25*(|p|+|q|)^2-p*q := by
    rw [div_le_iff₀ (sq_pos_of_pos hp)]
    linarith only [hn, mul_le_mul_of_nonneg_right hz (sq_nonneg (|p|+|q|))]
  rw [remainder (by linarith : a+b < 1) hk]
  linarith only [hy,hu]

private theorem cauchy (a b u v : ℝ) :
    (|a*u|+|b*v|)^2 ≤ (a^2+b^2)*(u^2+v^2) := by
  simp only [abs_mul,add_sq,mul_pow,sq_abs]
  have h := sq_nonneg (|a| * |v| - |b| * |u|)
  simp only [sub_sq, mul_pow, sq_abs] at h
  linarith only [h]

theorem distance {u v x z r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : x^2 ≤ 1/25) (hz : z^2 ≤ 1/25) (hu : u^2+v^2 ≤ 1) :
    (|r*u^2-r*x^2|+|s*v^2-s*z^2|)^2 ≤
      54/25*(r*(u-x)^2+s*(v-z)^2) := by
  rw [show r*u^2-r*x^2 = (u+x)*(r*(u-x)) by ring,
    show s*v^2-s*z^2 = (v+z)*(s*(v-z)) by ring]
  apply (cauchy _ _ _ _).trans
  have h₁ : (u+x)^2+(v+z)^2 ≤ 54/25 := by
    linarith only [sq_nonneg (u-x),sq_nonneg (v-z),hx,hz,hu]
  have h₂ : (r*(u-x))^2+(s*(v-z))^2 ≤ r*(u-x)^2+s*(v-z)^2 := by
    rw [mul_pow, mul_pow]
    exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith : r^2 ≤ r) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (by nlinarith : s^2 ≤ s) (sq_nonneg _))
  exact mul_le_mul h₁ h₂ (by positivity) (by norm_num)

def K (r s u v : ℝ) := kernel (r*u^2) (s*v^2)
def m (r s x z : ℝ) := 2*r*x*slope (r*x^2) (s*z^2)

theorem disk {u v r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1) :
    r*u^2+s*v^2 ≤ u^2+v^2 :=
  add_le_add (mul_le_of_le_one_left (sq_nonneg _) hr)
    (mul_le_of_le_one_left (sq_nonneg _) hs)

theorem positive {u v r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hu : u^2+v^2 < 1) :
    0 < K r s u v :=
  kernel_pos (by positivity) (by positivity) ((disk hr' hs').trans_lt hu)

set_option maxHeartbeats 900000 in
theorem support {u v x z r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : x^2 ≤ 1/25) (hz : z^2 ≤ 1/25) (hu : u^2+v^2 ≤ 1) :
    K r s u v ≤ K r s x z + m r s x z*(u-x) + m s r z x*(v-z) := by
  have ha := (mul_le_of_le_one_left (sq_nonneg x) hr').trans hx
  have hb := (mul_le_of_le_one_left (sq_nonneg z) hs').trans hz
  have hc : 0 ≤ r*x^2 := by positivity
  have hd : 0 ≤ s*z^2 := by positivity
  have hk := curvature (p := r*u^2-r*x^2) (q := s*v^2-s*z^2) hc hd ha hb
    (by linarith only [disk (u := u) (v := v) hr' hs',hu])
  rw [show r*x^2 + (r*u^2-r*x^2) = r*u^2 by ring,
    show s*z^2 + (s*v^2-s*z^2) = s*v^2 by ring] at hk
  have he := mul_le_mul_of_nonneg_right (slope_bound ha hb hd)
    (show 0 ≤ r*(u-x)^2 by positivity)
  have hf := mul_le_mul_of_nonneg_right (slope_bound hb ha hc)
    (show 0 ≤ s*(v-z)^2 by positivity)
  have hg := distance hr hr' hs hs' hx hz hu
  have hh : 0 ≤ r*(u-x)^2+s*(v-z)^2 := by positivity
  unfold K m
  linarith only [hk,he,hf,hg,hh]

end CQC.MomentLift
