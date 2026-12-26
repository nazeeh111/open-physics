import CQC.SmallIntegrals

/-! A reciprocal-kernel representation of the normalized disk cost.
The remainder is a nonnegative product times the exact squared
displacement. This retains contact even on the two axes. -/
noncomputable section
namespace CQC.Cover.Vertical
open Set

def c : ℝ := 79/100
def R (r t : ℝ) := 1/(1-r*t)
def kernel (r a b : ℝ) := r*(R r a*R r (a+b)-c*R r b)
def slope (r a b : ℝ) := r*(R r (a+b)^2-c*R r b^2)
def remainder (r a b v : ℝ) := r^2*(R r (a+b)^2*R r (a+v)-c*R r b^2*R r v)

variable {r a b v : ℝ}

theorem den (hr : r ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b) (hd : b < 1) :
    0 < 1-r*b := sub_pos.mpr ((mul_le_of_le_one_left hb hr.2).trans_lt hd)

theorem R_one (hr : r ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b) (hd : b < 1) : 1 ≤ R r b := by
  rw [R,le_div_iff₀ (den hr hb hd),one_mul]
  exact sub_le_self _ (mul_nonneg hr.1 hb)

theorem R_positive (hr : r ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b) (hd : b < 1) : 0 < R r b :=
  zero_lt_one.trans_le (R_one hr hb hd)

theorem R_larger (hr : r ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a+b < 1) : R r b ≤ R r (a+b) :=
  one_div_le_one_div_of_le (den hr (add_nonneg ha hb) hd)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) hr.1) _)

theorem difference (hr : r ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a+b < 1) :
    R r (a+b)-R r a = b*r*(R r a*R r (a+b)) := by
  have hn := den hr (add_nonneg ha hb) hd
  have hm := den hr ha (by linarith)
  unfold R
  field_simp
  ring

theorem normalized (hr : r ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a+b < 1) :
    b*kernel r a b = R r (a+b)-R r a-c*(R r b-1) := by
  have h := difference hr (a := 0) le_rfl hb (by linarith)
  have he : R r 0 = 1 := by simp [R]
  rw [zero_add,he] at h
  rw [difference hr ha hb hd,h,kernel]
  ring

theorem tangent_identity (hr : r ∈ Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (hb' : b < 1) (hv : 0 ≤ v) (hv' : v < 1) :
    R r v - R r b - (v-b)*r*R r b^2 = (v-b)^2*r^2*R r b^2*R r v := by
  have h1 := den hr hb hb'
  have h2 := den hr hv hv'
  unfold R
  field_simp
  ring

theorem exact_tangent (hr : r ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hd : a+b < 1) (he : a+v < 1) :
    v*kernel r a v - b*kernel r a b - (v-b)*slope r a b =
      (v-b)^2*remainder r a b v := by
  have h1 := tangent_identity hr (add_nonneg ha hb) hd (add_nonneg ha hv) he
  rw [add_sub_add_left_eq_sub] at h1
  have h2 := tangent_identity hr hb (by linarith) hv (by linarith)
  rw [normalized hr ha hv he,normalized hr ha hb hd,slope,remainder]
  unfold c
  linarith only [h1,h2]

theorem next_nonneg (hr : r ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hd : a+b < 1) (he : a+v < 1) :
    0 ≤ remainder r a b v := by
  have h1 := R_positive hr hb (by linarith)
  have h2 := R_positive hr hv (by linarith)
  have h3 := pow_le_pow_left₀ h1.le (R_larger hr ha hb hd) 2
  have h4 := mul_le_mul h3 (R_larger hr ha hv he) h2.le (sq_nonneg _)
  apply mul_nonneg (sq_nonneg _)
  unfold c
  linarith only [h4,mul_nonneg (sq_nonneg (R r b)) h2.le]

theorem kernel_gain (hr : r ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a+b < 1) :
    (1-c)*r ≤ kernel r a b := by
  have p := R_positive hr hb (by linarith)
  have q := R_one hr ha (by linarith)
  have ht := R_larger hr ha hb hd
  rw [kernel,mul_comm (1-c)]
  apply mul_le_mul_of_nonneg_left _ hr.1
  unfold c
  linarith only [ht,R_one hr hb (by linarith),le_mul_of_one_le_left (p.le.trans ht) q]

end CQC.Cover.Vertical
