import CQC.HiddenQuadratic

/-! Tangent remainders for the reciprocal kernel. Work at fixed
s = t². Keeping the full one-coordinate remainder makes it possible
to subtract the second measurement before integration. -/
noncomputable section
namespace CQC.Small.Kernel
open Set

def value (s b u : ℝ) := 1/(1-s*(b+u^2))
def slope (s b x : ℝ) := 2*s*x*value s b x^2
def remainder (s b x u : ℝ) :=
  s*(u-x)^2*value s b u*(value s b x+2*s*x*(x+u)*value s b x^2)

variable {s b x u : ℝ}

theorem den (hs : s ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b) (hd : b+u^2 < 1) :
    0 < 1-s*(b+u^2) :=
  sub_pos.mpr ((mul_le_of_le_one_left (add_nonneg hb (sq_nonneg u)) hs.2).trans_lt hd)

theorem positive (hs : s ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b) (hd : b+u^2 < 1) :
    0 < value s b u := one_div_pos.mpr (den hs hb hd)

theorem major (hs : s ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b) (hd : b+u^2 < 1) :
    1 ≤ value s b u := by
  rw [value,le_div_iff₀ (den hs hb hd),one_mul]
  exact sub_le_self _ (mul_nonneg hs.1 (add_nonneg hb (sq_nonneg u)))

theorem mono {a : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : b+u^2 < 1) : value s a u ≤ value s b u := by
  exact one_div_le_one_div_of_le (den hs (ha.trans hab) hd)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add hab le_rfl) hs.1) _)

theorem expand (hs : s ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (hx : b+x^2 < 1) (hu : b+u^2 < 1) :
    value s b u = value s b x + slope s b x*(u-x) + remainder s b x u := by
  have h1 := den hs hb hx
  have h2 := den hs hb hu
  unfold slope remainder value
  field_simp
  ring

theorem remainder_ge (hs : s ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hd : b+x^2 < 1) (he : b+u^2 < 1) :
    remainder s 0 x u ≤ remainder s b x u := by
  have ax := mono hs le_rfl hb hd
  have au := mono hs le_rfl hb he
  have p := positive hs le_rfl ((add_le_add hb le_rfl).trans_lt hd)
  have q := positive hs le_rfl ((add_le_add hb le_rfl).trans_lt he)
  have hn := hs.1
  unfold remainder
  exact mul_le_mul (mul_le_mul_of_nonneg_left au (by positivity))
    (add_le_add ax (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le ax 2) (by positivity)))
    (by positivity) (mul_nonneg (by positivity) (q.le.trans au))

theorem pure_ge (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hd : x^2 < 1) (he : u^2 < 1) :
    s*(u-x)^2*value s 0 u ≤ remainder s 0 x u := by
  have ax := major hs (b := 0) le_rfl (by simpa using hd : 0+x^2 < 1)
  have au := positive hs (b := 0) le_rfl (by simpa using he : 0+u^2 < 1)
  have hn := hs.1
  unfold remainder
  exact le_mul_of_one_le_right (by positivity) (ax.trans (le_add_of_nonneg_right (by positivity)))

end CQC.Small.Kernel
