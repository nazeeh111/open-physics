import CQC.DiskBonus

/-! An improved quadratic lower bound after restricting to a half-line.
The cut at r is justified by an inequality on the actual slope. -/

noncomputable section
namespace CQC.Cover.Vertical.Shape
open CQC.Cover

variable {S : Shape} {u y r l m : ℝ}

def enhanced (S : Shape) (u r : ℝ) :=
  let a := W (u^2) (S.Z^2)
  a + (1+r)^2*(a-K (u^2) (S.Z^2))

theorem enhanced_nonnegative (h : u^2+S.Z^2 < 1) (r : ℝ) :
    0 ≤ S.enhanced u r :=
  add_nonneg (W_nonneg (sq_nonneg u) (sq_nonneg S.Z) h)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (W_bound (sq_nonneg _) (sq_nonneg _) h)))

set_option maxHeartbeats 800000 in
theorem enhanced_lower (hh : 0 < S.h) (hz : 0 < S.Z)
    (ht : u^2+S.Z^2 < 1) (hy : u^2+S.Z^2*y^2 < 1) (hr : 0 ≤ r) (hb : r ≤ y)
    (h₀ : S.E u 1 = (u-S.X)^2*l)
    (h₁ : S.h*u^2*W (u^2) (S.Z^2) - S.T u = (u-S.X)*m) :
    (u-S.X)^2*l + 2*(u-S.X)*m*(y-1) + S.h*u^2*S.enhanced u r*(y-1)^2 ≤ S.E u y := by
  have h := extra_support (sq_nonneg u) (sq_pos_of_pos hz) ht y hy
  have hsq : (1+r)^2*(y-1)^2 ≤ (y^2-1)^2 := by
    rw [show y^2-1 = (1+y)*(y-1) by ring,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hb) 2) (sq_nonneg _)
  have hn := mul_le_mul_of_nonneg_right hsq
    (sub_nonneg.mpr (W_bound (sq_nonneg _) (sq_nonneg _) ht))
  have hg := mul_le_mul_of_nonneg_left ((add_le_add le_rfl hn).trans h)
    (mul_nonneg hh.le (sq_nonneg u))
  simp only [E,vertical,one_pow,mul_one] at h₀
  rw [E,vertical,enhanced]
  linarith only [hg,h₀,congrArg (fun z : ℝ => z*(y-1)) h₁]

theorem enhanced_test (hh : 0 < S.h) (hz : 0 < S.Z)
    (ht : u^2+S.Z^2 < 1) (hy : u^2+S.Z^2*y^2 < 1)
    (hr : 0 ≤ r) (h1 : r ≤ 1)
    (cut : S.h*u^2*r*W (u^2) (S.Z^2*r^2) ≤ S.T u)
    (h₀ : S.E u 1 = (u-S.X)^2*l)
    (h₁ : S.h*u^2*W (u^2) (S.Z^2) - S.T u = (u-S.X)*m)
    (hl : 0 ≤ l) (hd : m^2 ≤ l*(S.h*u^2*S.enhanced u r)) : 0 ≤ S.E u y := by
  have hi : u^2+S.Z^2*r^2 < 1 :=
    lt_of_le_of_lt (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _)
      (by nlinarith only [hr,h1]))) ht
  have have_upper : ∀ v, r ≤ v → u^2+S.Z^2*v^2 < 1 → 0 ≤ S.E u v := by
    intro v hv hv'
    have hp := mul_nonneg (mul_nonneg hh.le (sq_nonneg u)) (enhanced_nonnegative ht r)
    have ha := determinant hl hp hd (u-S.X) (v-1)
    exact ha.trans (by
      refine le_trans (le_of_eq ?_) (enhanced_lower hh hz ht hv' hr hv h₀ h₁)
      ring)
  rcases le_total r y with h|h
  · exact have_upper y h hy
  exact (have_upper r le_rfl hi).trans (move_right hh hz hi hy h cut)

theorem enhanced_truncated (hh : 0 < S.h) (hz : 0 < S.Z) {a : ℝ}
    (h₀ : S.X^2+S.Z^2 ≤ a) (h₁ : u^2+S.Z^2 ≤ a) (ha : a < 1)
    (hr : 0 ≤ r) (h1 : r ≤ 1)
    (cut : S.h*u^2*r*W (u^2) (S.Z^2*r^2) ≤ S.T u)
    (hy : u^2+S.Z^2*y^2 < 1) (n : ℕ)
    (hl : 0 ≤ S.lowerL u n)
    (hm : ∀ m, S.validM u a n m → (S.gradient u m)^2 ≤
      S.lowerL u n*(S.h*u^2*S.enhanced u r)) : 0 ≤ S.E u y := by
  obtain ⟨l,m,he,hf,hv,hs⟩ := near_data hh h₀ h₁ ha n
  have hp := mul_nonneg (mul_nonneg hh.le (sq_nonneg u))
    (enhanced_nonnegative (h₁.trans_lt ha) r)
  exact enhanced_test hh hz (h₁.trans_lt ha) hy hr h1 cut hv hs (hl.trans he)
    ((hm m hf).trans (mul_le_mul_of_nonneg_right he hp))

end CQC.Cover.Vertical.Shape
