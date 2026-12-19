import CQC.HiddenAxis

/-! A pair of elementary rational enclosures. They are used to check
the root and the interval estimates without floating point. -/

open Set CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def pol (a b c d e y : ℝ) := a+b*y+c*y^2+d*y^3+e*y^4
def dpol (b c d e y : ℝ) := b+2*c*y+3*d*y^2+4*e*y^3

theorem deriv_pol (a b c d e y : ℝ) :
    HasDerivAt (pol a b c d e) (dpol b c d e y) y := by
  have h := hasDerivAt_id' y
  unfold pol dpol
  apply (((((h.const_mul b).const_add a).add ((h.pow 2).const_mul c)).add
    ((h.pow 3).const_mul d)).add ((h.pow 4).const_mul e)).congr_deriv
  ring

def pl := pol 114064 1202984 1922874 572519 16384
def ql := pol 40320 725760 1905120 1058400 99225
def pu := pol 560 42472 125634 54511 2048
def qu := pol 0 20160 105840 88200 11025

def dpl := dpol 1202984 1922874 572519 16384
def dql := dpol 725760 1905120 1058400 99225
def dpu := dpol 42472 125634 54511 2048
def dqu := dpol 20160 105840 88200 11025

theorem ql_pos {y : ℝ} (hy : 0 ≤ y) : 0 < ql y := by
  unfold ql pol
  positivity

theorem qu_pos {y : ℝ} (hy : 0 < y) : 0 < qu y := by
  unfold qu pol
  positivity

def res (p q a b y : ℝ) := q^2-y*((p-2*(1-y)*a)*q+2*(1-y)*p*b)

set_option maxHeartbeats 1000000 in
theorem residual_l (y : ℝ) :
    res (pl y) (ql y) (dpl y) (dql y) y = 1625702400*(1-y)^9 := by
  unfold res pl ql dpl dql pol dpol
  ring

set_option maxHeartbeats 1000000 in
theorem residual_u (y : ℝ) :
    res (pu y) (qu y) (dpu y) (dqu y) y = -(22579200*y*(1-y)^8) := by
  unfold res pu qu dpu dqu pol dpol
  ring

def bound (p q : ℝ → ℝ) (r : ℝ) := A r - r*p (1-r^2)/q (1-r^2)

def dbound (p q a b : ℝ → ℝ) (r : ℝ) :=
  res (p (1-r^2)) (q (1-r^2)) (a (1-r^2)) (b (1-r^2)) (1-r^2) /
  ((1-r^2)*q (1-r^2)^2)

theorem deriv_bound {p q a b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hp : HasDerivAt p (a (1-r^2)) (1-r^2)) (hq : HasDerivAt q (b (1-r^2)) (1-r^2))
    (hv : 0 < q (1-r^2)) :
    HasDerivAt (bound p q) (dbound p q a b r) r := by
  have hd := hasDerivAt_id' r
  have ht := (hd.pow 2).const_sub 1
  have hw : 0 < 1-r^2 := by nlinarith
  apply ((hasDeriv_A hr hr').sub
    ((hd.mul (hp.comp r ht)).div (hq.comp r ht) hv.ne')).congr_deriv
  simp only [Function.comp_apply,dbound,res]
  field_simp
  ring_nf
  simp

theorem bound_l {r : ℝ} (hr : 0 < r) (hr' : r < 1) : 0 < bound pl ql r := by
  have h := incOn (f := bound pl ql) (d := dbound pl ql dpl dql) hr
    (fun t ht => deriv_bound (p := pl) (q := ql) (a := dpl) (b := dql) ht.1 (ht.2.trans_lt hr') (deriv_pol _ _ _ _ _ _)
      (deriv_pol _ _ _ _ _ _) (ql_pos (by nlinarith [ht.1,ht.2]))) (by
      intro t ht
      unfold dbound
      rw [residual_l,sub_sub_cancel]
      have hy : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
      exact div_pos (by have hp := ht.1; positivity) (mul_pos hy (sq_pos_of_pos (ql_pos hy.le))))
  simpa [bound] using h

theorem bound_u {r : ℝ} (hr : 0 < r) (hr' : r < 1) : bound pu qu r < 0 := by
  have h := incOn (f := fun t => -bound pu qu t) (d := fun t => -dbound pu qu dpu dqu t) hr
    (fun t ht => (deriv_bound (p := pu) (q := qu) (a := dpu) (b := dqu)
      ht.1 (ht.2.trans_lt hr') (deriv_pol _ _ _ _ _ _) (deriv_pol _ _ _ _ _ _)
      (qu_pos (by nlinarith [ht.1,ht.2]))).neg) (by
      intro t ht
      change 0 < -dbound pu qu dpu dqu t
      unfold dbound
      rw [residual_u,sub_sub_cancel,neg_div,neg_neg]
      have hy : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
      exact div_pos (by have hp := ht.1; positivity) (mul_pos hy (sq_pos_of_pos (qu_pos hy))))
  simpa [bound] using h

theorem f_bounds {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) :
    pl (1-s)/ql (1-s) ≤ f s ∧ f s ≤ pu (1-s)/qu (1-s) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    norm_num [pl,pu,ql,qu,pol,f,H]
  have hr := Real.sqrt_pos.mpr h
  have he := Real.sq_sqrt h.le
  have hu : Real.sqrt s < 1 := by nlinarith
  have hl := bound_l hr hu
  have hw := bound_u hr hu
  unfold bound at hl hw
  rw [he,sub_pos] at hl
  rw [he,sub_neg] at hw
  unfold f H
  rw [if_neg hr.ne',le_div_iff₀ hr,div_le_iff₀ hr]
  constructor
  · simpa only [mul_div_assoc,mul_comm _ (Real.sqrt s)] using hl.le
  · simpa only [mul_div_assoc,mul_comm _ (Real.sqrt s)] using hw.le

end CQC.Hidden
