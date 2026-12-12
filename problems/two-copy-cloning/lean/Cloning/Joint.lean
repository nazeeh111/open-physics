import Cloning.Cubic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination

/-! Mixed-branch incompatibility. The contractions by competing Bell tests
give the two half-norm hypotheses below. The complex inner product is
replaced by its real part, after a phase choice for the mixed pair. -/
namespace Cloning.Joint

open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Projection (P : E →ₗ[ℝ] E) : Prop where
  idem : ∀ x, P (P x) = P x
  symm : ∀ x y, ⟪P x,y⟫ = ⟪x,P y⟫

lemma Projection.pyth {P : E →ₗ[ℝ] E} (h : Projection P) (v : E) :
    ⟪v,P v⟫ = ‖P v‖^2 := by
  rw [← real_inner_self_eq_norm_sq, h.symm, h.idem]

/-- Commutation only on the first accepted vector is enough for this pair. -/
theorem commutingOverlap {P Q : E →ₗ[ℝ] E} (hp : Projection P) (hq : Projection Q)
    (v w : E) (pv : P v = v) (qw : Q w = w) (hc : P (Q v) = Q (P v))
    (cv : ‖Q v‖ = ‖v‖/2) (cw : ‖P w‖ = ‖w‖/2) :
    4 * ⟪v,w⟫ ≤ ‖v‖*‖w‖ := by
  have h := real_inner_le_norm (Q v) (P w)
  rw [← hp.symm, hc, pv, hq.symm, qw, cv, cw] at h
  linarith only [h]

/-- The four-vector comparison at mixed overlap at most a quarter. -/
theorem productCap (a b v w : E)
    (ab : 4 * ⟪a,b⟫ ≤ ‖a‖*‖b‖) (vw : 4 * ⟪v,w⟫ ≤ ‖v‖*‖w‖)
    (av : 2 * ⟪a,v⟫ ≤ ‖a‖*‖v‖) (aw : 2 * ⟪a,w⟫ ≤ ‖a‖*‖w‖)
    (bv : 2 * ⟪b,v⟫ ≤ ‖b‖*‖v‖) (bw : 2 * ⟪b,w⟫ ≤ ‖b‖*‖w‖) :
    4 * ‖(a+b)+(v+w)‖^2 ≤ 9 * (‖a‖^2+‖b‖^2+‖v‖^2+‖w‖^2) := by
  simp only [norm_add_sq_real, inner_add_left, inner_add_right]
  linarith only [ab,vw,av,aw,bv,bw,sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖v‖-‖w‖),
    sq_nonneg (‖a‖-‖v‖),sq_nonneg (‖a‖-‖w‖),sq_nonneg (‖b‖-‖v‖),
    sq_nonneg (‖b‖-‖w‖)]

theorem jointCap {P Q : E →ₗ[ℝ] E} (hp : Projection P) (hq : Projection Q)
    (a b v w : E) (pv : P v = v) (qw : Q w = w)
    (hc : ∀ z, P (Q z) = Q (P z))
    (cv : ‖Q v‖ = ‖v‖/2) (cw : ‖P w‖ = ‖w‖/2)
    (ab : 4 * ⟪a,b⟫ ≤ ‖a‖*‖b‖)
    (av : 2 * ⟪a,v⟫ ≤ ‖a‖*‖v‖) (aw : 2 * ⟪a,w⟫ ≤ ‖a‖*‖w‖)
    (bv : 2 * ⟪b,v⟫ ≤ ‖b‖*‖v‖) (bw : 2 * ⟪b,w⟫ ≤ ‖b‖*‖w‖) :
    4 * ‖(a+b)+(v+w)‖^2 ≤ 9 * (‖a‖^2+‖b‖^2+‖v‖^2+‖w‖^2) :=
  productCap a b v w ab (commutingOverlap hp hq v w pv qw (hc v) cv cw) av aw bv bw

/-- The angle argument in the paper gives the last scalar inequality,
where r = sqrt (3 * (4 - m^2)). -/
theorem angleInterval (m s r : ℝ) (root : Root s) (hm : m ≤ 2)
    (hr : r^2 = 3*(4-m^2)) (h : (s-m)*(s-1) ≤ 8+2*m+2*r) :
    14719 / 10000 < m ∧ m < 19245 / 10000 := by
  let t : ℝ := 519704 / 100000
  have lo : t ≤ s := by
    by_contra! hlt
    have ha := poly_strict (show 5 ≤ s by linarith [root.lo]) hlt
    have hb : poly t < 0 := by norm_num [poly,t]
    linarith only [ha,hb,root.zero]
  have lt : 5 < t := by norm_num [t]
  have hc := (mul_le_mul (sub_le_sub_right lo m) (sub_le_sub_right lo 1)
    (by linarith : 0 ≤ t-1) (by linarith : 0 ≤ s-m)).trans h
  have h1 : (t-m)*(t-1) - 8 - 2*m ≤ 2*r := by linarith only [hc]
  have h2 : 0 ≤ (t-m)*(t-1) - 8 - 2*m := by dsimp [t]; linarith only [hm]
  have h3 := pow_le_pow_left₀ h2 h1 2
  dsimp [t] at h3
  constructor
  · by_contra! bad
    linarith only [h3,hr,bad,sq_nonneg (m - 14719/10000)]
  · by_contra! bad
    linarith only [h3,hr,bad,sq_nonneg (m - 19245/10000)]

theorem normThreshold (m e : ℝ) (hm : 14719 / 10000 < m) (he : 0 ≤ e)
    (h : m^2 * (1+2*e) ≤ (1+4*e)^2) : 1787 / 10000 < e := by
  by_contra! bad
  have le := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 14719/10000) hm.le 2
  have hu := (mul_le_mul_of_nonneg_right le
    (show 0 ≤ 1+2*e by linarith only [he])).trans h
  linarith only [hu, mul_nonneg he (sub_nonneg.mpr bad), bad]

/-- A rational two-square proof of the threshold on a normalized mixed
accepted vector. Swapping the roles gives the bound on the other vector. -/
theorem occupied {P Q : E →ₗ[ℝ] E} (hp : Projection P) (hq : Projection Q)
    (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (pv : P v = v) (qw : Q w = w)
    (cv : ‖Q v‖ = 1/2) (cw : ‖P w‖ = 1/2)
    (h : 14719 / 10000 < 4 * ⟪v,w⟫) :
    1616 / 10000 < ‖P (Q v) - Q (P v)‖ := by
  have h1 : ⟪Q v,w⟫ = ⟪v,w⟫ := by rw [hq.symm,qw]
  have h2 : ⟪P w,v⟫ = ⟪v,w⟫ := by rw [hp.symm,pv,real_inner_comm]
  have h3 : ⟪Q v,v⟫ = (1/2:ℝ)^2 := by rw [real_inner_comm,hq.pyth,cv]
  have h4 : ⟪P w,w⟫ = (1/2:ℝ)^2 := by rw [real_inner_comm,hp.pyth,cw]
  have h5 : ⟪w,v⟫ = ⟪v,w⟫ := real_inner_comm v w
  have a := sq_nonneg ‖(Q v-P w) - (3/16:ℝ) • (w-v)‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_of_nonneg (by norm_num)] at a
  simp only [mul_pow,norm_sub_sq_real,inner_sub_left,inner_sub_right,
    cv,cw,hv,hw,h1,h2,h3,h4,h5] at a
  have hx : ⟪Q v-P (Q v),w-P w⟫ = ⟪v,w⟫ - ⟪Q v,P w⟫ := by
    rw [inner_sub_right,inner_sub_left,inner_sub_left,h1,hp.symm,hp.symm,hp.idem]
    ring
  have hy : ‖w-P w‖^2 = 3/4 := by
    rw [norm_sub_sq_real,hw,hp.pyth,cw]
    norm_num
  have b := sq_nonneg ‖(Q v-P (Q v)) - (3/16:ℝ) • (w-P w)‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (by norm_num),mul_pow,hy,hx] at b
  rw [pv,norm_sub_rev]
  by_contra! bad
  have small := pow_le_pow_left₀ (norm_nonneg _) bad 2
  linarith only [a,b,small,h]

theorem occupiedBoth {P Q : E →ₗ[ℝ] E} (hp : Projection P) (hq : Projection Q)
    (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (pv : P v = v) (qw : Q w = w)
    (cv : ‖Q v‖ = 1/2) (cw : ‖P w‖ = 1/2)
    (s r : ℝ) (root : Root s) (hm : 4 * ⟪v,w⟫ ≤ 2)
    (hr : r^2 = 3*(4-(4*⟪v,w⟫)^2))
    (h : (s-4*⟪v,w⟫)*(s-1) ≤ 8+2*(4*⟪v,w⟫)+2*r) :
    1616 / 10000 < ‖P (Q v) - Q (P v)‖ ∧
    1616 / 10000 < ‖P (Q w) - Q (P w)‖ := by
  have h0 := (angleInterval _ _ _ root hm hr h).1
  refine ⟨occupied hp hq v w hv hw pv qw cv cw h0, ?_⟩
  rw [norm_sub_rev]
  apply occupied hq hp w v hw hv qw pv cw cv
  rw [real_inner_comm]
  exact h0

end
end Cloning.Joint
