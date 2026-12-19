import CQC.HiddenComplete
import Mathlib.Analysis.Convex.Deriv

/-! Necessity of the optimal coefficient for the quadratic comparison
on the horizontal axis. Only the restriction to affine lines which
pass through the critical radius is needed. -/

open Set Filter Topology CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def testRay (c x k t : ℝ) := (1+t*k)^2*(f ((x+t)^2)-c)
def primeRay (c x k t : ℝ) :=
  2*(1+t*k)*k*(f ((x+t)^2)-c) + (1+t*k)^2*fp ((x+t)^2)*(2*(x+t))

def RayConvex (c : ℝ) : Prop :=
  ∀ x k : ℝ, 0 < x → x < 1 → ConvexOn ℝ (Ioo (-x) (1-x)) (testRay c x k)

theorem prime_ray {x t : ℝ} (c k : ℝ) (ht : t ∈ Ioo (-x) (1-x)) :
    HasDerivAt (testRay c x k) (primeRay c x k t) t := by
  have hp : 0 < x+t := by linarith [ht.1]
  have hr : x+t < 1 := by linarith [ht.2]
  have hd := hasDerivAt_id' t
  have he := (deriv_f (sq_pos_of_pos hp) (by nlinarith : (x+t)^2 < 1)).comp t
    ((hd.const_add x).pow 2)
  apply ((((hd.mul_const k).const_add 1).pow 2).mul (he.sub_const c)).congr_deriv
  simp only [Function.comp_apply,primeRay,fp]
  ring

theorem second_ray {x : ℝ} (c k : ℝ) (hx : 0 < x) (hu : x < 1) :
    HasDerivAt (primeRay c x k)
      (2*(k^2*(f (x^2)-c) + 4*x*fp (x^2)*k + fp (x^2) + 2*x^2*fpp (x^2))) 0 := by
  have hp : 0 < (x+0)^2 := by simpa using sq_pos_of_pos hx
  have hr : (x+0)^2 < 1 := by nlinarith
  have hd := hasDerivAt_id' (0:ℝ)
  have hw := (hd.mul_const k).const_add 1
  have hu' := hd.const_add x
  have he := (deriv_f hp hr).comp 0 (hu'.pow 2)
  have hf := (deriv_fp hp hr).comp 0 (hu'.pow 2)
  have h₁ := ((hw.const_mul 2).mul_const k).mul (he.sub_const c)
  have h₂ := ((hw.pow 2).mul hf).mul (hu'.const_mul 2)
  apply (h₁.add h₂).congr_deriv
  simp only [Function.comp_apply,add_zero,fp]
  ring

theorem second_nonneg {x c : ℝ} (k : ℝ) (hx : 0 < x) (hu : x < 1)
    (h : RayConvex c) :
    0 ≤ k^2*(f (x^2)-c) + 4*x*fp (x^2)*k + fp (x^2) + 2*x^2*fpp (x^2) := by
  have hd := (h x k hx hu).monotoneOn_deriv
    (fun _ hi => (prime_ray c k hi).differentiableAt)
  have h₀ : (0:ℝ) ∈ Ioo (-x) (1-x) := ⟨neg_lt_zero.mpr hx,sub_pos.mpr hu⟩
  have hh : 0 ≤ 2*(k^2*(f (x^2)-c) + 4*x*fp (x^2)*k + fp (x^2) + 2*x^2*fpp (x^2)) := by
    apply ge_of_tendsto (second_ray c k hx hu).tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hu)] with t ht
    have hₜ : t ∈ Ioo (-x) (1-x) := ⟨h₀.1.trans ht.1,ht.2⟩
    have hi := hd h₀ hₜ ht.1.le
    rw [(prime_ray c k h₀).deriv,(prime_ray c k hₜ).deriv] at hi
    rw [smul_eq_mul,zero_add]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hi)
  linarith only [hh]

theorem ray_bound {c : ℝ} (h : RayConvex c) : c ≤ cStar := by
  let x := Real.sqrt sStar
  have hs := root_spec.1
  have ht := root_spec.2.1
  have hx : 0 < x := Real.sqrt_pos.mpr hs
  have hr : x^2 = sStar := Real.sq_sqrt hs.le
  have hu : x < 1 := by nlinarith
  let r := fp (x^2)+2*x^2*fpp (x^2)
  have hp : 0 < 1-x^2 := by linarith
  have hn := denom_pos (sq_pos_of_pos hx) (by nlinarith : x^2 < 1)
  have hf := fp_pos (sq_pos_of_pos hx) (by nlinarith)
  have hr' : r = (1-2*(1-x^2)*D (x^2))/(1-x^2)^2 :=
    axis_identity (sq_pos_of_pos hx) (by nlinarith)
  have hq : 0 < r := by rw [hr']; exact div_pos hn (sq_pos_of_pos hp)
  let a := 2*x*fp (x^2)
  have ha : 0 < a := by unfold a; positivity
  have hb : cStar = f (x^2)-a^2/r := by
    rw [cStar,← root_value hs ht root_spec.2.2.1,← hr,axis,hr']
    unfold a fp
    field_simp
    ring
  have hc : 0 ≤ (r/a)^2*(f (x^2)-c)-2*a*(r/a)+r := by
    have hh := second_nonneg (-(r/a)) hx hu h
    dsimp only [a,r] at hh ⊢
    linarith only [hh]
  rw [hb,le_sub_comm,div_le_iff₀ hq]
  field_simp at hc
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos ha) ha),zero_mul] at hc
  apply le_of_mul_le_mul_left _ (mul_pos hq ha)
  linarith only [hc]

end CQC.Hidden
