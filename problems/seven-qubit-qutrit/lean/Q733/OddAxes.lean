import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Six centered eigenvalues, the variance forced by odd signs, and the
final scalar contradiction. The operator and Pauli identities are inputs. -/
namespace Q733.OddAxes
noncomputable section
open Finset
set_option maxHeartbeats 950000

theorem centered_upper (e : Fin 6 → ℝ) {v l : ℝ}
    (h0 : ∑ i, e i = 0) (h2 : ∑ i, (e i)^2 = v)
    (hl : 0 ≤ l) (hl2 : 6*l^2 = 5*v) (i : Fin 6) : e i ≤ l := by
  have h : (e i+e i/5)^2 ≤ ∑ j, (e j+e i/5)^2 :=
    single_le_sum (f := fun j => (e j+e i/5)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  have ht (j : Fin 6) :
      (e j+e i/5)^2 = (e j)^2+(2*e i/5)*e j + (e i/5)^2 := by ring
  conv_rhs at h => arg 2; ext j; rw [ht]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,h0,h2] at h
  norm_num at h
  by_contra! hn
  linarith only [h,hl2,mul_pos (sub_pos.mpr hn) (show 0 < e i+l by linarith only [hn,hl])]

theorem centered_cubic (e : Fin 6 → ℝ) {v l : ℝ}
    (h0 : ∑ i, e i = 0) (h2 : ∑ i, (e i)^2 = v)
    (hl : 0 ≤ l) (hl2 : 6*l^2 = 5*v) :
    ∑ i, (e i)^3 ≤ (4/5)*l*v := by
  have b (i : Fin 6) : 0 ≤ (3*l/5)*(e i)^2 - (e i)^3 +
      (9*l^2/25)*(e i)+l^3/25 := by
    have h := centered_upper e h0 h2 hl hl2 i
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (e i+l/5))]
  have hb := Finset.sum_nonneg (s := univ) (fun i _ => b i)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,h0,h2] at hb
  norm_num at hb
  linarith only [hb,congrArg (fun x : ℝ => x*l) hl2]

theorem sign_variance {h m S V : ℝ} (hh : 0.895 ≤ h)
    (hs : 1 ≤ 7-h*m^2+0.55*(7-m^2)) (hs0 : 0 ≤ S)
    (hn : 1 ≤ m^2*S)
    (hdiag : 49*h^2/36*(S-1/7) ≤ V) : 0.004 ≤ V := by
  have hm : m^2 ≤ 1970/289 := by
    linarith only [hs,mul_le_mul_of_nonneg_right hh (sq_nonneg m)]
  have ht : 289/1970 ≤ S := by linarith only [hn,mul_le_mul_of_nonneg_right hm hs0]
  have hz : 0.895^2 ≤ h^2 := by nlinarith only [hh]
  have hq := mul_le_mul hz (show 289/1970-1/7 ≤ S-1/7 by linarith only [ht])
    (by norm_num) (sq_nonneg h)
  linarith only [hq,hdiag]

theorem variance_gain {u V a h m S : ℝ} (ha : 0 ≤ a) (hh : 0.73 ≤ h)
    (hc : 0.81 ≤ h^2+2*a)
    (hs : 1 ≤ 7-h*m^2+0.55*(7-m^2)) (hs0 : 0 ≤ S)
    (hn : 1 ≤ m^2*S) (hdiag : 49*h^2/36*(S-1/7) ≤ V)
    (hv : 0 ≤ V) (hmax : V ≤ 0.167) (hu : u^2 = (8/15)*V) :
    0.001 ≤ (0.31-u)*V+0.27*a := by
  have bu : u ≤ 0.299 := by nlinarith only [hu,hmax]
  by_cases big : 0.004 ≤ a
  · linarith only [big,mul_nonneg (show 0 ≤ 0.31-u by linarith only [bu]) hv]
  have h' : 0.895 ≤ h := by
    by_contra! h1
    linarith only [hc,lt_of_not_ge big,
      mul_pos (sub_pos.mpr h1) (show 0 < 0.895+h by linarith only [hh])]
  have low := sign_variance h' hs hs0 hn hdiag
  rcases le_or_gt u 0.06 with t1|t1
  · linarith only [low,ha,mul_le_mul_of_nonneg_right t1 hv]
  rcases le_or_gt u 0.15 with t2|t2
  · nlinarith only [hu,ha,t1,mul_le_mul_of_nonneg_right t2 hv]
  rcases le_or_gt u 0.28 with t3|t3
  · nlinarith only [hu,ha,t2,mul_le_mul_of_nonneg_right t3 hv]
  nlinarith only [hu,ha,t3,mul_le_mul_of_nonneg_right bu hv]

theorem schur_refinement {μ h p j a : ℝ}
    (hμ : 0.81 ≤ μ^2+2*(a-p))
    (hbound : μ*(μ-h) ≤ p - (2/3)*(h*p+j)) :
    (4/3)*(h*p+j) ≤ h^2-0.81+2*a := by
  linarith only [hμ,hbound,sq_nonneg (μ-h)]

theorem odd_contradiction {a z h V u W p j : ℝ}
    (ha : 0 ≤ a) (hh : 0.73 ≤ h) (hp : 0 ≤ p) (hp' : p ≤ a)
    (hs : 0 ≤ h*p+j) (h2 : (4/3)*(h*p+j) ≤ h^2-0.81+2*a)
    (hv : 0 ≤ V) (hu : V ≤ 0.167)
    (hg : 0.001 ≤ (0.31-u)*V+0.27*a)
    (hc : (35/36)*h^3+(7/6)*0.76*h^2+(0.76-h/2)*V-u*V ≤ 1.52*z-W)
    (hm : 4.7*a-2*p+1.52*z-W-2.7*j < 1.4279) : False := by
  have ht : 1.42695+(2639/1200)*(h^2-0.81) ≤
      (35/36)*h^3+(7/6)*0.76*h^2 := by
    linarith only [mul_nonneg (sq_nonneg (h-0.9))
      (show 0 ≤ h+0.45 by linarith only [hh])]
  have ad : (h-0.9)*V/2 ≤ 0.05*(h^2-0.81+2*a) := by
    rcases le_or_gt h 0.9 with q|q
    · linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr q) hv,hs,h2]
    · have q1 : V ≤ 0.1*(h+0.9) := by linarith only [hu,q]
      linarith only [ha,mul_le_mul_of_nonneg_left q1 (sub_nonneg.mpr q.le)]
  linarith only [ht,ad,hc,hm,hg,hs,h2,hp',ha,mul_le_mul_of_nonneg_right hh hp]
end
end Q733.OddAxes
