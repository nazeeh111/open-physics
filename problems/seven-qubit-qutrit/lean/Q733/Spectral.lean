import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The scalar and finite-sum steps following the spectral decomposition.
The moment certificates and the operator interpretation are separate. -/

namespace Q733.Spectral
set_option maxHeartbeats 500000

abbrev I21 := Fin 21

open Finset
noncomputable section

structure Bounds (a v w h : ℝ) : Prop where
  a0 : 0 ≤ a
  simplex : v ≤ 2 - 6*a
  second : v < 1.411
  third : -w < 0.890365
  first : h ≤ 0.64 → v + 0.525*a < 1.340
  next : h ≤ 0.56 → v + 0.525*a < 1.322
  final : h ≤ 0.53 → 0.73*v + 0.30325*a - w < 1.811

structure Spectrum (v w h t : ℝ) (y : I21 → ℝ) : Prop where
  trace : ∑ i, y i = t
  second : ∑ i, (y i)^2 = v-t^2
  third : ∑ i, (y i)^3 = w+t^3
  top : ∀ i, y i ≤ h
  attained : ∃ i, y i = h

variable {v w h t a : ℝ} {y : I21 → ℝ}

theorem point_le {f : I21 → ℝ} (hf : ∀ j, 0 ≤ f j) (i : I21) :
    f i ≤ ∑ j, f j :=
  single_le_sum (f := f) (fun j _ => hf j) (mem_univ i)

lemma cube_le (H : ℝ) (hx : ∀ i, y i ≤ H) :
    ∑ i, (y i)^3 ≤ H * ∑ i, (y i)^2 := by
  rw [Finset.mul_sum]
  exact sum_le_sum (fun i _ => by linarith only [mul_nonneg (sub_nonneg.mpr (hx i)) (sq_nonneg (y i))])

theorem residual (b : Bounds a v w h) (s : Spectrum v w h t y)
    (ht : 0.9999 ≤ t) :
    0.05 < h ∧ h < 0.64 ∧ (∀ i, -0.36 < y i) ∧ a < 0.129 := by
  have sq : (0.9999:ℝ)^2 ≤ t^2 := by nlinarith only [ht]
  have cu : (0.9999:ℝ)^3 ≤ t^3 := by
    have h2 : (0.9999:ℝ)^2 ≤ t^2 := by nlinarith only [ht]
    linarith only [h2,mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
  have se : ∑ i, (y i)^2 < 0.412 := by linarith only [sq,b.second,s.second]
  have th : 0.109 < ∑ i, (y i)^3 := by linarith only [cu,b.third,s.third]
  have yl (i : I21) : (y i)^2 ≤ ∑ j, (y j)^2 :=
    point_le (f := fun j => (y j)^2) (fun j => sq_nonneg _) i
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hh
    linarith only [th,se,cube_le 0.05 (fun i => (s.top i).trans hh)]
  · obtain ⟨i,hi⟩ := s.attained
    have hs := point_le (f := fun j => (y j - 0.017)^2) (fun j => sq_nonneg _) i
    have hw : ∑ j, (y j - 0.017)^2 =
        ∑ j, (y j)^2 - 0.034 * ∑ j, y j + 21*0.017^2 := by
      simp_rw [show ∀ x : ℝ, (x-0.017)^2 = x^2-0.034*x+0.017^2 from fun x => by ring]
      rw [sum_add_distrib,sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [hi,hw,s.trace] at hs
    by_contra! hmax
    nlinarith only [ht,hs,hmax,se]
  · intro i
    by_contra! hi
    have skip (j : I21) (hj : j ≠ i) : y j ≤ 0.532 := by
      have hu := sum_le_sum_of_subset_of_nonneg (f := fun k => (y k)^2)
        (subset_univ ({i,j} : Finset I21)) (fun k _ _ => sq_nonneg _)
      rw [sum_pair hj.symm] at hu
      nlinarith only [hu,hi,se]
    let loss := fun j => 0.532*(y j)^2-(y j)^3
    have hn (j : I21) : 0 ≤ loss j := by
      have lim : y j ≤ 0.532 := by
        by_cases hj : j = i
        · subst j
          linarith
        · exact skip j hj
      unfold loss
      linarith only [mul_nonneg (sub_nonneg.mpr lim) (sq_nonneg (y j))]
    have he := point_le hn i
    unfold loss at he
    rw [sum_sub_distrib, ← Finset.mul_sum] at he
    nlinarith only [hi,se,th,he,mul_nonpos_of_nonpos_of_nonneg
      (show y i + 0.36 ≤ 0 by linarith) (sq_nonneg (y i))]
  · have lo : 0.228 < ∑ j, (y j)^2 := by
      by_contra! hu
      have hz (j : I21) : y j ≤ 0.478 := by nlinarith only [hu,yl j]
      linarith only [hu,th,cube_le _ hz]
    linarith only [lo,s.second,b.simplex,sq]

/- The real-direction estimate from a complex bottom eigenvector. The
hypotheses u and beta are the squared sizes of the identity entry and
the imaginary part after the phase choice. -/
theorem projection (ht : 0.9999 ≤ t) (hh : 0.05 < h) (hcap : h < 0.64)
    (ha : 0 ≤ a) (hac : a < 0.129)
    (u beta A : ℝ) (hu : 0 ≤ u) (hu' : t^2*u ≤ a)
    (hb : 0 ≤ beta) (hb' : beta ≤ 1/2)
    (cross : (t-0.36)^2*(h+t)* (beta*(1-beta)^2) ≤ h*a)
    (hA : 1-u-beta ≤ A) :
    1-2.5*a ≤ A := by
  have hs : 0 ≤ beta*(1-beta)^2 := mul_nonneg hb (sq_nonneg _)
  have hk : h ≤ 0.955*(t-0.36)^2*(h+t) := by
    have h0 : (0.6399:ℝ)^2 ≤ (t-0.36)^2 := by nlinarith only [ht]
    linarith only [ht,hcap,mul_le_mul_of_nonneg_right h0 (show 0 ≤ h+t by linarith)]
  have small : beta*(1-beta)^2 ≤ 0.955*a := by
    have pos : 0 < (t-0.36)^2*(h+t) :=
      mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    apply le_of_mul_le_mul_left _ pos
    linarith only [cross,mul_le_mul_of_nonneg_right hk ha]
  have cut : beta < 0.2 := by
    by_contra! hx
    have he : beta^2 - 1.5*beta + 0.25 ≤ 0 := by nlinarith only [hx,hb']
    linarith only [small,hac,mul_nonneg_of_nonpos_of_nonpos (show beta-0.5 ≤ 0 by linarith) he]
  have hb2 : 0.64*beta ≤ 0.955*a := by
    have : (0.64:ℝ) ≤ (1-beta)^2 := by nlinarith only [cut]
    linarith only [mul_le_mul_of_nonneg_left this hb,small]
  have hu2 : 0.999*u ≤ a := by
    have : (0.999:ℝ) ≤ t^2 := by nlinarith only [ht]
    linarith only [mul_le_mul_of_nonneg_right this hu,hu']
  linarith only [hb2,hu2,hA,ha]

def loss (x q : ℝ) := q*(x-0.1)^2+(1-q)*x^2

theorem endgame (b : Bounds a v w h) (s : Spectrum v w h t y)
    (ht : 0.9999 ≤ t) (ht' : t ≤ 1) (A : ℝ) (q : I21 → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (qsum : ∑ i, q i = 7-A)
    (qt : ∑ i, q i*y i = t*A) (hA : 1-2.5*a ≤ A) : False := by
  obtain ⟨hh,_,_,_⟩ := residual b s ht
  have cap := (residual b s ht).2.1.le
  have hn (i : I21) : 0 ≤ loss (y i) (q i) :=
    add_nonneg (mul_nonneg (hq i).1 (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr (hq i).2) (sq_nonneg _))
  have lm : ∑ i, loss (y i) (q i) =
      v-t^2-0.2*(t*A)+0.01*(7-A) := by
    have e (i : I21) : loss (y i) (q i) =
        (y i)^2 - 0.2*(q i*y i)+0.01*q i := by unfold loss; ring
    simp_rw [e]
    rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
      s.second,qt,qsum]
  obtain ⟨i,hi⟩ := s.attained
  have low := point_le hn i
  rw [lm,hi] at low
  have d : (h-0.1)^2 ≤ loss h (q i) := by
    unfold loss
    linarith only [mul_nonneg (sub_nonneg.mpr (hq i).2)
      (show 0 ≤ 0.2*h-0.01 by linarith)]
  have ta : t-2.5*a ≤ t*A := by
    linarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ t by linarith),
      mul_le_mul_of_nonneg_left ht' b.a0]
  have step : 0.9999^2 + 0.2*0.9999 - 0.06 + (h-0.1)^2 ≤ v+0.525*a := by
    linarith only [d,low,hA,ta,ht,show (0.9999:ℝ)^2 ≤ t^2 by nlinarith only [ht]]
  have cap1 : h ≤ 0.56 := by
    by_contra! H
    nlinarith only [H,step,b.first cap]
  have cap2 : h ≤ 0.53 := by
    by_contra! H
    nlinarith only [H,step,b.next cap1]
  have p (j : I21) : (y j)^3 ≤
      0.53*loss (y j) (q j) + 0.2*(y j)^2 - 0.01*(q j*y j) := by
    have H := mul_le_mul_of_nonneg_right ((s.top j).trans cap2) (hn j)
    have U := mul_le_mul_of_nonneg_right (hq j).2 (sq_nonneg (y j))
    unfold loss at H ⊢
    linarith only [H,U]
  have total := sum_le_sum (s := univ) (fun j _ => p j)
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,s.third,s.second,lm,qt] at total
  have te : (0.9999:ℝ)^3 ≤ t^3 := by
    have h2 : (0.9999:ℝ)^2 ≤ t^2 := by nlinarith only [ht]
    linarith only [h2,mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
  linarith only [total,te,ta,hA,b.final cap2,ht,
    show (0.9999:ℝ)^2 ≤ t^2 by nlinarith only [ht]]

end
end Q733.Spectral
