import Q733.GramAxes

/-! A cubic test of the seven-by-seven real correlation matrix.
The variables y are the negatives of the six remaining eigenvalues
after choosing the sign of the extreme eigenvalue. -/
namespace Q733.GramCubic
open Finset
noncomputable section
set_option maxHeartbeats 800000

theorem compressed {p a h A B : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : 0 ≤ a) (hid : A^2 ≤ 4*p*(1-p)*a)
    (hpair : B^2 ≤ (1-p)^2*h^2) :
    (A+B)^2 ≤ 2*a + h^2 := by
  have hl := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hp) (sub_nonneg.mpr hu)
  have hc := Q733.GramAxes.combine (A := A) (B := B) hl (sq_nonneg (1-p))
    (show 0 ≤ 2*a by linarith) (sq_nonneg h) (by linarith only [hid]) hpair
  linarith only [hc,mul_nonneg (sq_nonneg p) (show 0 ≤ 2*a+h^2 by
    linarith only [ha,sq_nonneg h])]

theorem positive_real {ρ d q j a g : ℝ} (hρ : 0.87 ≤ ρ)
    (hq : q ≤ d) (heig : (ρ-d)*(ρ-q) = j^2) (hj : j^2 ≤ a*g)
    (hg : g ≤ 1) (ha : 0 ≤ a) (htr : 4*a < 1.411) : 0 ≤ d := by
  by_contra! he
  have ht := mul_le_mul_of_nonneg_left hg ha
  have h₁ : 0.87 ≤ ρ-d := by linarith only [hρ,he]
  have h₂ : 0.87 ≤ ρ-q := by linarith only [h₁,hq]
  have hm := mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁])
  linarith only [hm,heig,hj,ht,htr]

theorem real_pair {p a d A h : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hid : A^2 ≤ 4*p*(1-p)*a)
    (hpair : d ≤ A + (1-p)*h) : d^2 ≤ 2*a+h^2 := by
  have ht := compressed (h := h) hp hu ha hid
    (show ((1-p)*h)^2 ≤ (1-p)^2*h^2 by rw [mul_pow])
  exact le_trans (pow_le_pow_left₀ hd hpair 2) ht

theorem small_eigenvalues {h z a r H : ℝ} (y : Fin 6 → ℝ)
    (ha : 0 ≤ a) (h1 : (7/6)*a+z < 5/9) (h2 : r^2 ≤ h^2+2*a)
    (hy : ∑ i, (y i)^2 = 2*z-h^2)
    (hH : 0 ≤ H) (hgap : 10/9-r^2 ≤ H^2) : ∀ i, y i ≤ H := by
  intro i
  have hb : (y i)^2 ≤ ∑ j, (y j)^2 :=
    single_le_sum (f := fun j => (y j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  by_contra! hu
  have hpos := mul_pos (sub_pos.mpr hu) (show 0 < y i + H by linarith only [hH,hu])
  linarith only [ha,h1,h2,hy,hb,hpos,hgap]

theorem cubic_minorant {h z w H : ℝ} (t : ℝ) (y : Fin 6 → ℝ)
    (hy : ∀ i, y i ≤ H) (hsum : ∑ i, y i = h)
    (hsq : ∑ i, (y i)^2 = 2*z-h^2) (hcube : ∑ i, (y i)^3 = h^3-w) :
    h^3+(H+2*t)*h^2+(2*H*t+t^2)*h-6*H*t^2 ≤ w+2*(H+2*t)*z := by
  have u (i : Fin 6) :
      0 ≤ (H+2*t)*(y i)^2 - (y i)^3 - (2*H*t+t^2)*y i + H*t^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr (hy i)) (sq_nonneg (y i-t))]
  have ht := sum_nonneg (s := univ) (fun i _ => u i)
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
      hsum,hsq,hcube] at ht
  norm_num at ht
  linarith only [ht]

theorem negative_bound {h z a w : ℝ} (y : Fin 6 → ℝ)
    (ha : 0 ≤ a) (hh : 0 ≤ h)
    (haxis : (7/6)*a+z < 5/9) (hsigned : 4.4*a+1.5*z+w < 1.42)
    (hsum : ∑ i, y i = h) (hsq : ∑ i, (y i)^2 = 2*z-h^2)
    (hcube : ∑ i, (y i)^3 = h^3-w) : h^2 + 2*a < 0.903^2 := by
  by_contra! hm
  have u := small_eigenvalues y ha haxis hm hsq (show (0:ℝ) ≤ 0.55 by norm_num)
    (by norm_num)
  have t := cubic_minorant 0.1 y u hsum hsq hcube
  have v := mul_nonneg (sq_nonneg (h-0.903))
    (show 0 ≤ h + 231803/602000 by linarith only [hh])
  linarith only [t,v,hm,ha,hsigned]

theorem positive_bound {h z a w : ℝ} (y : Fin 6 → ℝ)
    (ha : 0 ≤ a) (hh : 0 ≤ h)
    (haxis : (7/6)*a+z < 5/9) (hsigned : 4.4*a+1.5*z+w < 1.28)
    (hsum : ∑ i, y i = h) (hsq : ∑ i, (y i)^2 = 2*z-h^2)
    (hcube : ∑ i, (y i)^3 = h^3-w) : h^2 + 2*a < 0.87^2 := by
  by_contra! hm
  have u := small_eigenvalues y ha haxis hm hsq (show (0:ℝ) ≤ 0.60 by norm_num)
    (by norm_num)
  have t := cubic_minorant 0.075 y u hsum hsq hcube
  have v := mul_nonneg (sq_nonneg (h-0.87))
    (show 0 ≤ h + 8817/23200 by linarith only [hh])
  linarith only [t,v,hm,ha,hsigned]

theorem sharpen {ρ d v a b c h r : ℝ} (hr : 0.87 ≤ r) (htr : v < 1.411)
    (hsplit : 2*ρ^2 ≤ v ∨ ρ^2 ≤ d^2 + 2*c)
    (hreal : d^2 ≤ 2*b + h^2) (hall : a = b+c)
    (hh : h^2 + 2*a < r^2) : ρ^2 < r^2 := by
  rcases hsplit with hv | hv
  · nlinarith only [hv,htr,hr]
  · linarith only [hv,hreal,hall,hh]

theorem interval {x : ℝ} (hn : x < 0 → x^2 < 0.903^2)
    (hp : 0 ≤ x → x^2 < 0.87^2) : 0.097 < 1+x ∧ 1+x < 1.87 := by
  rcases lt_or_ge x 0 with h | h
  · exact ⟨by nlinarith only [h,hn h],by linarith only [h]⟩
  · exact ⟨by linarith only [h],by nlinarith only [h,hp h]⟩
end
end Q733.GramCubic
