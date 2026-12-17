import CQC.Tradeoff

/-! The two-entry estimate for a Jordan product and its sum over a
whole basis. These arguments allow endpoints and zero rows.
The final bounds use numerical hypotheses supplied by the entropy
and covariance certificates in the paper. -/

noncomputable section
namespace CQC.Jordan
open Finset
open scoped ComplexConjugate

private theorem mixed_square {a b c d v w : ℝ} (ha : a^2 = 1+v)
    (hb : b^2 = 1-v) (hc : c^2 = 1+w) (hd : d^2 = 1-w) :
    (a*d+b*c)^2 + (v+w)^2 + (a*b-c*d)^2 = 4 := by
  calc
    _ = a^2*d^2+b^2*c^2+(v+w)^2+a^2*b^2+c^2*d^2 := by ring
    _ = _ := by rw [ha,hb,hc,hd]; ring

theorem mixed {a b c d v w : ℝ} (ha : a^2 = 1+v)
    (hb : b^2 = 1-v) (hc : c^2 = 1+w) (hd : d^2 = 1-w) :
    ((v+w)/2)^2 ≤ 2-(a*d+b*c) := by
  linarith only [mixed_square ha hb hc hd, sq_nonneg (a*d+b*c-2), sq_nonneg (a*b-c*d)]

private theorem entry (a b : ℝ) (x y : ℂ) :
    ‖(a:ℂ)*x-(b:ℂ)*conj y‖^2 =
      a^2*‖x‖^2+b^2*‖y‖^2-2*a*b*(x*y).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem paired (x y : ℂ) : 2*(x*y).re ≤ ‖x‖^2+‖y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply,Complex.mul_re]
  linarith only [sq_nonneg (x.re-y.re), sq_nonneg (x.im+y.im)]

theorem pair {a b c d v w : ℝ} (ha : a^2 = 1+v)
    (hb : b^2 = 1-v) (hc : c^2 = 1+w) (hd : d^2 = 1-w)
    (hm : 0 ≤ a*d+b*c) (x y : ℂ) :
    ((v+w)/2)^2*‖x‖^2+((w+v)/2)^2*‖y‖^2 ≤
    ‖(a:ℂ)*x-(d:ℂ)*conj y‖^2+‖(c:ℂ)*y-(b:ℂ)*conj x‖^2 := by
  rw [entry,entry,ha,hb,hc,hd,mul_comm y x]
  linarith only [mul_le_mul_of_nonneg_left (paired x y) hm,
    mul_le_mul_of_nonneg_right (mixed ha hb hc hd)
      (add_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖))]

variable {ι : Type*} [Fintype ι]

theorem product_estimate (v : ι → ℝ) (hv : ∀ i, -1 ≤ v i ∧ v i ≤ 1)
    (L : ι → ι → ℂ) :
    (∑ i, ∑ j, ((v i+v j)/2)^2*‖L i j‖^2) ≤
       ∑ i, ∑ j, ‖(Real.sqrt (1+v i):ℂ)*L i j-
          (Real.sqrt (1-v j):ℂ)*conj (L j i)‖^2 := by
  let f (i j : ι) := ((v i+v j)/2)^2*‖L i j‖^2
  let g (i j : ι) := ‖(Real.sqrt (1+v i):ℂ)*L i j-
                 (Real.sqrt (1-v j):ℂ)*conj (L j i)‖^2
  have h (i j : ι) : f i j+f j i ≤ g i j+g j i := by
    exact pair (Real.sq_sqrt (show 0 ≤ 1+v i by linarith [(hv i).1]))
      (Real.sq_sqrt (sub_nonneg.mpr (hv i).2))
      (Real.sq_sqrt (show 0 ≤ 1+v j by linarith [(hv j).1]))
      (Real.sq_sqrt (sub_nonneg.mpr (hv j).2))
      (by positivity) (L i j) (L j i)
  have t : (∑ i, ∑ j, (f i j+f j i)) ≤ ∑ i, ∑ j, (g i j+g j i) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
  simp only [sum_add_distrib] at t
  have r (a : ι → ι → ℝ) : (∑ i, ∑ j, a j i) = ∑ i, ∑ j, a i j := sum_comm
  rw [r f,r g] at t
  change (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, g i j
  linarith only [t]

/-- The triangle bound on norms and the three comparisons in nats
give the numerical factor in the Jordan argument. -/
theorem norm_budget {p q u v s e C : ℝ}
    (hp : 0 ≤ p) (ht : p ≤ q+u+v+s)
    (hq : q^2 ≤ 6*(C-e))
    (hl : (2-Real.sqrt 2)*(u^2+v^2) ≤ 2*e) (hs : 2*s^2 ≤ 3*e) :
    p^2 ≤ 104/5*C := by
  have he : 0 ≤ e := by linarith only [hs,sq_nonneg s]
  have hm : 7/12 ≤ 2-Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hh : (u+v)^2 ≤ (131/50)^2*e := by
    linarith only [hl,he,mul_le_mul_of_nonneg_right hm
      (add_nonneg (sq_nonneg u) (sq_nonneg v)), sq_nonneg (u-v)]
  have hk : s^2 ≤ (49/40)^2*e := by linarith
  have hsum : (u+v+s)^2 ≤ (131/50+49/40)^2*e := by
    linarith only [hh,hk,sq_nonneg (49/40*(u+v)-131/50*s)]
  have hlast : (u+v+s)^2 ≤ (74/5)*e := by linarith only [hsum,he]
  have h2 : p^2 ≤ (q+(u+v+s))^2 :=
    pow_le_pow_left₀ hp (by linarith) 2
  linarith only [h2,hq,hlast,sq_nonneg (74/5*q-6*(u+v+s))]

theorem results {x y z j k m n u v C p : ℝ}
    (hC : 0 ≤ C) (h1 : x^2+z^2 ≤ 1) (hy : y^2 ≤ 2*C)
    (hj : j ≤ 3*C) (hk : k ≤ 3*C)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hP : p ≤ 104/5*C)
    (ha : x^2*z^2 ≤ p+7/5*(z^2*j+x^2*k)) (hb : m*n/9 ≤ p+v*j+u*k) :
    max (x^2*z^2/25) (max (m*n/243) (y^2/2)) ≤ C := by
  have hT : z^2*j+x^2*k ≤ 3*C := by
    linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg z),
      mul_le_mul_of_nonneg_left hk (sq_nonneg x),
      mul_le_mul_of_nonneg_right h1 hC]
  have hV : v*j+u*k ≤ 6*C := by
    linarith only [mul_le_mul_of_nonneg_left hj hv.1, mul_le_mul_of_nonneg_left hk hu.1,
      mul_le_mul_of_nonneg_right hv.2 hC, mul_le_mul_of_nonneg_right hu.2 hC]
  exact max_le (by linarith only [hT,hP,ha])
    (max_le (by linarith only [hC,hV,hP,hb]) (by linarith only [hy]))

end CQC.Jordan
