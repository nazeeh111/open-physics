import CQC.EdgeParameters

/-! Exact scalar bookkeeping of the skew and mixed terms in both measurement orders. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

variable {x z : ℝ}

theorem Biased.substitute (p : Biased x z) :
    1+c*x*h (z^2)*trialJ x z = gain x z ∧
    -price x z-c*x*z*h (z^2) = -scale x z*orient x ∧
    c*trialJ x z/6 = -(lam*gain x z*orient x)/2 ∧
    -(c*trialJ x z*z/3) = lam*gain x z*z*orient x := by
  have h1 := p.radial.1
  have hp : 0 < 1+3*lam*|x| *h (z^2) := by
    have h : 0 < h (z^2) := by linarith
    unfold lam;positivity
  have he : (1+3*lam*|x| *h (z^2))*gain x z = 1 := by
    rw [gain,mul_div_cancel₀ _ hp.ne']
  have hs : |x| *orient x = x := by
    rw [← (orient_id x).1,mul_comm (orient x) x,mul_assoc,← sq,(orient_id x).2,mul_one]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← (orient_id x).1] at he
    unfold trialJ c
    linarith only [he]
  · rw [scale,price]
    linarith only [congrArg (fun w => w*z*(coef (x^2) (z^2)+c*h (z^2))) hs]
  · unfold trialJ c;ring
  unfold trialJ c;ring

theorem Biased.net (p : Biased x z) :
    6/1000*(gain x z)^2 ≤ 1-c*(trialJ x z)^2/3 - 1114/1000*(gain x z)^2 -
      107/500 * ((gain x z)^2/40) := by
  obtain ⟨ma,mb⟩ := p.gain_range
  have e := pow_le_pow_left₀ (show 0 ≤ gain x z by linarith) mb 2
  simp only [trialJ,div_pow,mul_pow,(orient_id x).2,mul_one,lam,c]
  linarith only [e]

theorem Biased.terminal (p : Biased x z) {a b G : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 6/1000*(gain x z)^2*a + (price x z)^2*b ≤ 2*(1+(gain x z)^2/40)*G) :
    (a+z^2*b)/500 ≤ G := by
  obtain ⟨ma,mb⟩ := p.gain_range
  have ml := pow_le_pow_left₀ (by norm_num) ma 2
  have mu := pow_le_pow_left₀ (show 0 ≤ gain x z by linarith) mb 2
  have h1 : 2*(1+(gain x z)^2/40) ≤ 500*(6/1000)*(gain x z)^2 := by
    linarith only [ml]
  have h2 : 2*(1+(gain x z)^2/40)*z^2 ≤ 500*(price x z)^2 := by
    linarith only [mul_le_mul_of_nonneg_right mu (sq_nonneg z),p.squares.1,sq_nonneg z]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1+(gain x z)^2/40) by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right h1 ha,mul_le_mul_of_nonneg_right h2 hb]

/-- Here a is the conditional-mean variance of the smaller bias, b that
of the larger one. The two mixed traces cancel for either sign. -/
theorem Biased.pay (p : Biased x z) {a b G gamma skew traceSq cross : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ skew) (ht : traceSq ≤ (1+32/1000)^2)
    (htest : (1-c*(trialJ x z)^2/3)*a + 38*(price x z)^2*b -
       (c*trialJ x z*z/3)*cross - gamma ≤ 2*G)
    (hcheap : 2/3*skew - 107/500*a ≤ 2*G)
    (hoperator : gamma ≤ 1114/1000*(gain x z)^2*a + 30*(scale x z)^2*b +
      lam*gain x z*z*orient x*cross + 15/1000*(gain x z)^2*traceSq*skew) :
    (a+z^2*b)/500 ≤ G := by
  have h1 := mul_le_mul_of_nonneg_right p.net ha
  have h2 := mul_le_mul_of_nonneg_right p.squares.2 hb
  have h3 := mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg (gain x z)) hs)
  have h4 := mul_le_mul_of_nonneg_left hcheap (sq_nonneg (gain x z))
  rw [← p.substitute.2.2.2] at hoperator
  apply p.terminal ha hb
  linarith only [htest,hoperator,h1,h2,h3,h4,
    mul_nonneg (sq_nonneg (gain x z)) hs,mul_nonneg (sq_nonneg (price x z)) hb]

end CQC.Cover.Edge
