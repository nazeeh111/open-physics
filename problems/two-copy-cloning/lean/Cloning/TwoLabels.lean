import Cloning.Cyclic

/-!
# Bounds for transverse pairs

These implications start at the two quadratic-form tests and the
numerical endpoint estimates. The two-projection decomposition and
the integer matrix tests are separate arguments.
-/
namespace Cloning.TwoLabels
noncomputable section
open scoped RealInnerProductSpace

def value (N r G t : ℝ) : ℝ :=
  N - 2*t*r - (2-t-t^2)/4*G

/-- Adding the two lower bounds after averaging over the two arms. -/
theorem twoTests {Q N L R ε : ℝ}
    (large : ε*N ≤ 100000*Q - (L+R)/2)
    (left : ε*N ≤ L) (right : ε*N ≤ R) : 2*ε/100000*N ≤ Q := by
  linarith only [large,left,right]

/-- A rescaled coordinate on a subinterval. -/
theorem arc {p q : ℝ} (h : 0 ≤ p) (k : p ≤ q) :
    0 ≤ q^2-p^2 ∧ 0 ≤ 2*p*q ∧
    (q^2-p^2)^2 + (2*p*q)^2 = (q^2+p^2)^2 := by
  have hq := h.trans k
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ h k 2), by positivity, ?_⟩
  ring

theorem quartic {a b c d e x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hx : 0 ≤ x) :
    0 ≤ a+b*x+c*x^2+d*x^3+e*x^4 := by positivity

theorem chord (N r G a b t : ℝ) :
    (b-a) * (value N r G t + (t-a)*(b-t)*G/4) =
    (b-t)*value N r G a + (t-a)*value N r G b := by
  unfold value
  ring

/-- Interpolate the two exact certificates and the address estimate. -/
theorem interval {N r G t : ℝ} (hn : 0 ≤ N) (hg : G ≤ 2*N)
    (h0 : N/25 ≤ value N r G 0)
    (h1 : 16/1000*N ≤ value N r G (27/100))
    (h2 : 3/2500*N ≤ value N r G (39/100))
    (ht : 0 ≤ t) (hu : t ≤ 39/100) :
    3/2500*N ≤ value N r G t := by
  rcases le_total t (27/100) with h|h
  · have hb : 0 ≤ 27/100-t := sub_nonneg.mpr h
    have loss : t*(27/100-t)*G/4 ≤ (27/100)^2*N/8 := by
      linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg ht hb),
        mul_nonneg (sq_nonneg (t-27/200)) hn]
    have h0' : 16/1000*N ≤ value N r G 0 := by linarith only [h0,hn]
    linarith only [chord N r G 0 (27/100) t,
      mul_le_mul_of_nonneg_left h0' hb, mul_le_mul_of_nonneg_left h1 ht, loss,hn]
  · have ha : 0 ≤ t-27/100 := sub_nonneg.mpr h
    have hb : 0 ≤ 39/100-t := sub_nonneg.mpr hu
    have loss : (t-27/100)*(39/100-t)*G/4 ≤ 6/100*(39/100-t)*N := by
      linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg ha hb),
        mul_nonneg (sq_nonneg (39/100-t)) hn]
    linarith only [chord N r G (27/100) (39/100) t,
      mul_le_mul_of_nonneg_left h1 hb, mul_le_mul_of_nonneg_left h2 ha,loss,
      mul_nonneg hb hn]

/-- Rational threshold transfer without using a derivative. -/
theorem transverse {N r G : ℝ} (hr : 2*r ≤ N) (hg : G ≤ 2*N)
    (cut : N/2500 ≤ N - 2*(250/649)*r - 125000/(649*524)*G) :
    0 ≤ (5191/1000)*N - 4*r - 8/(5191/1000-1)*G := by
  linarith only [hr,hg,cut]

theorem transverseScore {Q B : ℝ} (hb : 0 < B)
    (h : 0 ≤ (4+5191/1000)*B/4 - 4*Q) :
    Q/B ≤ 9191/16000 := by
  rw [div_le_iff₀ hb]
  linarith only [h]

theorem transverseOutside {a b Q : ℝ}
    (h : 3/2500*(a^2+b^2)-151/100*a*b ≤ Q) : -480*b^2 ≤ Q := by
  linarith only [h,sq_nonneg (6*a-3775*b),sq_nonneg b]

theorem alignedOutside {δ b Q : ℝ}
    (h : 3/40000*δ^2-24/5*δ*b ≤ Q) : -76800*b^2 ≤ Q := by
  linarith only [h,sq_nonneg (δ-32000*b)]

theorem weightedGap {M N p q s g e B V w a : ℝ}
    (hm : 0 ≤ M) (hn : 0 ≤ N) (ha : 0 ≤ a) (hb : 0 < B)
    (h₁ : a*(1/q+2*g^2/p) ≤ 3*s/2500) (h₂ : a*(2/p) ≤ e-1)
    (bd : B ≤ (1/q+2*g^2/p)*N + (2/p)*M)
    (cost : (e-1)*M + 3*s*N/2500 ≤ 4*(w*B-V)) :
    a/4 ≤ w-V/B := by
  rw [le_sub_comm,div_le_iff₀ hb]
  linarith only [cost,mul_le_mul_of_nonneg_left bd ha,
    mul_le_mul_of_nonneg_right h₁ hn,mul_le_mul_of_nonneg_right h₂ hm]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cancel (L₀ L₁ R₀ R₁ : E) (h : ⟪L₀,L₁⟫ = 0) (k : ⟪R₀,R₁⟫ = 0) :
    ⟪L₀+R₀,L₁+R₁⟫ = -⟪L₀-R₀,L₁-R₁⟫ := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,h,k]
  ring

theorem crossBound (E₀ E₁ : E) {δ b : ℝ} (hd : ‖E₀‖ ≤ 2*δ) (hb : ‖E₁‖ ≤ 2*b) :
    |⟪E₀,E₁⟫| ≤ 4*δ*b := by
  have h := abs_real_inner_le_norm E₀ E₁
  have hδ : 0 ≤ 2*δ := (norm_nonneg _).trans hd
  linarith only [h,mul_le_mul hd hb (norm_nonneg _) hδ]

end
end
end Cloning.TwoLabels
