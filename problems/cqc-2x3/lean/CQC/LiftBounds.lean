import CQC.LiftEnds
import Mathlib.Tactic.FieldSimp

/-! Algebra of the reference state, the residual information and the two
spectral projections in the purification estimate. Entropies here use nats. -/
noncomputable section
namespace CQC.Lift

/-- After dividing by twice the next reciprocal odd integer. -/
theorem coefficient {j c c' b b' a r β : ℝ} (hj : 1 ≤ j)
    (hc : c = 1/(2*j+1)) (hc' : c' = 1/(2*j+3))
    (hb : b' = ((j+1)*b+c')/(j+2)) :
    (2*a*(c-r*c')-b+b'-2*c'+2*β*c)/(2*c') =
    a*(1-r)+2*(a+β)/(2*j+1)-(1-β)-((2*j+3)*b-1)/(2*(j+2)) := by
  have hj₁ : 0 < 2*j+1 := by linarith
  have hj₂ : 0 < 2*j+3 := by linarith
  have hj₃ : 0 < j+2 := by linarith
  rw [hb,hc,hc']
  field_simp
  ring

theorem orientation_square {x z y r a k l u v : ℝ}
    (h : x^2 + z^2 + y^2 = r^2) :
    (a*r - x^2*k-z^2*l)^2 - ((a*x-x*u)^2+(a*z-z*v)^2+(a*y)^2) =
    x^2*(2*a*(u-r*k)-u^2+x^2*k^2) +
    z^2*(2*a*(v-r*l)-v^2+z^2*l^2) + 2*(x^2*k)*(z^2*l) := by
  linarith only [congrArg (fun t => a^2*t) h]

theorem weighted_det (a t b g : ℝ) :
    (1-b*t-a+(a-(1-t))*b) *
    (1-(1-b)*t-g*a+(a-(1-t))*g*(1-b)) -
      (a-(1-t))^2*b*g*(1-b) =
    (1-b)*(1-t)*(1-g)*(1-a) -
      b*(1-b)*t*((1+g)*(a-(1-t))-t) := by ring

theorem lower_quadratic (t : ℝ) :
    0 < 8266/100000*t^2-8609/100000*t+2258/100000 := by
  nlinarith only [sq_nonneg (16532*t-8609)]

theorem weighted_pair {I X Z A B D : ℝ}
    (hq : I ≥ X + 79/100 * Z) (hd : D ≥ A + 79/100 * B) :
    I + D ≥ (X+A) + 79/100*(Z+B) := by linarith

theorem residual {x z cost : ℝ}
    (hx : x + 79/100*z ≤ cost) (hz : z + 79/100*x ≤ cost)
    (h : x ≤ 193/100 ∨ z ≤ 193/100) :
    x+z-cost ≤ 41/100 := by
  rcases h with h|h <;> linarith

/-- The square root estimate for the part missed by the reference plane. -/
theorem projection {q d e u v w : ℝ} (hq : d < q)
    (h : u ≤ v+w) (hu : 0 ≤ u)
    (hc : (q-d)*(v+w)^2 ≤ q*e) :
    u^2 ≤ q*e/(q-d) := by
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h 2) (sub_pos.mpr hq).le
  linarith only [hm,hc]

theorem projection_cost {q d e v w s : ℝ} (hd : 0 < d)
    (ht : d ≤ q) (hs : (q-d)*s+v^2 ≤ e) (hc : w^2 ≤ s*d) :
    (q-d)*(v+w)^2 ≤ q*e := by
  have hq := hd.trans_le ht
  have h₁ := mul_le_mul_of_nonneg_left hs (mul_nonneg hq.le hd.le)
  have h₂ := mul_le_mul_of_nonneg_left hc (mul_nonneg hq.le (sub_nonneg.mpr ht))
  apply le_of_mul_le_mul_left _ hd
  linarith only [h₁,h₂,sq_nonneg (d*v-(q-d)*w)]

theorem tail_fraction {q d e δ : ℝ} (hd : 0 < d) (hq : d < q)
    (he : δ ≤ q*e/(q-d)) :
    δ/d-e/d ≤ d/q*(δ/d) := by
  have hp := hd.trans hq
  have hv := (le_div_iff₀ (sub_pos.mpr hq)).mp he
  rw [← sub_div,← mul_div_assoc,div_le_div_iff_of_pos_right hd,div_mul_eq_mul_div]
  exact (le_div_iff₀ hp).mpr (by linarith only [hv])

/-- Add the two estimates on opposite sides of the reference plane. -/
theorem combine {A C B M D hδ hd t₁ t₂ cost δ K f : ℝ}
    (hδ₀ : 0 ≤ δ)
    (hmain : C-A+M ≤ hδ + D + K*(1-δ-f) + δ*(t₁+cost))
    (ht : B ≥ hd + δ*t₁)
    (hw : cost ≤ t₂) :
    hd-hδ-K*(1-δ-f)-δ*t₂-D ≤ A+B-C-M := by
  linarith only [hmain,ht,mul_le_mul_of_nonneg_left hw hδ₀]

theorem tails {d e w b c u v L : ℝ} (hw : 0 ≤ w) (hL : 0 ≤ L)
    (h₁ : d*b ≤ d*L+(d-w)*(2*L)+w*u)
    (h₂ : w*v ≤ e*c) (h₃ : u-v ≤ L) :
    d*b-e*c ≤ 3*d*L := by
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hw,mul_nonneg hw hL]

theorem uniform_entropy {A B C M G hD hE d e b c W L : ℝ}
    (hG : G = A+B-C-M) (hm : 0 ≤ M) (hB : B = hD+d*b)
    (hC : C ≥ hE + A - d*W + e*c)
    (ht : d*b-e*c ≤ 3*d*L) :
    G - (hD-hE) ≤ d*(W+3*L) := by linarith

end CQC.Lift
