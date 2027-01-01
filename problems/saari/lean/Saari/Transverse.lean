import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two bounded observables for a transverse collinear instant

This proves the scalar implication from the imaginary-time identities.
The geometric construction of ordered gaps and their continuation are
separate steps in the paper. In particular, the hypotheses include two
specified bounded differences but neither target estimate.
-/

noncomputable section
namespace Saari.Transverse
open Set

/-- A derivative bounded below on the line has nonpositive lower bound
when the function is bounded above. -/
theorem drift {f g : ℝ → ℝ} {d : ℝ}
    (hb : BddAbove (range f)) (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, d ≤ g t) : d ≤ 0 := by
  by_contra! h
  obtain ⟨b,hb⟩ := hb
  have h₀ : f 0 ≤ b := hb (mem_range_self 0)
  let x := (b - f 0 + 1)/d
  have hx : 0 < x := div_pos (by linarith) h
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope f g hx hc.continuousOn
    (fun t _ => hd t)
  rw [sub_zero] at ht
  have h1 : d*x ≤ f x - f 0 := (le_div_iff₀ hx).mp ((hg t).trans ht.le)
  have h2 : d*x = b - f 0 + 1 := by
    unfold x
    field_simp
  have h3 : f x ≤ b := hb (mem_range_self x)
  linarith

/-- The rational factor after bounding x/sinh(x) below by 1/cosh(x)
for the two rapidity differences in an ordered triple. -/
theorem triple_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 1) :
    28 ≤ 2*(1/b^3-1)/(1+a^2-b^2)+2*(1/a^3-1)/(1+b^2-a^2) := by
  let s := a+b
  let h := a-b
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s ≤ 1 := hab
  have hh : 0 ≤ s^2-h^2 := by
    unfold s h
    nlinarith [mul_pos ha hb]
  have hd : 0 ≤ 1-s^2 := by nlinarith
  have hc : 0 ≤ 2*s^2-h^2 := by nlinarith
  have he : 0 ≤ (s^3+3*s*h^2)*(1-s^2) +
      (s^2-h^2)*(s^3*(1-s)+s*h^2+h^2*(2*s^2-h^2)) := by
    have : 0 ≤ 1-s := by linarith
    positivity
  have e : 16*a^3*b^3 ≤ a^3*(1+b^2-a^2)+b^3*(1+a^2-b^2) := by
    unfold s h at he
    linear_combination he / 4
  have hd1 : 0 < 1+a^2-b^2 := by nlinarith [sq_nonneg a]
  have hd2 : 0 < 1+b^2-a^2 := by nlinarith [sq_nonneg b]
  have extra : 0 ≤ 28*a^3*b^3*(a^2-b^2)^2 := by positivity
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [e, extra]

/-- Four positive factors with product at least the fourth power of r. -/
theorem four_terms {a b c d r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (hp : r^4 ≤ a*b*c*d) : r ≤ (a+b+c+d)/4 := by
  have hab : 4*(a*b) ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have hcd : 4*(c*d) ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have hp' : (4*r^2)^2 ≤ ((a+b)*(c+d))^2 := by
    have h := mul_le_mul hab hcd (by positivity) (by positivity)
    nlinarith only [h,hp]
  have e : 4*r^2 ≤ (a+b)*(c+d) :=
    le_of_sq_le_sq hp' (by positivity)
  have e' : (4*r)^2 ≤ (a+b+c+d)^2 := by
    nlinarith only [e,sq_nonneg ((a+b)-(c+d))]
  linarith [le_of_sq_le_sq e' (by positivity)]

/-- The projections Z and W are positive. Here p = Z', q = -W',
r = Z'' and s = W''. The comparison is the weighted gap estimate. -/
structure Projection (u E : ℝ) where
  Z : ℝ → ℝ
  W : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  r : ℝ → ℝ
  s : ℝ → ℝ
  Zp : ∀ t, HasDerivAt Z (p t) t
  Wq : ∀ t, HasDerivAt W (-q t) t
  pr : ∀ t, HasDerivAt p (r t) t
  qs : ∀ t, HasDerivAt q (-s t) t
  pos : ∀ t, 0 < Z t ∧ 0 < W t ∧ 0 < p t ∧ 0 < q t ∧ 0 < r t ∧ 0 < s t
  estimate : ∀ t, (u/E)^4 ≤ (r t*s t)/(Z t*W t)

variable {u C B L E : ℝ}

def Projection.logRatio (A : Projection u E) (t : ℝ) : ℝ :=
  (Real.log (A.Z t) + Real.log (A.p t) - Real.log (A.W t) - Real.log (A.q t))/4

def Projection.rate (A : Projection u E) (t : ℝ) : ℝ :=
  (A.p t/A.Z t + A.r t/A.p t + A.q t/A.W t + A.s t/A.q t)/4

theorem Projection.logDeriv (A : Projection u E) (t : ℝ) :
    HasDerivAt A.logRatio (A.rate t) t := by
  obtain ⟨hz,hw,hp,hq,-,-⟩ := A.pos t
  have h := (((((A.Zp t).log hz.ne').add ((A.pr t).log hp.ne')).sub
    ((A.Wq t).log hw.ne')).sub ((A.qs t).log hq.ne')).div_const (4:ℝ)
  simpa only [Projection.logRatio, Projection.rate, neg_div, sub_neg_eq_add] using h

theorem Projection.rate_lower (A : Projection u E) (t : ℝ) : u/E ≤ A.rate t := by
  obtain ⟨hz,hw,hp,hq,hr,hs⟩ := A.pos t
  unfold rate
  apply four_terms (by positivity) (by positivity) (by positivity) (by positivity)
  apply (A.estimate t).trans
  apply le_of_eq
  field_simp
  ring

/-- K is the sum of squared length rates, V the variance of the rapidities,
R the mixed term and F the nonnegative contribution of the triples. -/
structure Data (u C B L E : ℝ) where
  A : Projection u E
  H : ℝ → ℝ
  θ : ℝ → ℝ
  K : ℝ → ℝ
  V : ℝ → ℝ
  R : ℝ → ℝ
  F : ℝ → ℝ
  k0 : ∀ t, 0 ≤ K t
  v0 : ∀ t, 0 ≤ V t
  vb : ∀ t, V t ≤ B
  mixed : ∀ t, R t ^ 2 ≤ K t * V t
  force : ∀ t, L * V t ≤ F t
  thetaDeriv : ∀ t, HasDerivAt θ (C + 2*R t) t
  hDeriv : ∀ t, HasDerivAt H (u-C^2+K t+F t-2*C*R t) t
  boundedH : BddAbove (range H)
  boundedX : BddAbove (range (fun t => A.logRatio t-θ t))

theorem Data.young (g : Data u C B L E) (t x : ℝ) :
    2*x*g.R t ≤ g.K t + x^2*g.V t := by
  have hm := mul_le_mul_of_nonneg_left (g.mixed t) (sq_nonneg x)
  have hs : (2*x*g.R t)^2 ≤ (g.K t+x^2*g.V t)^2 := by
    nlinarith only [hm, sq_nonneg (g.K t-x^2*g.V t)]
  have hk := g.k0 t
  have hv := g.v0 t
  exact le_of_sq_le_sq hs (by positivity)

theorem angular (g : Data u C B L E) :
    u-C^2 ≤ max 0 (C^2-L)*B := by
  have h : u-C^2-max 0 (C^2-L)*B ≤ 0 := by
    apply drift g.boundedH g.hDeriv
    intro t
    have h₁ := mul_le_mul_of_nonneg_left (g.vb t) (le_max_left 0 (C^2-L))
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right 0 (C^2-L)) (g.v0 t)
    linarith only [h₁,h₂,g.force t,g.young t C]
  exact sub_nonpos.mp h

theorem angular_nonrigid (g : Data u C B L E) (hb : 0 ≤ B) (hd : C^2 < u) :
    (u+L*B)/(1+B) ≤ C^2 := by
  have h := angular g
  have hl : L < C^2 := by
    by_contra! h'
    rw [max_eq_left (sub_nonpos.mpr h'), zero_mul] at h
    linarith
  rw [max_eq_right (sub_nonneg.mpr hl.le)] at h
  apply (div_le_iff₀ (by positivity : 0 < 1+B)).mpr
  linarith

theorem angular_ratio (g : Data u C B L E) (hb : 0 ≤ B) (hl : 0 ≤ L) :
    u/(1+B) ≤ C^2 := by
  have h := angular g
  have hm : max 0 (C^2-L) ≤ C^2 := max_le (sq_nonneg _) (by linarith)
  apply (div_le_iff₀ (by positivity : 0 < 1+B)).mpr
  linarith [mul_le_mul_of_nonneg_right hm hb]

/-- Clear C in the second bounded observable before differentiating. -/
theorem joint (g : Data u C B L E) (hc : 0 ≤ C) :
    C*(u/E) + (u-C^2) ≤ C^2 + max 0 (4*C^2-L)*B := by
  let f := fun t => C*(g.A.logRatio t-g.θ t)+g.H t
  let df := fun t => C*(g.A.rate t-(C+2*g.R t))+
      (u-C^2+g.K t+g.F t-2*C*g.R t)
  have hf : BddAbove (range f) := by
    obtain ⟨x,hx⟩ := g.boundedX
    obtain ⟨y,hy⟩ := g.boundedH
    refine ⟨C*x+y, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (hx (mem_range_self t)) hc)
      (hy (mem_range_self t))
  have hd : ∀ t, HasDerivAt f (df t) t := fun t =>
    ((((g.A.logDeriv t).sub (g.thetaDeriv t)).const_mul C).add (g.hDeriv t))
  apply sub_nonpos.mp
  apply drift hf hd
  intro t
  have hr := mul_le_mul_of_nonneg_left (g.A.rate_lower t) hc
  have h₁ := mul_le_mul_of_nonneg_left (g.vb t) (le_max_left 0 (4*C^2-L))
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right 0 (4*C^2-L)) (g.v0 t)
  unfold df
  linarith only [h₁,h₂,hr,g.young t (2*C),g.force t]

theorem potential (g : Data u C B L E) (hu : 0 < u) (hc : 0 ≤ C)
    (hb : 0 ≤ B) (hl : 0 ≤ L) (he : 0 < E) (hd : C^2 ≤ u) :
    u ≤ E^2*(1+4*B)^2 := by
  have h := joint g hc
  have hc' : 0 < C := by
    by_contra! hz
    have hz' := hc.antisymm hz
    have h₁ := angular_ratio g hb hl
    rw [← hz',zero_pow (by decide : 2 ≠ 0)] at h₁
    exact (not_lt_of_ge h₁) (div_pos hu (by positivity))
  have hm : max 0 (4*C^2-L) ≤ 4*C^2 :=
    max_le (by positivity) (by linarith)
  have hce : u/E ≤ C*(1+4*B) := by
    apply le_of_mul_le_mul_left _ hc'
    linarith only [h,hd,mul_le_mul_of_nonneg_right hm hb]
  have hu' : u ≤ C*(1+4*B)*E := (div_le_iff₀ he).mp hce
  have hs := pow_le_pow_left₀ hu.le hu' 2
  have hr := mul_le_mul_of_nonneg_right hd (sq_nonneg ((1+4*B)*E))
  apply le_of_mul_le_mul_left _ hu
  linarith only [hs,hr]

/-- A rotating binary gives the exponential projections. Their constant
scale is arbitrary, so take it equal to one on each side. -/
def binaryProjection (c : ℝ) (hc : 0 < c) : Projection (c^2) c where
  Z t := Real.exp (c*t)
  W t := Real.exp (-c*t)
  p t := c * Real.exp (c*t)
  q t := c * Real.exp (-c*t)
  r t := c^2 * Real.exp (c*t)
  s t := c^2 * Real.exp (-c*t)
  Zp t := by
    simpa [mul_comm] using (((hasDerivAt_id' t).const_mul c).exp)
  Wq t := by
    simpa [mul_comm] using (((hasDerivAt_id' t).const_mul (-c)).exp)
  pr t := by
    convert ((((hasDerivAt_id' t).const_mul c).exp).const_mul c) using 1
    ring
  qs t := by
    convert ((((hasDerivAt_id' t).const_mul (-c)).exp).const_mul c) using 1
    ring
  pos t := by
    exact ⟨by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity⟩
  estimate t := by
    have hp := Real.exp_pos (c*t)
    have hq := Real.exp_pos (-c*t)
    apply le_of_eq
    field_simp
    ring

theorem binary_log (c : ℝ) (hc : 0 < c) (t : ℝ) :
    (binaryProjection c hc).logRatio t = c*t := by
  simp only [Projection.logRatio, binaryProjection,
    Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

def binaryData (c L : ℝ) (hc : 0 < c) : Data (c^2) c 0 L c where
  A := binaryProjection c hc
  H _ := 0
  θ t := c*t
  K _ := 0
  V _ := 0
  R _ := 0
  F _ := 0
  k0 _ := le_rfl
  v0 _ := le_rfl
  vb _ := le_rfl
  mixed _ := by simp
  force _ := by simp
  thetaDeriv t := by simpa using (hasDerivAt_id' t).const_mul c
  hDeriv t := by simpa using (hasDerivAt_const t (0 : ℝ))
  boundedH := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, rfl⟩
    exact le_rfl
  boundedX := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    show (binaryProjection c hc).logRatio t - c*t ≤ 0
    exact sub_nonpos.mpr (binary_log c hc t).le

/-- Sharpness at B = 0. Replacing the potential estimate by a strict
inequality would contradict this family of data. -/
theorem binary_sharp (c L : ℝ) (hc : 0 < c) :
    ∃ u C B E : ℝ, Nonempty (Data u C B L E) ∧
      0 < u ∧ 0 ≤ C ∧ 0 ≤ B ∧ 0 < E ∧ C^2 = u ∧
      u/(1+B) = C^2 ∧ u = E^2*(1+4*B)^2 := by
  exact ⟨c^2,c,0,c,⟨binaryData c L hc⟩,by positivity,hc.le,le_rfl,hc,rfl,
    by simp,by simp⟩

end Saari.Transverse
