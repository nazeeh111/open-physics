import CQC.Marginal

/-!
Section 4 for actual finite tables. The two tables use the same
tangent coefficients in opposite order. The inputs are the scalar
tangent bound, the two variance estimates and the third moment bounds.
-/

noncomputable section
namespace CQC.MarginalTable
open Finset Marginal

def plane (b c P S : ℝ) : ℝ := 1 - b*P - c*S

structure Law (ι : Type*) [Fintype ι] (e k p q b c : ℝ) where
  w : ι → ℝ
  P : ι → ℝ
  S : ι → ℝ
  wpos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  meanP : ∑ i, w i * P i = 0
  meanS : ∑ i, w i * S i = 0
  varP : ∑ i, w i * (P i)^2 ≤ (e*p)^2
  varS : ∑ i, w i * (S i)^2 = q^2
  thirdP : -(k*e*p*q^2) ≤ ∑ i, w i * P i * (S i)^2
  thirdS : -(k*q^3) ≤ ∑ i, w i * (S i)^3
  above : ∀ i, 0 < plane b c (P i) (S i)
  support : ∑ i, w i * (((1+P i)*(1+S i))^2 / plane b c (P i) (S i)) ≤ 1

variable {ι : Type*} [Fintype ι] {e k p q b c : ℝ}

theorem covariance (u : Law ι e k p q b c) (he : 0 < e)
    (hp : 0 < p) (hq : 0 < q) :
    -(e*p*q) ≤ ∑ i, u.w i * u.P i * u.S i := by
  have a (i : ι) :
      0 ≤ q^2*(u.w i*u.P i^2) + 2*e*p*q*(u.w i*u.P i*u.S i) +
          (e*p)^2*(u.w i*u.S i^2) := by
    convert mul_nonneg (u.wpos i) (sq_nonneg (q*u.P i+e*p*u.S i)) using 1
    ring
  have t := sum_nonneg (s := univ) (fun i _ => a i)
  simp only [sum_add_distrib, ← mul_sum, u.varS] at t
  apply le_of_mul_le_mul_left _ (show 0 < 2*e*p*q by positivity)
  linarith only [t,mul_le_mul_of_nonneg_left u.varP (sq_nonneg q)]

/-- The pointwise weighted square, expanded before summing. -/
theorem local_square (w P S t : ℝ) (hw : 0 ≤ w) (h : 0 < plane b c P S) :
    2*t*((1+c)*(w*S^2)+(1+b)*(w*P*S)+w*P*S^2) ≤
    w*(((1+P)*(1+S))^2/plane b c P S) - w - (2+b)*(w*P) - (2+c)*(w*S) -
    2*(w*P*S) + t^2*(w*S^2 - b*(w*P*S^2) - c*(w*S^3)) := by
  apply le_of_mul_le_mul_right _ h
  have h₁ := div_mul_cancel₀ (((1+P)*(1+S))^2) h.ne'
  have h₀ := mul_nonneg hw (sq_nonneg ((1+P)*(1+S) - plane b c P S*(1+t*S)))
  unfold plane at h₀ h₁ ⊢
  have h₂ := congrArg (fun v : ℝ => w*v) h₁
  linarith only [h₀,h₂]

def cross (u : Law ι e k p q b c) :=
  (1+c)*q^2+(1+b)*(∑ i, u.w i*u.P i*u.S i)+∑ i, u.w i*u.P i*u.S i^2

theorem quadratics (u : Law ι e k p q b c) (t : ℝ)
    (he : 0 < e) (hp : 0 < p) (hq : 0 < q) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2*t*cross u ≤ 2*e*p*q+t^2*(q^2*(1+k*(b*e*p+c*q))) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    local_square (u.w i) (u.P i) (u.S i) t (u.wpos i) (u.above i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,u.total,u.meanP,u.meanS,u.varS] at h
  have t₁ := mul_le_mul_of_nonneg_left u.thirdP (mul_nonneg (sq_nonneg t) hb)
  have t₂ := mul_le_mul_of_nonneg_left u.thirdS (mul_nonneg (sq_nonneg t) hc)
  unfold cross
  linarith only [h,u.support,covariance u he hp hq,t₁,t₂]

theorem one_orientation (u : Law ι e k p q b c)
    (he : 0 < e) (hk : 0 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (1+c)*q ≤ (1+b)*e*p+k*e*p*q+cross u/q ∧
    (cross u/q)^2 ≤ 2*e*p*q*(1+k*(b*e*p+c*q)) := by
  have a := mul_le_mul_of_nonneg_left (covariance u he hp hq)
    (show 0 ≤ 1+b by positivity)
  constructor
  · apply le_of_mul_le_mul_right _ hq
    conv_rhs => rw [add_mul, div_mul_cancel₀ _ hq.ne']
    unfold cross
    linarith only [a,u.thirdP]
  · let B := q^2*(1+k*(b*e*p+c*q))
    have hB : 0 < B := by unfold B; positivity
    have h := quadratics u (cross u/B) he hp hq hb hc
    change 2*(cross u/B)*cross u ≤ _ + (cross u/B)^2 * B at h
    have v : cross u^2 ≤ 2*e*p*q*B := by
      have h₁ : 2*(cross u/B)*cross u=2*(cross u^2/B) := by ring
      have h₂ : (cross u/B)^2*B=cross u^2/B := by
        field_simp [hB.ne']
        ring
      rw [h₁,h₂] at h
      apply (div_le_iff₀ hB).mp
      linarith only [h]
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hq)).mpr
    unfold B at v
    linarith only [v]

/-- Both arbitrary finite laws exclude the central range of normalized deviations. -/
theorem common {κ : Type*} [Fintype κ] {m : ℝ}
    (a : Admissible e k m) (he : 0 < e) (hp : 0 < p) (hq : 0 < q)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (u : Law ι e k p q b c) (v : Law κ e k q p c b) : m < max p q := by
  have x := one_orientation u he a.kpos hp hq hb hc
  have z := one_orientation v he a.kpos hq hp hc hb
  refine paired a (r:=cross u/q) (s:=cross v/p) (b:=b) (c:=c)
    ⟨hp,hq,hb,hc,x.1,?_,x.2,?_⟩
  · linarith only [z.1]
  · linarith only [z.2]

end CQC.MarginalTable
