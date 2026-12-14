import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Cloning.FaceEstimate
import Cloning.FaceVectors

/-! # Optimal play for a family of positive weights on 01, 10, 11

Alice routes her first qubit. Bob has the first two qubits of the
endpoint and a third qubit. His mixed unitaries decode the two
orthogonal columns computed in Cloning.RouteColumns. -/
namespace Cloning.Game.Triangle
open Matrix
open Circuit (Index Local)
noncomputable section

theorem accepts (a b : ℝ) :
    ∃ A B : X → Mat Local, (∀ x, reversible (A x)) ∧ (∀ x, reversible (B x)) ∧
      event A B (0,1) *ᵥ wave (Rvec b) = wave (Rvec b) ∧
      event A B (1,0) *ᵥ wave (Svec a) = wave (Svec a) ∧
      event A B (1,1) *ᵥ wave (Evec a b) = wave (Evec a b) := by
  obtain ⟨U,v,hu,k⟩ := decode (2*b) 0
  obtain ⟨V,w,hv,l⟩ := decode (2*a) 1
  let A : X → Mat Local := fun x => matrix (if x = (1,0) then turn else Equiv.refl _)
  let B : X → Mat Local := fun x => if x = (0,1) then U else if x = (1,0) then V else 1
  have ha : ∀ x, reversible (A x) := fun _ => reversible_matrix _
  have hb : ∀ x, reversible (B x) := by
    intro x
    simp only [B]
    split_ifs
    · exact hu
    · exact hv
    · exact idle_one
  refine ⟨A,B,ha,hb,?_,?_,?_⟩
  · exact enter A B (0,1) (Rvec b) _ (ha _) (hb _) (postR b U v k)
  · exact enter A B (1,0) (Svec a) _ (ha _) (hb _) (postS a V w l)
  · exact enter A B (1,1) (Evec a b) _ (ha _) (hb _) (postE a b)

variable {a b c : ℝ}

theorem normalization (h : Parameters a b c) :
    ∃ t : ℝ, dot (t • state3 a b) (t • state3 a b) = 1 := by
  have h1 := norm_pos h
  let n := dot (state3 a b) (state3 a b)
  refine ⟨(Real.sqrt n)⁻¹,?_⟩
  rw [dot_sl,dot_sr,← mul_assoc,← sq,inv_pow,Real.sq_sqrt h1.le,inv_mul_cancel₀ h1.ne']

theorem reaches (h : Parameters a b c) :
    ∃ v ∈ channelVectorScores, 1 ≤ threePay a b c v := by
  obtain ⟨A,B,ha,hb,hu,hv,he⟩ := accepts a b
  obtain ⟨t,hn⟩ := normalization h
  let x := t • state3 a b
  let d := pure x
  rw [vectorScores]
  refine ⟨fun y => avg d (event A B y),?_,?_⟩
  · exact ⟨2,2,by decide,by decide,d,A,B,pure_density x hn,ha,hb,rfl⟩
  have f := event_projection ha hb
  have r := lower_weighted (f _) x _ (scale_fix hu t) _ h.ha
  have s := lower_weighted (f _) x _ (scale_fix hv t) _ h.hb
  have e := lower_weighted (f _) x _ (scale_fix he t) _ h.hc
  have g : dot x (t • Rvec b) + dot x (t • Svec a) + dot x (t • Evec a b) = 1 := by
    rw [← dot_r,← dot_r,← smul_add,← smul_add]
    exact hn
  have q : (1+a)*dot (t • Rvec b) (t • Rvec b) +
           (1+b)*dot (t • Svec a) (t • Svec a) +
           (1+c)*dot (t • Evec a b) (t • Evec a b) = 1 := by
    rw [dot_sl,dot_sr,norm_eq h] at hn
    simp only [dot_sl,dot_sr]
    linarith only [hn]
  unfold threePay d
  linarith only [r,s,e,g,q]

theorem faceValue (h : Parameters a b c) :
    IsGreatest (threePay a b c '' channelVectorScores) 1 := by
  obtain ⟨v,hv,l⟩ := reaches h
  refine ⟨⟨v,hv,le_antisymm (threeUpper h hv) l⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact threeUpper h hz

def uniformPay (p : X → ℝ) := (p (0,1) + p (1,0) + p (1,1))/3

theorem uniformValue {u : ℝ} (hu : 1/2 < u) (h : 8*u^3-6*u=1) :
    IsGreatest (uniformPay '' channelVectorScores) ((1+u)/3) := by
  have g (p : X → ℝ) : uniformPay p = ((1+u)/3)*threePay u u u p := by
    unfold uniformPay threePay wt
    have h1 : 1+u ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨⟨v,hv,e⟩,k⟩ := faceValue (Parameters.uniform hu h)
  refine ⟨⟨v,hv,by rw [g,e,mul_one]⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [g]
  exact mul_le_of_le_one_right (by linarith) (k ⟨z,hz,rfl⟩)

/-- The uniform distribution on 01,10,11 has an attained value. -/
theorem uniformFace :
    IsGreatest (uniformPay '' channelVectorScores) ((1+Real.cos (Real.pi/9))/3) := by
  apply uniformValue
  · rw [← Real.cos_pi_div_three]
    have p := Real.pi_pos
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · have z := Real.cos_three_mul (Real.pi/9)
    rw [show 3*(Real.pi/9) = Real.pi/3 by ring,Real.cos_pi_div_three] at z
    linarith only [z]

def weightedPay (u v w : ℝ) (f : X → ℝ) :=
  u*f (0,1) + v*f (1,0) + w*f (1,1)

/-- The determinant equation with all pair comparisons strictly below t
is an exact certificate of the value for positive weights u,v,w. -/
theorem determinantValue {u v w t : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ht : u < t) (iv : v < t) (iw : w < t)
    (hk : u*v/4 < (t-u)*(t-v))
    (h : (t-u)*(t-v)*(t-w) =
      (u*v*(t-w) + u*w*(t-v) + v*w*(t-u))/4 + u*v*w/8) :
    IsGreatest (weightedPay u v w '' channelVectorScores) t := by
  have tp := lt_trans hu ht
  have p : Parameters ((t-u)/u) ((t-v)/v) ((t-w)/w) := by
    refine ⟨div_pos (sub_pos.mpr ht) hu,div_pos (sub_pos.mpr iv) hv,
      div_pos (sub_pos.mpr iw) hw,?_,?_⟩
    · rw [div_mul_div_comm,lt_div_iff₀ (mul_pos hu hv)]
      linarith only [hk]
    · field_simp
      linarith only [congrArg (· * (u*v)) h]
  have f (x : ℝ) (hx : 0 < x) : t * wt ((t-x)/x) = x := by
    rw [wt,show 1+(t-x)/x = t/x by field_simp,inv_div]
    field_simp
  have g (z : X → ℝ) :
      weightedPay u v w z = t * threePay ((t-u)/u) ((t-v)/v) ((t-w)/w) z := by
    rw [weightedPay,threePay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,
      f _ hu,f _ hv,f _ hw]
  obtain ⟨⟨z,hz,e⟩,k⟩ := faceValue p
  refine ⟨⟨z,hz,by rw [g,e,mul_one]⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [g]
  exact mul_le_of_le_one_right tp.le (k ⟨y,hy,rfl⟩)

end
end Cloning.Game.Triangle
