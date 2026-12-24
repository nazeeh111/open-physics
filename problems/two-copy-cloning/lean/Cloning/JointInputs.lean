import Cloning.Pinching
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-!
# Incompatible pairs in the four-setting test

Scalar steps for the case of rank two. These also apply to some
higher-dimensional comparisons with one-dimensional local supports.
-/

namespace Cloning.JointInputs
noncomputable section

def r : ℝ := 523/125
def g : ℝ := 500/523

def poly (x : ℝ) : ℝ :=
  210886-1781250*x+4162908*x^2-593750*x^3-1765125*x^4+588375*x^6

def err (x : ℝ) : ℝ :=
  907920323-368522000*x-423630000*x^2+75312000*x^3+150624000*x^4

theorem errorBound {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1) : 115768323 ≤ err x := by
  have h := pow_le_pow_left₀ hx ht 2
  unfold err
  linarith only [ht,h,pow_nonneg hx 3,pow_nonneg hx 4]

theorem squareBound (v : ℝ) :
    0 < 39839879+83971146*v+115768323*v^2 := by
  linarith only [sq_nonneg (2*115768323*v+83971146)]

theorem polynomialPositive {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1) : 0 < poly x := by
  have hi : 4096*poly x = 39839879+83971146*(4*x-1)+err x*(4*x-1)^2 := by
    unfold poly err
    ring
  have hr := mul_le_mul_of_nonneg_right (errorBound hx ht) (sq_nonneg (4*x-1))
  linarith only [hi,hr,squareBound (4*x-1)]

def num (x : ℝ) : ℝ := 3*x+x^3
def den (x : ℝ) : ℝ := 1+3*x^2

theorem den_pos (x : ℝ) : 0 < den x := by unfold den; positivity

theorem parameter {c : ℝ} (h : 0 ≤ c) (k : c ≤ 1) :
    ∃ x : ℝ, x ∈ Set.Icc (0:ℝ) 1 ∧ num x=c*den x := by
  let funX : ℝ → ℝ := fun z => num z-c*den z
  have hc : Continuous funX := by unfold funX num den; fun_prop
  have ht : (0:ℝ) ∈ Set.Icc (funX 0) (funX 1) := by
    constructor <;> dsimp [funX,num,den] <;> linarith
  obtain ⟨x,hx,hh⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ht
  exact ⟨x,hx,sub_eq_zero.mp hh⟩

theorem angle {x c z : ℝ} (hx : x ≤ 1) (hz : 0 ≤ z) (h : z ≤ 1)
    (he : num x=c*den x) :
    (1-z^2)^2 ≤ den x * (1-2*c*z+z^2) := by
  have hp : 0 ≤ 3-2*x*z-z^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hz]
  have hq := mul_nonneg (sq_nonneg (z-x)) hp
  unfold num den at *
  linear_combination hq - 2*z*he

theorem loss {p q c z : ℝ} (hp : 0 < p) (he : q = p*z^2)
    (hc : (c-p*z)^2=(1-p)*(1-q)) :
    p*(1-2*c*z+z^2)=1-c^2 ∧ (p-q)^2/p=p*(1-z^2)^2 := by
  constructor
  · linear_combination hc + (p-1)*he
  · rw [he]
    field_simp
    ring

theorem boundLoss {x p q c z : ℝ} (hp : 0 < p) (he : q=p*z^2)
    (hc : (c-p*z)^2=(1-p)*(1-q)) (hz : 0 ≤ z) (h : z ≤ 1)
    (hx : x ≤ 1) (ht : num x=c*den x) :
    den x*((p-q)^2/p) ≤ (1-x^2)^3 := by
  obtain ⟨a,b⟩ := loss hp he hc
  rw [b]
  have hi := mul_le_mul_of_nonneg_left (angle hx hz h ht) (mul_pos (den_pos x) hp).le
  have hb : (den x)^2*(1-c^2)=(1-x^2)^3 := by
    unfold num den at *
    linear_combination (3*x+x^3+c*(1+3*x^2))*ht
  linear_combination hi + (den x)^2*a + hb

theorem boundMean {x c t : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1)
    (he : num x=c*den x) (ha : t^2=(1+c)/2) :
    (1-x^2)^3 + den x*(g*(1+t)^2) < den x*r := by
  have h₀ : 2*den x*t^2=(1+x)^3 := by
    unfold den num at *
    linear_combination (2*(1+3*x^2))*ha - he
  have h₁ : 2*t ≤ 9/10+10/9*t^2 := by
    linarith only [sq_nonneg (10*t-9)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (den_pos x).le
  have h₃ := polynomialPositive hx ht
  unfold poly at h₃
  unfold r g den at *
  linear_combination 1/588375*h₃ + 500/523*h₂ + (500/523)*(19/18)*h₀

theorem comparison {p q z c t : ℝ} (hp : 0 < p) (he : q = p*z^2)
    (hc : (c-p*z)^2=(1-p)*(1-q)) (hz : 0 ≤ z) (h : z ≤ 1)
    (hl : 0 ≤ c) (hu : c ≤ 1) (ht : t^2=(1+c)/2) :
    (p-q)^2/p+g*(1+t)^2 < r := by
  obtain ⟨x,⟨ha,hb⟩,ht'⟩ := parameter hl hu
  have h₀ := boundLoss hp he hc hz h hb ht'
  have h₁ := boundMean ha hb ht' ht
  apply lt_of_mul_lt_mul_left _ (den_pos x).le
  rw [mul_add]
  exact lt_of_le_of_lt (add_le_add_right h₀ _) h₁

theorem productFactor {m n w p q : ℝ} (hp : 0 < p)
    (hm : m ≤ 1) (ha : p=m*w) (hb : q=n*w) : (m-n)^2*w ≤ (p-q)^2/p := by
  have h : (m-n)^2*w = m*((p-q)^2/p) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff hp.ne').mpr
    rw [ha,hb]
    ring
  rw [h]
  exact mul_le_of_le_one_left (by positivity) hm

theorem scalarMass {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ 1 - 3*u*v + u^2*v + u*v^2 := by
  let w := Real.sqrt (u*v)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have he : w^2=u*v := Real.sq_sqrt (mul_nonneg hu hv)
  have hk : 2*w ≤ u+v := by
    apply Pinching.square_cut (by positivity)
    linarith only [he, sq_nonneg (u-v)]
  have ha := mul_nonneg (sq_nonneg (1-w)) (show 0 ≤ 1+2*w by positivity)
  have hb := mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hk)
  linear_combination ha + hb + (u+v-3)*he

theorem integratedMass {I : Type*} [Fintype I] (u v z : I → ℝ)
    (hl : ∀ i, 0 ≤ u i) (hr : ∀ i, 0 ≤ v i)
    (ha : ∑ i, (u i)^2*v i*(z i)^2 ≤ ∑ i, u i*v i*(z i)^2)
    (hb : ∑ i, u i*(v i)^2*(z i)^2 ≤ ∑ i, u i*v i*(z i)^2) :
    ∑ i, u i*v i*(z i)^2 ≤ ∑ i, (z i)^2 := by
  have hf : 0 ≤ ∑ i, ((z i)^2-3*(u i*v i*(z i)^2)
      +(u i)^2*v i*(z i)^2+u i*(v i)^2*(z i)^2) := by
    apply Finset.sum_nonneg
    intro i _
    have hm := mul_nonneg (scalarMass (hl i) (hr i)) (sq_nonneg (z i))
    linear_combination hm
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hf
  linarith only [ha,hb,hf]

theorem rectangle {a b c d e f : ℝ}
    (h : a=b+c) (h' : a=d+e) (k : f=b+d) (k' : f=c+e) :
    a=f ∧ b=e ∧ c=d := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem vanishing {I : Type*} [Fintype I] (d f z : I → ℝ) {A B R score : ℝ}
    (ha : ∑ i, (d i*z i)^2 ≤ r-4*g*A)
    (hb : ∑ i, (f i*z i)^2 ≤ r-4*g*B)
    (hR : R = 1 + ∑ i, d i*f i*(z i)^2)
    (hs : score ≤ R+2*g*(A+B)) : score ≤ 648/125 := by
  have h : 2 * (∑ i, d i*f i*(z i)^2) ≤
        (∑ i, (d i*z i)^2)+(∑ i, (f i*z i)^2) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith only [sq_nonneg (d i*z i-f i*z i)]
  have hr : r=523/125 := rfl
  linarith only [hs,ha,hb,hR,h,hr]

section Example

def cosine (a : ℝ) : ℝ := (1-a^2)/(1+a^2)
def sine (a : ℝ) : ℝ := 2*a/(1+a^2)
def overlap (a b z : ℝ) : ℝ :=
  1 + 2*z*(cosine a*sine b+cosine b*sine a)^2/(1+z^2)
def meanMass (a b z : ℝ) : ℝ :=
  ((1+cosine a)^2+z^2*(1+cosine b)^2)/(4*(1+z^2))

theorem normalized (a : ℝ) : (cosine a)^2+(sine a)^2=1 := by
  unfold cosine sine
  field_simp
  ring

theorem values :
    overlap (2/45) (18/25) (3/8) = 439061648812393/270657071865193 ∧
    meanMass (2/45) (18/25) (3/8) = 250826995580625/270657071865193 := by
  norm_num [overlap,meanMass,sine,cosine]

theorem lower :
    let s := 16*(5733955:ℝ)/10^7-4
    0 < overlap (2/45) (18/25) (3/8)+16*meanMass (2/45) (18/25) (3/8)/(s-1)-s := by
  dsimp only
  rw [values.1,values.2]
  norm_num

end Example

end
end Cloning.JointInputs
