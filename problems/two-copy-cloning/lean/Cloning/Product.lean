import Cloning.Pinching
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# Product inputs for the four-setting comparison

The scalar parameter, cutoff, contact equations and terminal estimates
are formalized below. The two large linear algebra checks are separate.
-/

namespace Cloning.Product
noncomputable section

def polynomial (x : ℝ) : ℝ := 4*x^2*(2*x^2-1)*(x^2+x-1)-1
def threshold (x : ℝ) : ℝ := 1+4*x*(1+x)*(x^2+x-1)
def profile (g x : ℝ) : ℝ := 1+4*x^2*(1-x^2)+g*(1+x)^2
def bonus (x : ℝ) : ℝ := 4/(threshold x-1)
def critical (x : ℝ) : Prop :=
  87/100 ≤ x ∧ x ≤ 88/100 ∧ polynomial x = 0

theorem existsCritical : ∃ x, critical x := by
  have hc : Continuous polynomial := by unfold polynomial; fun_prop
  obtain ⟨x, ⟨a,b⟩,h⟩ :=
    intermediate_value_Icc (show (87:ℝ)/100 ≤ 88/100 by norm_num)
      hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from
        ⟨by norm_num [polynomial], by norm_num [polynomial]⟩)
  exact ⟨x,a,b,h⟩

theorem polynomialStrict {a b : ℝ} (ha : 87/100 ≤ a) (h : a < b) :
    polynomial a < polynomial b := by
  have h₁ : 0 < 4*a^2 := by nlinarith
  have h₂ : 0 < 2*a^2-1 := by nlinarith
  have h₃ : 0 < a^2+a-1 := by nlinarith
  have hh : a^2 < b^2 := by nlinarith
  unfold polynomial
  apply sub_lt_sub_right
  have h₄ := mul_lt_mul_of_pos_right (show 4*a^2 < 4*b^2 by linarith) h₂
  have h₅ := mul_lt_mul_of_pos_left (show 2*a^2-1 < 2*b^2-1 by linarith)
    (show 0 < 4*b^2 by linarith)
  exact (mul_lt_mul_of_pos_right (h₄.trans h₅) h₃).trans
    (mul_lt_mul_of_pos_left (by linarith)
      ((mul_pos h₁ h₂).trans (h₄.trans h₅)))

theorem uniqueCritical {x y : ℝ} (hx : critical x) (hy : critical y) : x=y := by
  rcases lt_trichotomy x y with h | h | h
  · linarith only [polynomialStrict hx.1 h, hx.2.2, hy.2.2]
  · exact h
  · linarith only [polynomialStrict hy.1 h, hx.2.2, hy.2.2]

theorem parameterBounds {x : ℝ} (hx : critical x) :
    8718759900835545741/10^19 ≤ x ∧ x ≤ 8718759900835545742/10^19 := by
  constructor
  · by_contra! bad
    have h := polynomialStrict hx.1 bad
    have q : polynomial (8718759900835545741/10^19) < 0 := by norm_num [polynomial]
    linarith only [h,q,hx.2.2]
  · by_contra! bad
    have h := polynomialStrict (by norm_num) bad
    have q : 0 < polynomial (8718759900835545742/10^19) := by norm_num [polynomial]
    linarith only [h,q,hx.2.2]

theorem thresholdMono {x y : ℝ} (hx : 87/100 ≤ x) (h : x ≤ y) :
    threshold x ≤ threshold y := by
  have h₁ : 0 < 4*x := by linarith
  have h₂ : 0 < 1+x := by linarith
  have h₃ : 0 < x^2+x-1 := by nlinarith
  have h₄ : 0 < 4*y := by linarith
  have h₅ : 0 < 1+y := by linarith
  unfold threshold
  apply add_le_add_left
  exact mul_le_mul (mul_le_mul (by linarith) (by linarith) h₂.le h₄.le)
    (by nlinarith) h₃.le (mul_pos h₄ h₅).le

theorem scoreBounds {x : ℝ} (hx : critical x) :
    57038075288506/10^14 < (4+threshold x)/16 ∧
    (4+threshold x)/16 < 57038075288507/10^14 := by
  obtain ⟨h₁,h₂⟩ := parameterBounds hx
  have hl := thresholdMono (by norm_num) h₁
  have hu := thresholdMono hx.1 h₂
  constructor
  · have y : 57038075288506/10^14 <
        (4+threshold (8718759900835545741/10^19))/16 := by norm_num [threshold]
    linarith only [hl,y]
  · have y : (4+threshold (8718759900835545742/10^19))/16 <
        57038075288507/10^14 := by norm_num [threshold]
    linarith only [hu,y]

theorem bonusBounds {x : ℝ} (hx : critical x) :
    5126/1000 < threshold x ∧ 0 < bonus x ∧ bonus x < 97/100 := by
  have h : 5126/1000 < threshold x := by linarith only [(scoreBounds hx).1]
  have h₁ : 0 < threshold x-1 := by linarith
  unfold bonus
  exact ⟨h, by positivity, (div_lt_iff₀ h₁).mpr (by linarith)⟩

theorem criticalEquation {x : ℝ} (hx : critical x) :
    bonus x * (1+x) = 4*x*(2*x^2-1) := by
  have h₁ : threshold x-1 ≠ 0 := by linarith only [(bonusBounds hx).1]
  have h := hx.2.2
  unfold polynomial at h
  unfold bonus
  field_simp
  unfold threshold
  linear_combination -4*(1+x)*h

theorem contact {x : ℝ} (hx : critical x) :
    profile (bonus x) x = threshold x ∧
    8*x-16*x^3+2*bonus x*(1+x) = 0 := by
  have h := criticalEquation hx
  constructor
  · unfold profile threshold
    linear_combination (1+x)*h
  · linear_combination 2*h

theorem contactAmplitude {x e d f : ℝ} (h : x^2+e^2=1)
    (hd : 2*d^2=(x-e)^2) (hf : 2*f^2=(x+e)^2) :
    d^2+f^2=1 ∧ f^2-d^2=2*x*e ∧ (1-2*d^2)^2=4*x^2*(1-x^2) := by
  have c : 1-2*d^2 = 2*x*e := by linarith
  exact ⟨by linarith, by linarith, by rw [c]; linear_combination 4*x^2*h⟩

theorem omitted {a b value slope : ℝ} (h : 0 < slope)
    (h₀ : a + b*value = 0) (h₁ : b*slope = 0) : a=0 ∧ b=0 := by
  have hb := (mul_eq_zero.mp h₁).resolve_right h.ne'
  exact ⟨by simpa only [hb,zero_mul,add_zero] using h₀, hb⟩

theorem contactSlope {x e : ℝ} (h : critical x) (he : 0 < e) :
    0 < (2*x^2-1)/(2*e) :=
  div_pos (by nlinarith [h.1]) (by positivity)

theorem labelChoice (x y : ℝ) (hx : x*y=0) (hy : x+y=2) :
    (x=0 ∧ y=2) ∨ (x=2 ∧ y=0) := by
  rcases mul_eq_zero.mp hx with h | h
  · exact Or.inl ⟨h,by linarith⟩
  · exact Or.inr ⟨by linarith,h⟩

theorem absent (w c t : ℝ) (hw : w=0) (ht : 1/2<t)
    (he : 0 = w/2+(t-1/2)*c) : c=0 := by
  have h : (t-1/2)*c=0 := by linarith
  exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr ht).ne'

section Reduction

def meanBound (v w : ℝ) : ℝ := 3/4-v/8+w/8

theorem rough {s g r u z R F : ℝ} (hs : 5126/1000 < s)
    (hg : g < 97/100) (h₀ : 0 ≤ r) (hu₀ : 0 ≤ u)
    (hr : r < 1) (hz : 0 ≤ z)
    (hid : R=2-r-u+r*u-2*z) (h : s ≤ F) (hf : F ≤ R+4*g) :
    1 < R ∧ u < 1 ∧ r < 19/25 ∧ u < 19/25 := by
  have hp : 1 < R := by linarith only [hs,hg,h,hf]
  have hu : u < 1 := by
    by_contra! bad
    linarith only [hp,hid,hz,mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr bad)]
  have hr' : r < 19/25 := by
    linarith only [hz,hid,hs,hg,h,hf,mul_nonneg (sub_nonneg.mpr hr.le) hu₀]
  have hu' : u < 19/25 := by
    linarith only [hz,hid,hs,hg,h,hf,mul_nonneg (sub_nonneg.mpr hu.le) h₀]
  exact ⟨hp,hu,hr',hu'⟩

theorem boundMean {r h : ℝ} (hr : 2/5 ≤ r) (hh : h^2=3*r*(4-r)) :
    meanBound r h < 24/25+(r-2/5)/6 := by
  have ht : h < 52/25+7*(r-2/5)/3 := by
    by_contra! bad
    have hm := pow_le_pow_left₀ (by linarith : 0 ≤ 52/25+7*(r-2/5)/3) bad 2
    linarith only [hh,hm,hr,sq_nonneg (r-2/5)]
  unfold meanBound
  linarith

/-- A chord bound for the square root in the two-dimensional quotient. -/
theorem otherMean {d u h : ℝ} (hd : 0 ≤ d) (hu : d ≤ 3/5)
    (hh : h^2=3*u*(4-u)) :
    2*(97/100)*meanBound u h-d*u ≤ 97/100-2*d+(983/1000+3*d/2) := by
  have he : (97/100:ℝ)^2+2*(97/100)*d+4*d^2 ≤ (983/1000+3*d/2)^2 := by
    linarith only [hd,hu,mul_nonneg hd (sub_nonneg.mpr hu)]
  have hk : ((97/100+4*d)*(2-u)+(97/100)*h)^2 ≤ (4*(983/1000+3*d/2))^2 := by
    linear_combination 16*he + ((97/100+4*d)^2+3*(97/100)^2)/3*hh +
      1/3*sq_nonneg ((97/100+4*d)*h-3*(97/100)*(2-u))
  have hw := Pinching.square_cut (by positivity) hk
  unfold meanBound
  linarith only [hw]

theorem cutoff {s F g r u h k : ℝ}
    (hs : 5126/1000 < s) (hf : s ≤ F) (hg : g ≤ 97/100) (hr : r ≤ 1)
    (hc : h^2=3*r*(4-r)) (hd : k^2=3*u*(4-u))
    (ha : 0 ≤ meanBound r h + meanBound u k)
    (hu : F ≤ 2-r-u+r*u+2*g*(meanBound r h+meanBound u k)) :
    r < 2/5 := by
  by_contra! bad
  have h₁ := boundMean bad hc
  have h₂ := otherMean (sub_nonneg.mpr hr) (by linarith) hd
  have h₃ := mul_le_mul_of_nonneg_right hg ha
  linarith only [h₁,h₂,h₃,hu,hs,hf,bad]

theorem labelCoefficient {u z t g : ℝ} (hu : u < 2/5) (hz : 0 ≤ z)
    (ht : t ≤ 28/100) (hg : 0 ≤ g) (h : g ≤ 97/100) :
    0 < (1-u+2*z)/2-g*t := by
  have h₁ := mul_le_mul_of_nonneg_left ht hg
  linarith

end Reduction

section ArbitraryRank

theorem productAverage {I : Type*} [Fintype I] (c f : I → ℝ) {s : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hn : ∑ i, c i = 1)
    (hf : ∀ i, f i ≤ s) : ∑ i, c i*f i ≤ s := by
  calc
    _ ≤ ∑ i, c i*s :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hc i)
    _ = s := by rw [← Finset.sum_mul, hn, one_mul]

theorem interpolate {r t u c d : ℝ} (hr : r ≤ 2)
    (ht : t ≤ u) (hc : 0 ≤ c) (hd : c ≤ 1)
    (he : d = c*t+(1-c)*r) : d ≤ 2+c*(u-2) := by
  linarith only [he,mul_le_mul_of_nonneg_left ht hc,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hd)]

theorem noncommutingGap {x t e : ℝ} (hx : critical x) (ht : Cloning.Root t)
    (h : t ≤ 2+(threshold x-1)/(t-1)*(threshold x-2)+e) :
    123/1000 < e := by
  obtain ⟨hl,hu⟩ := scoreBounds hx
  have h₀ : 5197/1000 ≤ t := by
    by_contra! bad
    have hq := Cloning.poly_strict (show 5 ≤ t by linarith [ht.lo]) bad
    have hm : Cloning.poly (5197/1000) < 0 := by norm_num [Cloning.poly]
    linarith only [hq, hm, ht.zero]
  have h₁ : 0 < t-1 := by linarith
  have h₂ : 0 < threshold x-2 := by linarith
  have h₃ : (threshold x-1)/(t-1) ≤ (51261/10000-1)/(5197/1000-1) := by
    rw [div_le_iff₀ h₁]
    linarith only [h₀,hu]
  have h₄ := mul_le_mul h₃ (show threshold x-2 ≤ 51261/10000-2 by linarith)
    h₂.le (by norm_num)
  linarith only [h,h₄,h₀]

theorem twiceRoot {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t)
    (hz : z^2 = x*y) : 2*z ≤ t*x+y/t := by
  have hb : 0 ≤ t*x+y/t := by positivity
  apply Pinching.square_cut hb
  have h : t*(y/t) = y := mul_div_cancel₀ y ht.ne'
  have h₁ := congrArg (fun a => x*a) h
  linarith only [sq_nonneg (t*x-y/t),hz,h₁]

def pairUpper (p b c q : ℝ) : ℝ :=
  1 + (179/500*p+q/(179/500)) + (b+c) +
    (500/523)/2 * (2*p+b+c+2 +
      (64/63*p+(p+c)/(64/63))+(64/63*p+(p+b)/(64/63))+
      (11/5*b+(b+q)/(11/5))+(11/5*c+(c+q)/(11/5)))

theorem compatibleBound {p b c q : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ht : p+b+c+q=1) :
    pairUpper p b c q < 648/125 := by
  unfold pairUpper
  linarith only [hp,hb,hc,ht]

theorem compatible {p b c q r z u v j k f : ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (ht : p+b+c+q=1) (hr : r^2=p*q) (hz : z^2=b*c)
    (hu : u^2=p*(p+c)) (hv : v^2=p*(p+b)) (hj : j^2=b*(b+q)) (hk : k^2=c*(c+q))
    (hf : f ≤ 1+2*r+2*z+(500/523)/2*(p+b+1+2*u+2*j+p+c+1+2*v+2*k)) :
    f < 648/125 := by
  apply lt_of_le_of_lt _ (compatibleBound hp hb hc ht)
  have h₁ := twiceRoot hp hq (by norm_num : (0:ℝ)<179/500) hr
  have h₂ := twiceRoot hb hc (by norm_num : (0:ℝ)<1) hz
  have h₃ := twiceRoot hp (add_nonneg hp hc) (by norm_num : (0:ℝ)<64/63) hu
  have h₄ := twiceRoot hp (add_nonneg hp hb) (by norm_num : (0:ℝ)<64/63) hv
  have h₅ := twiceRoot hb (add_nonneg hb hq) (by norm_num : (0:ℝ)<11/5) hj
  have h₆ := twiceRoot hc (add_nonneg hc hq) (by norm_num : (0:ℝ)<11/5) hk
  unfold pairUpper
  linarith only [hf,h₁,h₂,h₃,h₄,h₅,h₆]

def pairedScore (s x z : ℝ) : ℝ :=
  1+4*x^2*(1-x^2) +
    ((4/(s-1))*(1+x)^2 + 2*(2*x^2-1)^2*z +
        ((4/(s-1))*(2-x^2)-(8/(s^2-1))*(1-x^2)/2)*z^2)/(1+z^2)

theorem pairedGain {x : ℝ} (hx : critical x) :
    5147/1000 < pairedScore (257/50) x (1/8) := by
  have h₀ : 87187599/100000000 ≤ x := by linarith only [(parameterBounds hx).1]
  have h₁ : x ≤ 87187600/100000000 := by linarith only [(parameterBounds hx).2]
  have h₂ := pow_le_pow_left₀ (by norm_num) h₀ 2
  have h₄ := pow_le_pow_left₀ (by linarith) h₁ 4
  have hid : pairedScore (257/50) x (1/8) =
      (9189869+7859200*x+16333804*x^2-12455604*x^4)/4130685 := by
    unfold pairedScore
    ring
  rw [hid]
  norm_num at h₂ h₄
  linarith only [h₀,h₂,h₄]

end ArbitraryRank
section Correction

theorem algebraMap {x e : ℝ} (hx : critical x) (he : x^2+e^2=1) :
    (2*x)^6+2*(2*x)^5-6*(2*x)^4-4*(2*x)^3+8*(2*x)^2-8=0 ∧
    (2*e)^2=4-(2*x)^2 := by
  have h := hx.2.2
  unfold polynomial at h
  exact ⟨by linear_combination 8*h,by linear_combination 4*he⟩

theorem inverseError {err : ℝ} (h : err ≤ 1/10^9*(100+err)) :
    err < 5/10^7 := by linarith

theorem entryBound {c r : ℝ} (h : |c-r| < 5/10^7) (h' : |r| < 5/10^7) :
    |c| < 1/10^6 := by
  rw [abs_lt] at *
  constructor <;> linarith

theorem weight {x z u : ℝ} (hx : 0 < x)
    (hw : 4/10^5*x < z)
    (hd : |u| ≤ 1498/10^10*x) : 3985/10^8*x < z+u := by
  have hi := (abs_le.mp hd).1
  linarith

end Correction

end
end Cloning.Product
