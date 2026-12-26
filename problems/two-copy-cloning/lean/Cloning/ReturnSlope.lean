import Cloning.Projection

/-!
# Using the signed equation below the trial value

The numerical data are the two projected lists and five absolute sums
of eigenvector weights. Constructing the identity for the game and
replaying its integer expansion are external to these theorems.
In the signed identity, v here is minus 10^60 times the paper’s v,
since the multiplier here is p - trialValue.
-/

namespace Cloning.ReturnSlope
noncomputable section
open Cloning.Projection

def costs : Five :=
  ⟨0, 0, 3569663249601372784, 20010185625784369920, 4925052638176379168,
    1482790456990484016, 2535645678922324720⟩

def rate : ℝ := (11/250)*10^60

theorem rate_pos : 0 < rate := by norm_num [rate]

theorem rate_limit : rate < slopeCost := by norm_num [rate, slopeCost, slopeLimit]

theorem grouped {a b v : ℝ}
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b = 1/2)
    (hv : |v| ≤ 10^40 * charge costs a b) :
    |v| ≤ rate := by
  have hc := byClasses costs ha hab hm (le_refl (charge costs a b))
  have hp : 10^40 * price costs ≤ rate := by
    norm_num [rate, price, leftPrice, rightPrice, costs, max_def]
  have hx : charge costs a b ≤ price costs := by
    simpa only [show costs.d₀ = 0 from rfl, show costs.d₁ = 0 from rfl,
      zero_mul, zero_add] using hc
  exact hv.trans ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 10^40)).trans hp)

theorem tangent {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : z^2 ≤ a*b/4) :
    z ≤ ((17/15)*a + (15/17)*b)/4 := by
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h)
    (show 0 < z + ((17/15)*a + (15/17)*b)/4 by linarith)
  nlinarith only [hh, hz, sq_nonneg ((17/15)*a - (15/17)*b)]

def chargeT (f : Five) (a b : ℝ) : ℝ :=
  f.aa*a + f.ab*(((17/15)*a + (15/17)*b)/4) + f.ae*(a/4) + f.bb*b + f.bm*(b/2)

def lPrice (f : Five) : ℝ := f.d₀ + f.aa + (f.ae+(17/15)*f.ab)/4
def rPrice (f : Five) : ℝ := f.d₁ + f.bb + f.bm/2 + (15/17)*f.ab/4

def priceT (f : Five) : ℝ :=
  max (7*lPrice f + 9*rPrice f) (8*lPrice f + 8*rPrice f) / 32

theorem tangentPrice (f : Five) {a b r : ℝ}
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b = 1/2)
    (hr : r ≤ chargeT f a b) :
    f.d₀*a + f.d₁*b + r ≤ priceT f := by
  apply le_trans _ (band ha hab hm (lPrice f) (rPrice f))
  unfold lPrice rPrice
  unfold chargeT at hr
  linarith only [hr]

def adjusted (f : Five) : ℝ :=
  (priceT f + trialValue * rate) / (4 * ((10:ℝ)^60 + rate))

theorem belowTrial {p r v h q d : ℝ}
    (hp : p ≤ q) (hv : -h ≤ v)
    (hd : 0 < d+h) (he : p*d ≤ r + (p-q)*v) :
    p / 4 ≤ (r+q*h)/(4*(d+h)) := by
  have ht := mul_nonneg (sub_nonneg.mpr hp)
    (show 0 ≤ v+h by linarith only [hv])
  rw [le_div_iff₀ (by positivity : 0 < (4:ℝ)*(d+h))]
  linarith only [he, ht]

theorem fromSignedIdentity {p a b A Q r v : ℝ} (f : Five)
    (hf : f = derivativeData ∨ f = finiteData)
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b = 1/2)
    (hA : 0 ≤ A) (ht : A ≤ inputLimit)
    (hq : (23013/10000-p)*A ≤ Q)
    (hr : r ≤ charge f a b) (htan : r ≤ chargeT f a b)
    (hv : |v| ≤ 10^40 * charge costs a b)
    (hid : p*10^60 + 4*(10^30*Q) ≤
       f.d₀*a+f.d₁*b+r + (p-trialValue)*v) :
    p/4 ≤ adjusted f := by
  obtain ⟨hl,hu⟩ := abs_le.mp (grouped ha hab hm hv)
  have h := fromIdentity f hf ha hab hm hA ht hq hr (hu.trans rate_limit.le) hid
  have hp : p ≤ trialValue := by unfold trialValue; linarith only [h]
  have pos := rate_pos
  have hb : 0 ≤ 23013/10000-p := by linarith only [h]
  have hq' := (mul_nonneg hb hA).trans hq
  unfold adjusted
  apply belowTrial hp hl (by positivity)
  linarith only [hq', hid, tangentPrice f ha hab hm htan]

theorem primary :
    adjusted derivativeData =
      612188584526741794304596845644560407031049625526773510931397471 /
      1064880000000000000000000000000000000000000000000000000000000000 := by
  norm_num [adjusted, priceT, lPrice, rPrice, derivativeData, trialValue, rate, max_def]

theorem finite :
    adjusted finiteData =
      204062861510407050819665004406029673577748506046924503643799157 /
      354960000000000000000000000000000000000000000000000000000000000 := by
  norm_num [adjusted, priceT, lPrice, rPrice, finiteData, trialValue, rate, max_def]

theorem margins :
    adjusted derivativeData < 574889738306/10^12 ∧
    adjusted finiteData < 57488973831/10^11 := by
  rw [primary, finite]
  norm_num

end
end Cloning.ReturnSlope
