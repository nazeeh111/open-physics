import Cloning.ReturnSlope

/-!
# Finite word length from a growth estimate

The analytic estimates on operator commutators and the certificate expansion
are external. Here we verify the scalar bounds, the increase forced by a
large deviation, and the iteration with a finite logarithmic budget.
-/

namespace Cloning.Growth
noncomputable section
open Cloning.Projection Cloning.ReturnSlope

def massFloor : ℝ := 4379 / 20000

def cost : ℝ :=
  (massFloor * lPrice derivativeData + (1/2 - massFloor) * rPrice derivativeData) / 10^60

def target : ℝ := (cost + (11/250) * trialValue) / (1 + 11/250)

theorem mass {a b d : ℝ} (hs : 1/4 ≤ a+b) (hd : d ≤ 1/10^40)
    (h : 2*(2299558/10^6-1-8/9)*b ≤ (369/350)*a + 11000*d) :
    2*(a+b)*massFloor ≤ a := by
  unfold massFloor
  linarith only [hs, hd, h]

theorem linear {a b c u v : ℝ}
    (hs : a + b ≤ 1/2) (ha : 2*(a+b)*c ≤ a)
    (hle : u ≤ v) (hn : 0 ≤ c*u+(1/2-c)*v) :
    a*u+b*v ≤ c*u+(1/2-c)*v := by
  have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hle)
  have g := mul_nonneg (sub_nonneg.mpr hs) hn
  linarith only [h, g]

theorem debit {a b r : ℝ}
    (hs : a+b ≤ 1/2) (ha : 2*(a+b)*massFloor ≤ a)
    (hr : r ≤ chargeT derivativeData a b) :
    (derivativeData.d₀*a + derivativeData.d₁*b + r)/10^60 ≤ cost := by
  have h := linear hs ha
    (show lPrice derivativeData ≤ rPrice derivativeData by
      norm_num [lPrice, rPrice, derivativeData])
    (by norm_num [massFloor, lPrice, rPrice, derivativeData])
  unfold cost
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold lPrice rPrice at h ⊢
  unfold chargeT at hr
  linarith only [hr, h]

theorem priceBound : cost < trialValue := by
  norm_num [cost, massFloor, lPrice, rPrice, derivativeData, trialValue]

theorem value : target/4 =
    382617865328385844587979904701411034443993966180735951816201504147 /
    665550000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [target, cost, massFloor, lPrice, rPrice, derivativeData, trialValue]

theorem decimal :
    57488973830423836614/10^20 < target/4 ∧
    target/4 < 57488973830423836615/10^20 := by
  rw [value]
  norm_num

theorem prerequisites : 2299558/10^6 < target ∧ 4-target < 16/9 := by
  constructor <;> linarith only [decimal.1]

theorem lengths :
    (target + 1/48^2)/4 < 23/40 ∧
    (target + 1/1000^2)/4 < 57489/10^5 ∧
    (target + 1/10^12)/4 < 5748897383045/10^13 := by
  constructor
  · linarith only [decimal.2]
  constructor <;> linarith only [decimal.2]

theorem costChecks :
    (4:ℝ)*511035731022432163358799372541/10^30 < 41/20 ∧
    4*inputLimit/10^30 < 155/1000 ∧
    (18:ℝ)/24/(1-8/270) < 1 := by
  norm_num [inputLimit]

theorem piecewise {p : ℝ} (h : target ≤ p) :
    (801/1000)*(p-target) ≤
    p-cost-(11/250)*|p-trialValue|-(155/1000)*max (p-trialValue) 0 := by
  have htarg : target * (1 + 11/250) = cost + (11/250)*trialValue :=
    (eq_div_iff (by norm_num : (1 + 11/250 : ℝ) ≠ 0)).mp rfl
  rcases le_total p trialValue with ht|ht
  · rw [abs_of_nonpos (sub_nonpos.mpr ht), max_eq_right (sub_nonpos.mpr ht)]
    linarith only [htarg, h]
  · rw [abs_of_nonneg (sub_nonneg.mpr ht), max_eq_left (sub_nonneg.mpr ht)]
    linarith only [htarg, priceBound]

theorem forcing {p q x d : ℝ} (hp : target < p)
    (hd : d ≤ (p-target)/10^40)
    (h : p ≤ cost + 11/250*|p-trialValue| + (155/1000)*max (p-trialValue) 0 +
      (41/20)*q + (2/5)*x + 10^30*d) :
    (p-target)/4 < q ∨ (p-target)/2 < x := by
  have hz := piecewise hp.le
  by_contra! he
  linarith only [hp, hd, h, hz, he.1, he.2]

theorem gainFirst {d x : ℝ} (hd : 0 < d) (hx : d/2 < x) :
    d^2/80 ≤ d/16*x-2*(d/16)^2 := by
  nlinarith only [sq_nonneg d, mul_pos hd (sub_pos.mpr hx)]

theorem gainSecond {d q c : ℝ} (hd : 0 < d) (hd' : d ≤ 2) (hq : d/4 < q)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    d^2/80 ≤ ((d/9)*q-(d/9)^2)/(1+(d/9)*c) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+(d/9)*c)]
  have hdc : d*c ≤ 2 := (mul_le_of_le_one_right hd.le hc').trans hd'
  have hu := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hdc)
  nlinarith only [hu, sq_nonneg d, mul_pos hd (sub_pos.mpr hq)]

theorem rootGain {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : x^2 ≤ 2)
    (h : x^2 + x^4/80 ≤ y^2) : x + x^3/166 ≤ y := by
  have h4 : 0 ≤ x^4 := by positivity
  have h6 := mul_le_mul_of_nonneg_right hu h4
  have z : (x+x^3/166)^2 ≤ y^2 := by nlinarith only [h4, h6, h]
  by_contra! he
  have hs : 0 < x+x^3/166+y := by positivity
  nlinarith only [z, mul_pos (sub_pos.mpr he) hs]

theorem inverseGain {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : x^2 ≤ 2)
    (h : x^2 + x^4/80 ≤ y^2) : 1/y+x/168 ≤ 1/x := by
  have e := rootGain hx hy hu h
  have hz : 0 ≤ 168-x^2 := by linarith only [hu]
  have f := mul_le_mul_of_nonneg_left e hz
  have g := mul_le_mul_of_nonneg_right hu (show 0 ≤ x^3 by positivity)
  rw [le_div_iff₀ hx, add_mul, div_mul_eq_mul_div, one_mul, ← le_sub_iff_add_le,
      div_le_iff₀ hy]
  nlinarith only [f,g]

/-- An instance with root excess at least 1/k cannot sustain the required
growth as long as the accumulated logarithmic cost is at most 224 k.
The abstract predicate encodes the existence of an instance. -/
theorem iteration (P : ℝ → ℝ → Prop) {k r : ℝ}
    (hr : 0 < r) (hk : 1/r ≤ k)
    (step : ∀ x z : ℝ, P x z → r ≤ x → z ≤ 224*k →
       x^2 ≤ 2 ∧ ∃ y w : ℝ, P y w ∧ 0 < y ∧ x^2+x^4/80 ≤ y^2 ∧
         w ≤ z+(4/3)*x) : ¬ P r 0 := by
  intro start
  have seq : ∀ n : ℕ, ∃ x z : ℝ, P x z ∧ r ≤ x ∧ z+224*(1/x) ≤ 224*k ∧
      (n:ℝ)*(r/168) + 1/x ≤ k := by
    intro n
    induction n with
    | zero =>
      refine ⟨r, 0, start, le_rfl, ?_, ?_⟩
      · linarith only [hk]
      · simpa using hk
    | succ n ih =>
      obtain ⟨x,z,hp,hx,hz,hn⟩ := ih
      have ht : 0 < x := hr.trans_le hx
      have hz' : z ≤ 224*k := by linarith only [hz, one_div_pos.mpr ht]
      obtain ⟨hu,y,w,hw,hy,hv,hg⟩ := step x z hp hx hz'
      have hbudget := inverseGain ht hy hu hv
      refine ⟨y,w,hw,?_,?_,?_⟩
      · linarith only [hx, rootGain ht hy hu hv, pow_pos ht 3]
      · linarith only [hz, hg, hbudget]
      · rw [Nat.cast_succ]
        linarith only [hx, hn, hbudget]
  obtain ⟨n,hn⟩ := exists_nat_gt (k/(r/168))
  obtain ⟨x,_,_,hx,_,h⟩ := seq n
  have hp := one_div_pos.mpr (hr.trans_le hx)
  have he := (div_lt_iff₀ (by positivity : 0 < r/168)).mp hn
  linarith only [he, h, hp]

end
end Cloning.Growth
