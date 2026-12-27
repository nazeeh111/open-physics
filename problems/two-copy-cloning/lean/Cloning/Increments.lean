import Cloning.Growth

/-!
# Displacing the accepted inputs in a quadratic variation

The Hilbert space identities and the scalar comparison are conditional on
the variation inequalities and two signed expansions. The game-to-word
calculation and the coefficient checks are outside these theorems.
-/

namespace Cloning.Increments
noncomputable section
open scoped RealInnerProductSpace
open Cloning.Projection Cloning.ReturnSlope Cloning.Growth

section Variation
variable {I J L E : Type*} [Fintype I] [Fintype J] [Fintype L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In the variation formula, u i = K i S and w i = K i (g i). -/
def variation (c : ℝ) (u w z : I → E) : ℝ :=
  (∑ i, (⟪u i, w i⟫ + 2*⟪u i, z i⟫ + c * ‖z i‖^2)) -
    ‖∑ i, (w i + z i)‖^2

def saving (B c : ℝ) (u w z t : I → E) : ℝ :=
  (B-c)*(∑ i, ‖z i‖^2) +
  2*(∑ i, ⟪t i, u i + c • z i - ∑ j, (w j + z j)⟫) -
  c*(∑ i, ‖t i‖^2) + ‖∑ i, t i‖^2

theorem changePrice (p c : ℝ) (u w z : I → E) :
    variation c u w z = variation p u w z + (c-p)*(∑ i, ‖z i‖^2) := by
  simp only [variation, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem displace (B c : ℝ) (u w z t : I → E) :
    variation B u w z - variation c u w (fun i => z i - t i) =
    saving B c u w z t := by
  have h : ∑ i, (w i + (z i - t i)) = (∑ i, (w i + z i)) - ∑ i, t i := by
    simp only [← add_sub_assoc, Finset.sum_sub_distrib]
  unfold variation saving
  rw [h, norm_sub_sq_real]
  simp only [norm_sub_sq_real, inner_sub_right, inner_add_right, real_inner_smul_right,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
  rw [inner_sum]
  simp only [inner_add_left, sum_inner, real_inner_comm (t _)]
  simp only [inner_add_right, Finset.sum_add_distrib]
  ring

theorem lower {p c : ℝ} (B : ℝ) (u w z t : I → E)
    (hc : p ≤ c) (hp : 0 ≤ variation p u w (fun i => z i - t i)) :
    saving B c u w z t ≤ variation B u w z := by
  rw [← displace, sub_le_self_iff, changePrice p]
  exact add_nonneg hp (mul_nonneg (sub_nonneg.mpr hc) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Retain the second Gram square on the right of the supporting inequality. -/
theorem keep {K : Type*} [Fintype K] [DecidableEq I] [FiniteDimensional ℝ E]
    (F : I → L → ℝ) (d : I → ℝ)
    (hp : ∀ x, 0 ≤ Diagonal.form (net F d) x) (X : I → E)
    (T : I → J → ℝ) (A : J → E) (C : J → K → ℝ) :
    (∑ i, d i * ‖X i‖^2) +
      2*(∑ i, ∑ a, mul (net F d) T i a * ⟪X i, A a⟫) -
      pair (penalty (net F d) T) A A - pair (gram C) A A +
      (∑ k, ‖∑ i, C i k • A i‖^2) ≤
      ∑ k, ‖∑ i, F i k • X i‖^2 := by
  have h := supporting (net F d) (net_symm F d) hp X (rows T A)
  rw [net_pair F d X, penalty_expansion, cross_expansion] at h
  rw [← gram_expansion C, ← gram_expansion F]
  linarith only [h]

end Variation

section Comparison

/-- Negate only the two diagonal coefficients, so the existing upper
bound on five sums can be used for a lower bound. -/
def debitData : Five :=
  ⟨-54934162085982783841871867956966400,
   -54590634206188151596249538615116800,
   143496490491156325570427543475200,
   138450111948958635770927334400000,
   932538539159462321955626762240000,
   7942185920664809798483879040000,
   9191878882853035745200194560000⟩

def units : ℝ := 16 * 10^34
def payment : ℝ :=
  213020316378033872825206102919 / 1250000000000000000000000000000
def center : ℝ := trialValue - 7200/10^12
def slope : ℝ := (9/32) * (447470138039510/10^12)
def radius : ℝ := 11/250 + 4*slope/10^8
def point : ℝ := center + (cost-center-4*payment/10^8)/(1+radius)

theorem priced : price debitData = -units * payment := by
  norm_num [price, leftPrice, rightPrice, debitData, units, payment]

theorem amount {a b F η p r : ℝ}
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b = 1/2)
    (hr : -r ≤ charge debitData a b)
    (h : -debitData.d₀*a-debitData.d₁*b+r ≤ units*(F+(p-center)*η)) :
    payment ≤ F+(p-center)*η := by
  have hy := byClasses debitData ha hab hm hr
  rw [priced] at hy
  apply le_of_mul_le_mul_left _ (by norm_num [units] : 0 < units)
  linarith only [h, hy]

theorem signed {I : Type*} [Fintype I] (c m f : I → ℝ) (p : ℝ)
    (hf : ∀ i, f i = p*m i)
    (hc : ∑ i, |c i| ≤ 447470138039510/10^12)
    (hm : ∀ i, |m i| ≤ 9/32) :
    ∃ η : ℝ, |η| ≤ slope ∧ ∑ i, c i*(f i-center*m i) = (p-center)*η := by
  refine ⟨_, ?_, trial p center c m f hf⟩
  unfold slope
  rw [mul_comm]
  exact (abs_sum c m hm).trans (mul_le_mul_of_nonneg_right hc (by norm_num))

theorem constants : 0 ≤ radius ∧ radius < 9/200 ∧ cost-center-4*payment/10^8 < 0 := by
  norm_num [radius, slope, cost, massFloor, lPrice, rPrice, derivativeData,
    center, trialValue, payment]

theorem slopeBound {v η : ℝ} (hv : |v| ≤ 11/250) (hh : |η| ≤ slope) :
    |v-4*η/10^8| ≤ radius := by
  apply (abs_sub _ _).trans
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 10^8)]
  unfold radius
  linarith only [hv, hh]

/-- A negative right side requires the *upper* slope in the final division. -/
theorem negative {p t b r s : ℝ}
    (hs : |s| ≤ r) (hr : r < 1) (hb : b < 0)
    (h : (1+s)*(p-t) ≤ b) :
    p ≤ t + b/(1+r) := by
  have hr₀ := (abs_nonneg s).trans hs
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  have hn : p-t < 0 := by
    by_contra! hh
    exact (not_le.mpr hb) ((mul_nonneg (by linarith only [hl, hr]) hh).trans h)
  have hg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hn.le
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith only [hr₀] : 0 < 1+r)]
  linarith only [h, hg]

def residual (R C v : ℝ) : ℝ :=
  10^8*((R+C/4)/10^30-(trialValue-center)*v/4)

theorem comparison {p v η Q R C : ℝ}
    (hv : |v| ≤ 11/250) (hh : |η| ≤ slope) (hr : R ≤ Q)
    (h : p+(p-trialValue)*v+(4*Q+C)/10^30 ≤ cost)
    (hF : payment ≤ residual R C v + (p-center)*η) : p ≤ point := by
  apply negative (slopeBound hv hh) (by linarith only [constants.2.1]) constants.2.2
  unfold residual at hF
  linarith only [hF, h, hr]

theorem exactValue : point/4 =
    382619709127575284183301380125578659557093966180735951816201504147 /
    665553209199896252110781250000000000000000000000000000000000000000 := by
  norm_num [point, center, trialValue, cost, massFloor, lPrice, rPrice,
    derivativeData, payment, radius, slope]

theorem rounded :
    57488973659603672718/10^20 < point/4 ∧
    point/4 < 57488973659603672719/10^20 := by
  rw [exactValue]
  norm_num

theorem gain : 17/10^10 < target/4 - point/4 := by
  linarith only [Growth.decimal.1, rounded.2]

end Comparison

section Combined
variable {I J L E : Type*} [Fintype I] [Fintype J] [Fintype L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def beta : ℝ := 23013/10000

/-- The first signed expansion provides an upper bound for Q and C.
The second one gives a lower bound on the displaced expression. The
coefficients are normalized, except in the two integer expansions.
Here O is the unused part of the first expansion and Z is a sum of
nonnegative terms subtracted in the second one. -/
theorem assembled (u w z t : J → I → E) (c m f : L → ℝ)
    {p a b v C r s O Z : ℝ}
    (ha : massFloor ≤ a) (hab : a ≤ b) (hm : a+b = 1/2)
    (hp : p ≤ trialValue) (hv : |v| ≤ 11/250)
    (hq : ∀ j, 0 ≤ variation p (u j) (w j) (fun i => z j i - t j i))
    (hO : 0 ≤ O) (hr : r ≤ chargeT derivativeData a b)
    (h₀ : p+(p-trialValue)*v+
      (4*(∑ j, variation beta (u j) (w j) (z j))+C)/10^30+O =
      (derivativeData.d₀*a+derivativeData.d₁*b+r)/10^60)
    (hf : ∀ i, f i = p*m i)
    (hc : ∑ i, |c i| ≤ 447470138039510/10^12)
    (hw : ∀ i, |m i| ≤ 9/32)
    (hZ : 0 ≤ Z) (hs : -s ≤ charge debitData a b)
    (h₁ : units*(residual
        (∑ j, saving beta trialValue (u j) (w j) (z j) (t j)) C v +
      ∑ i, c i*(f i-center*m i)) - Z = -debitData.d₀*a-debitData.d₁*b+s) :
    p/4 ≤ point/4 := by
  have he : 2*(a+b)*massFloor ≤ a := by rw [hm]; linarith only [ha]
  have hd := Growth.debit hm.le he hr
  obtain ⟨η, hh, hh'⟩ := signed c m f p hf hc hw
  rw [hh'] at h₁
  have h₂ := amount (by unfold massFloor at ha; linarith only [ha] : 7/32 ≤ a)
    hab hm hs (h₁.symm.le.trans (sub_le_self _ hZ))
  have h₃ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => lower beta (u j) (w j) (z j) (t j) hp (hq j))
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 4)
  exact comparison hv hh h₃ ((le_add_of_nonneg_right hO).trans (h₀.le.trans hd)) h₂

theorem range {p : ℝ} (h : 2299558/10^6 ≤ p → p ≤ trialValue → p/4 ≤ point/4)
    (hprev : p ≤ target) : p/4 ≤ point/4 := by
  rcases le_total (2299558/10^6) p with lo | lo
  · exact h lo (hprev.trans (by
      have ht : target < trialValue := by
        have hv : 57488973830423836615/10^20 < trialValue/4 := by norm_num [trialValue]
        linarith only [Growth.decimal.2, hv]
      exact ht.le))
  · linarith only [lo, rounded.1]

end Combined

end
end Cloning.Increments
