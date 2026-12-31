import CQC.HiddenClosed
import CQC.HiddenSupport

/-! The scalar entropy calculation for two preparation signals. The
parameter q is the squared overlap of the pure qubit signals. Bob's
squared overlap is 1/3. Both endpoints, including q = 1, are allowed.
SignalSpectrum and SignalTags supply the matrix entropy formulas. -/
noncomputable section
namespace CQC.TwoSignals
open CQC.Hidden CQC.MomentLift Set
set_option maxHeartbeats 3600000

def change (a b q : ℝ) : ℝ :=
  energy (a+b*q) - energy (a+b*q/3)

def rate (a b q : ℝ) : ℝ :=
  b * (f (a+b*q) - f (a+b*q/3)/3)

theorem derivative {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : a+b ≤ 1)
    (hq : 0 < q) (hr : q < 1) :
    HasDerivAt (change a b) (rate a b q) q := by
  have p := mul_pos hb hq
  have u : a+b*q < 1 := by linarith only [ht,mul_lt_mul_of_pos_left hr hb]
  have k := (hasDerivAt_id' q).const_mul b
  have A := (deriv_energy (by linarith only [p,ha]) u).comp q (k.const_add a)
  have B := (deriv_energy (show 0 < a+b*q/3 by linarith only [p,ha])
    (by linarith only [u,p])).comp q ((k.div_const 3).const_add a)
  apply (A.sub B).congr_deriv
  unfold rate
  ring

theorem secant {a b q r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : a+b ≤ 1)
    (hq : 0 ≤ q) (h : q < r) (hr : r ≤ 1) :
    ∃ u ∈ Ioo q r, rate a b u = (change a b r - change a b q)/(r-q) := by
  have hc : Continuous (change a b) := by
    have c := energy_all
    unfold change
    fun_prop
  exact exists_hasDerivAt_eq_slope _ _ h hc.continuousOn
    (fun _ hu => derivative ha hb ht (hq.trans_lt hu.1) (hu.2.trans_le hr))

theorem minimum_rate {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : a+b ≤ 1)
    (hq : 0 < q) (hr : q < 1) :
    b*(2/3) ≤ rate a b q := by
  have p := mul_pos hb hq
  have u : a+b*q < 1 := by linarith only [ht,mul_lt_mul_of_pos_left hr hb]
  have v : 0 ≤ a+b*q/3 := by linarith only [ha,p]
  have w : a+b*q/3 ≤ a+b*q := by linarith only [p]
  have base := f_mono (le_refl 0) v (w.trans_lt u)
  rw [show f 0 = 1 by norm_num [f,H]] at base
  apply mul_le_mul_of_nonneg_left _ hb.le
  linarith only [base, f_mono v w u]

theorem lower {a b q r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : a+b ≤ 1)
    (hq : 0 ≤ q) (h : q ≤ r) (hr : r ≤ 1) :
    b*(2/3)*(r-q) ≤ change a b r - change a b q := by
  rcases h.eq_or_lt with e|e
  · simp [e]
  obtain ⟨u,hu,he⟩ := secant ha hb ht hq e hr
  have k := minimum_rate ha hb ht (hq.trans_lt hu.1) (hu.2.trans_le hr)
  exact (le_div_iff₀ (sub_pos.mpr e)).mp (k.trans_eq he)

/-- The secant rate for equal preparation weights can approach 2/3.
No logarithm at zero is differentiated. -/
theorem upper_near_zero {c : ℝ} (hc : 2/3 < c) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ change 0 1 q < c*q := by
  have hf : f 0 = 1 := by norm_num [f,H]
  obtain ⟨δ,hδ,hbound⟩ := Metric.continuousAt_iff.mp
    (cont_f (le_refl 0) (by norm_num)) (c-2/3) (sub_pos.mpr hc)
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_min hδ (by norm_num : (0:ℝ) < 1))
  obtain ⟨u,hu,e⟩ := secant (le_refl 0) (by norm_num : (0:ℝ)<1) (by norm_num)
    (le_refl 0) hq (hq'.le.trans (min_le_right _ _))
  have ht : u < 1 := hu.2.trans (hq'.trans_le (min_le_right _ _))
  have hd : dist u 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hu.1]
    exact hu.2.trans (hq'.trans_le (min_le_left _ _))
  have small := hbound hd
  rw [Real.dist_eq,hf] at small
  have hb := f_mono (le_refl 0) (show 0 ≤ u/3 by linarith only [hu.1])
    (by linarith only [ht])
  rw [hf] at hb
  have hrate : rate 0 1 u < c := by
    simp only [rate,one_mul,zero_add]
    linarith only [hb,(abs_lt.mp small).2]
  rw [e,sub_zero,div_lt_iff₀ hq] at hrate
  refine ⟨q,hq,hq'.trans_le (min_le_right _ _),?_⟩
  simpa [change] using hrate

def entropy (p q : ℝ) : ℝ :=
  1 - energy ((2*p-1)^2 + 4*p*(1-p)*q)/(2*Real.log 2)

def information (p q : ℝ) : ℝ := entropy p q + entropy p (1/3) - entropy p (q/3)

theorem difference (p q r : ℝ) :
    information p q - information p r =
      (change ((2*p-1)^2) (4*p*(1-p)) r - change ((2*p-1)^2) (4*p*(1-p)) q) /
        (2*Real.log 2) := by
  unfold information entropy change
  rw [← mul_div_assoc (4*p*(1-p)) q 3, ← mul_div_assoc (4*p*(1-p)) r 3]
  ring

def constant : ℝ := 4/(3*Real.log 2)

theorem separation {p q r : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 ≤ q) (h : q ≤ r) (hr : r ≤ 1) :
    constant*p*(1-p)*(r-q) ≤ information p q - information p r := by
  rw [difference, le_div_iff₀ (by positivity : (0:ℝ) < 2*Real.log 2)]
  have b : 0 < 4*p*(1-p) := by have t := sub_pos.mpr hp'; positivity
  have l := lower (sq_nonneg (2*p-1)) b (by nlinarith) hq h hr
  refine le_trans (le_of_eq ?_) l
  unfold constant
  have k := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  ring

theorem optimal {c : ℝ} (claim : ∀ p q r : ℝ, 0 < p → p < 1 → 0 ≤ q → q ≤ r → r ≤ 1 →
    c*p*(1-p)*(r-q) ≤ information p q - information p r) :
    c ≤ constant := by
  by_contra! ht
  have k := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold constant at ht
  rw [div_lt_iff₀ (by positivity)] at ht
  obtain ⟨q,hq,hr,hd⟩ := upper_near_zero
    (show 2/3 < c*Real.log 2/2 by linarith only [ht])
  have e := claim (1/2) 0 q (by norm_num) (by norm_num) le_rfl hq.le hr.le
  rw [difference, le_div_iff₀ (by positivity : (0:ℝ) < 2*Real.log 2)] at e
  norm_num [show change 0 1 0 = 0 by simp [change]] at e
  linarith only [hd,e]

end CQC.TwoSignals
#print axioms CQC.TwoSignals.derivative
#print axioms CQC.TwoSignals.secant
#print axioms CQC.TwoSignals.minimum_rate
#print axioms CQC.TwoSignals.lower
#print axioms CQC.TwoSignals.upper_near_zero
#print axioms CQC.TwoSignals.difference
#print axioms CQC.TwoSignals.separation
#print axioms CQC.TwoSignals.optimal
