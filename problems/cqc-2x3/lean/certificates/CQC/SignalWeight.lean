import CQC.SignalResult

/-! The data determine the mixing probability p. Keeping p fixed yields
a sharp bound that is stronger for unbalanced preparations. The greatest
coefficient is approached with overlaps 0 and q as q tends to zero. -/
noncomputable section
namespace CQC.TwoSignals
open CQC.Hidden CQC.MomentLift Set
set_option maxHeartbeats 6400000

def weightConstant (p : ℝ) : ℝ := constant * f ((2*p-1)^2)

theorem balanced : weightConstant (1/2) = constant := by
  norm_num [weightConstant,f,H]

theorem uniform_le {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    constant ≤ weightConstant p := by
  have ha : (2*p-1)^2 < 1 := by nlinarith only [mul_pos hp (sub_pos.mpr hp')]
  have h := f_mono (le_refl 0) (sq_nonneg _) ha
  rw [show f 0 = 1 by norm_num [f,H]] at h
  exact le_mul_of_one_le_right (by unfold constant; positivity) h

theorem initial_rate (p : ℝ) :
    rate ((2*p-1)^2) (4*p*(1-p)) 0 = weightConstant p*p*(1-p)*(2*Real.log 2) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  simp only [rate,mul_zero,add_zero,zero_div,weightConstant,constant]
  field_simp
  ring

theorem rate_bound {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : a+b ≤ 1)
    (hq : 0 < q) (hr : q < 1) : rate a b 0 ≤ rate a b q := by
  have p := mul_pos hb hq
  have u : a+b*q < 1 := by linarith only [ht,mul_lt_mul_of_pos_left hr hb]
  have v : a ≤ a+b*q/3 := by linarith only [p]
  have w : a+b*q/3 ≤ a+b*q := by linarith only [p]
  simp only [rate,mul_zero,add_zero,zero_div]
  apply mul_le_mul_of_nonneg_left _ hb.le
  linarith only [f_mono ha v (w.trans_lt u),f_mono (ha.trans v) w u]

theorem sharp_secant {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (ht : a+b ≤ 1) (hc : rate a b 0 < c) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ change a b q - change a b 0 < c*q := by
  have hf := cont_f ha (show a < 1 by linarith only [hb,ht])
  have c₁ : ContinuousAt (fun x : ℝ => a+b*x) 0 := by fun_prop
  have c₂ : ContinuousAt (fun x : ℝ => a+b*x/3) 0 := by fun_prop
  have l : ContinuousAt f (a+b*0) := by simpa using hf
  have r : ContinuousAt f (a+b*0/3) := by simpa using hf
  have cont : ContinuousAt (rate a b) 0 :=
    continuousAt_const.mul ((l.comp (f := fun x : ℝ => a+b*x) c₁).sub ((r.comp (f := fun x : ℝ => a+b*x/3) c₂).div_const 3))
  obtain ⟨δ,hδ,hbound⟩ := Metric.continuousAt_iff.mp cont (c-rate a b 0) (sub_pos.mpr hc)
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_min hδ (by norm_num : (0:ℝ) < 1))
  have hr := hq'.trans_le (min_le_right _ _)
  obtain ⟨u,hu,e⟩ := secant ha hb ht (le_refl 0) hq hr.le
  have hd : dist u 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hu.1]
    exact hu.2.trans (hq'.trans_le (min_le_left _ _))
  have small := hbound hd
  rw [Real.dist_eq] at small
  have lt : rate a b u < c := by linarith only [(abs_lt.mp small).2]
  rw [e,sub_zero,div_lt_iff₀ hq] at lt
  exact ⟨q,hq,hr,lt⟩

theorem weight_separation {p q r : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 ≤ q) (h : q ≤ r) (hr : r ≤ 1) :
    weightConstant p*p*(1-p)*(r-q) ≤ information p q - information p r := by
  rcases h.eq_or_lt with h|h
  · simp [h]
  have b : 0 < 4*p*(1-p) := by have t := sub_pos.mpr hp'; positivity
  have one : (2*p-1)^2+4*p*(1-p) ≤ 1 := by nlinarith
  obtain ⟨u,hu,e⟩ := secant (sq_nonneg _) b one hq h hr
  have k := rate_bound (sq_nonneg _) b one (hq.trans_lt hu.1) (hu.2.trans_le hr)
  have j := (le_div_iff₀ (sub_pos.mpr h)).mp (k.trans_eq e)
  rw [initial_rate] at j
  rw [difference,le_div_iff₀ (by positivity : (0:ℝ) < 2*Real.log 2)]
  exact le_trans (le_of_eq (mul_right_comm _ _ _)) j

def coefficients (p : ℝ) : Set ℝ :=
  {K | ∀ a b c d u v : ℝ, 0 ≤ u → 0 ≤ v → a^2+b^2+u^2 = 1 → c^2+d^2+v^2 = 1 →
    K*p*(1-p)*(u*v) ≤ gaps first second a b c d p (u,-v) - gaps first second a b c d p (u,v)}

/-- The largest separation coefficient at each fixed nonzero pair of
preparation probabilities, evaluated on physical measurement tables. -/
theorem sharp_at_weight {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    IsGreatest (coefficients p) (weightConstant p) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hq := sub_pos.mpr hp'
  constructor
  · intro a b c d u v hu hv ht hs
    have hn : c^2+d^2+(-v)^2 = 1 := by rwa [neg_sq]
    have k : overlap a b c d u v - overlap a b c d u (-v) = u*v := by
      unfold overlap
      ring
    have j := weight_separation hp hp' (bounds ht hn).1
      (sub_nonneg.mp (k.symm ▸ mul_nonneg hu hv)) (bounds ht hs).2
    rw [k] at j
    rwa [endpoint hp.le hp'.le ht hn,endpoint hp.le hp'.le ht hs,
      sub_sub_sub_cancel_right]
  intro K claim
  by_contra! bad
  have b : 0 < 4*p*(1-p) := by positivity
  have hc : rate ((2*p-1)^2) (4*p*(1-p)) 0 < K*p*(1-p)*(2*Real.log 2) := by
    rw [initial_rate]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      bad hp) hq) (by positivity)
  obtain ⟨q,l,r,s⟩ := sharp_secant (sq_nonneg _) b (by nlinarith) hc
  obtain ⟨a,y,hy,h₁,h₂,h₃,h₄,h₅⟩ := realize l r
  have hn : (-a)^2+0^2+(-y)^2 = 1 := by rwa [neg_sq y]
  have e := claim a 0 (-a) 0 y y hy.le hy.le h₁ h₂
  rw [endpoint hp.le hp'.le h₁ hn,endpoint hp.le hp'.le h₁ h₂,
    sub_sub_sub_cancel_right,h₃,h₄,h₅,difference,
    le_div_iff₀ (by positivity : (0:ℝ) < 2*Real.log 2)] at e
  exact (not_lt_of_ge e) (by rwa [mul_right_comm (K*p*(1-p)) q (2*Real.log 2)])

end CQC.TwoSignals
#print axioms CQC.TwoSignals.balanced
#print axioms CQC.TwoSignals.uniform_le
#print axioms CQC.TwoSignals.initial_rate
#print axioms CQC.TwoSignals.rate_bound
#print axioms CQC.TwoSignals.sharp_secant
#print axioms CQC.TwoSignals.weight_separation
#print axioms CQC.TwoSignals.sharp_at_weight
