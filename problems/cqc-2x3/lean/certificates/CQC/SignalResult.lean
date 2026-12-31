import CQC.SignalFamily
import CQC.SignalTables

/-! What both complete observed tables determine in the two-signal
preparation. The hidden coordinates can range over a closed rectangle.
The rectangle may reduce to a segment or a point. -/
noncomputable section
namespace CQC.TwoSignals
open CQC.Cover CQC.Cover.Physical CQC.Entropy Set
open scoped Matrix ComplexOrder
set_option maxHeartbeats 7000000

variable {a b c d p u v : ℝ}

theorem recover_parameters {a' b' c' d' p' : ℝ}
    (hp : 0 < p) (hp' : p < 1)
    (hq : qTable b d p = qTable b' d' p')
    (hr : rTable a c p = rTable a' c' p') :
    p = p' ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have q₀ := congrFun (congrFun hq 0) 0
  have q₁ := congrFun (congrFun hq 1) 0
  have q₂ := congrFun (congrFun hq 0) 1
  have r₀ := congrFun (congrFun hr 0) 0
  have r₁ := congrFun (congrFun hr 0) 1
  norm_num [qTable,rTable,law,signAt,flag,Physical.A,Physical.B] at q₀ q₁ q₂ r₀ r₁
  have h : p = p' := by linear_combination 3/2 * q₀ + 3/2 * q₁
  subst p'
  have left {s t : ℝ} (e : p*s = p*t) := mul_left_cancel₀ hp.ne' e
  have right {s t : ℝ} (e : (1-p)*s = (1-p)*t) := mul_left_cancel₀ (sub_pos.mpr hp').ne' e
  refine ⟨rfl,left ?_,left ?_,right ?_,right ?_⟩
  · linear_combination 6*r₁
  · linear_combination 2*q₀ - 2*q₂
  · linear_combination 2*r₀ - 2*r₁
  · linear_combination 6*q₂

theorem same_data_iff {a' b' c' d' p' : ℝ} (w w' : ℝ × ℝ)
    (hp : 0 < p) (hp' : p < 1) :
    (bornTable first (prepare a b c d p w) = bornTable first (prepare a' b' c' d' p' w') ∧
      bornTable second (prepare a b c d p w) = bornTable second (prepare a' b' c' d' p' w')) ↔
    p = p' ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [(tables _ _ _ _ _ w).1,(tables _ _ _ _ _ w').1,
    (tables _ _ _ _ _ w).2,(tables _ _ _ _ _ w').2]
  constructor
  · exact fun h => recover_parameters hp hp' h.1 h.2
  rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem realized (hp : 0 < p) (hp' : p < 1)
    (ht : a^2+b^2+u^2 = 1) (hs : c^2+d^2+v^2 = 1)
    {w : ℝ × ℝ} (hw : w ∈ rectangle u v) :
    paired first second ∧ State (prepare a b c d p w) ∧
    bornTable first (prepare a b c d p w) = qTable b d p ∧
    bornTable second (prepare a b c d p w) = rTable a c p :=
  ⟨unbiased_pair,prepare_state ht hs ⟨hp.le,hp'.le⟩ hw,tables _ _ _ _ _ _⟩

/-- Exact range for the actual measured gap, including endpoints. -/
theorem at_fixed_data (hp : 0 < p) (hp' : p < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : a^2+b^2+u^2 = 1) (hs : c^2+d^2+v^2 = 1) :
    gaps first second a b c d p '' rectangle u v =
      Icc (gaps first second a b c d p (0,0)) (gaps first second a b c d p (u,-v)) ∧
    constant*p*(1-p)*(u*v) ≤
      gaps first second a b c d p (u,-v) - gaps first second a b c d p (u,v) := by
  apply interval_of_tables hp hp' hu hv ht hs unbiased_pair
  · intro w
    exact (tables _ _ _ _ _ w).1.trans (tables _ _ _ _ _ (0,0)).1.symm
  intro w
  exact (tables _ _ _ _ _ w).2.trans (tables _ _ _ _ _ (0,0)).2.symm

theorem endpoint (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : a^2+b^2+u^2 = 1) (hs : c^2+d^2+v^2 = 1) :
    gaps first second a b c d p (u,v) = information p (overlap a b c d u v) -
      (mutualBits (qTable b d p) + mutualBits (rTable a c p)) := by
  rw [gaps,defect,corner_info hp hp' ht hs,(tables _ _ _ _ _ _).1,(tables _ _ _ _ _ _).2]

/-- No larger uniform coefficient works even within this preparation. -/
theorem best_for_data {K : ℝ}
    (claim : ∀ a b c d u v p : ℝ, 0 < p → p < 1 → 0 ≤ u → 0 ≤ v →
      a^2+b^2+u^2 = 1 → c^2+d^2+v^2 = 1 →
      K*p*(1-p)*(u*v) ≤ gaps first second a b c d p (u,-v) -
        gaps first second a b c d p (u,v)) :
    K ≤ constant := by
  apply best_for_signs
  intro a b c d u v p hp hp' hu hv ht hs
  have e := claim a b c d u v p hp hp' hu hv ht hs
  have hn : c^2+d^2+(-v)^2 = 1 := by rwa [neg_sq]
  rwa [endpoint hp.le hp'.le ht hn,endpoint hp.le hp'.le ht hs,
    sub_sub_sub_cancel_right] at e

end CQC.TwoSignals
#print axioms CQC.TwoSignals.recover_parameters
#print axioms CQC.TwoSignals.same_data_iff
#print axioms CQC.TwoSignals.realized
#print axioms CQC.TwoSignals.at_fixed_data
#print axioms CQC.TwoSignals.endpoint
#print axioms CQC.TwoSignals.best_for_data
