import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A real power series with one sign change after its constant term. -/
noncomputable section
namespace CQC.Lift

theorem first_negative {a : ℕ → ℝ}
    (h : ∀ i j : ℕ, i ≤ j → a i < 0 → a j ≤ 0)
    (hex : ∃ i, a i < 0) :
    ∃ k : ℕ, (∀ i : ℕ, i < k → 0 ≤ a i) ∧ (∀ i : ℕ, k ≤ i → a i ≤ 0) := by
  classical
  refine ⟨Nat.find hex, fun i hi => ?_, fun i hi => h _ _ hi (Nat.find_spec hex)⟩
  exact not_lt.mp (Nat.find_min hex hi)

theorem scaled_term {a : ℕ → ℝ} {t R : ℝ} {k : ℕ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hR : 0 ≤ R)
    (h₁ : ∀ i, i < k → 0 ≤ a i)
    (h₂ : ∀ i, k ≤ i → a i ≤ 0) (j : ℕ) :
    t^(k+1) * (a j * R^(j+1)) ≤ a j * (t*R)^(j+1) := by
  rw [mul_pow, show a j * (t^(j+1) * R^(j+1)) = t^(j+1)*(a j*R^(j+1)) by ring]
  rcases lt_or_ge j k with h|h
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht' (Nat.succ_le_succ h.le))
      (mul_nonneg (h₁ _ h) (pow_nonneg hR _))
  · exact mul_le_mul_of_nonpos_right (pow_le_pow_of_le_one ht ht' (Nat.succ_le_succ h))
      (mul_nonpos_of_nonpos_of_nonneg (h₂ _ h) (pow_nonneg hR _))

theorem one_turn {a : ℕ → ℝ} {c lo hi R t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hR : 0 ≤ R)
    (h : ∀ i j : ℕ, i ≤ j → a i < 0 → a j ≤ 0)
    (hs : HasSum (fun i => a i * (t*R)^(i+1)) (lo-c))
    (hr : HasSum (fun i => a i * R^(i+1)) (hi-c))
    (hc : 0 < c) (hb : 0 < hi) : 0 < lo := by
  by_cases hh : ∃ i, a i < 0
  · obtain ⟨k,h₁,h₂⟩ := first_negative h hh
    have hm := hasSum_le (scaled_term ht ht' hR h₁ h₂) (hr.mul_left (t^(k+1))) hs
    have hu : t^(k+1) ≤ 1 := pow_le_one₀ ht ht'
    rcases le_total c hi with hx | hx
    · linarith only [hc,hm,mul_nonneg (pow_nonneg ht (k+1)) (sub_nonneg.mpr hx)]
    · linarith only [hb,hm,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (sub_nonpos.mpr hx)]
  · have h₁ : ∀ i, 0 ≤ a i := fun i => not_lt.mp (fun g => hh ⟨i,g⟩)
    have hp : 0 ≤ lo-c := hasSum_le (fun i => mul_nonneg (h₁ i)
      (pow_nonneg (mul_nonneg ht hR) _)) hasSum_zero hs
    linarith

theorem one_turn_interval {a : ℕ → ℝ} {c lo hi R s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ R) (hR : 0 < R)
    (h : ∀ i j : ℕ, i ≤ j → a i < 0 → a j ≤ 0)
    (hs : HasSum (fun i => a i * s^(i+1)) (lo-c))
    (hr : HasSum (fun i => a i * R^(i+1)) (hi-c))
    (hc : 0 < c) (hb : 0 < hi) : 0 < lo := by
  refine one_turn (div_nonneg hs₀ hR.le) ((div_le_one hR).mpr hs₁) hR.le h ?_ hr hc hb
  rwa [div_mul_cancel₀ _ hR.ne']

theorem normalized {a b f : ℕ → ℝ} (hf : ∀ n, 0 < f n)
    (he : ∀ n, f n * a n = b n) (hb : Antitone b) :
    ∀ i j : ℕ, i ≤ j → a i < 0 → a j ≤ 0 := by
  intro i j hij hi
  have h := hb hij
  rw [← he,← he] at h
  exact nonpos_of_mul_nonpos_right (h.trans (mul_nonpos_of_nonneg_of_nonpos
    (hf i).le hi.le)) (hf j)

end CQC.Lift
