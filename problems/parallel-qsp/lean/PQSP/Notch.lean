import PQSP.Serial

/-! Lower bound for every finite exact serial expansion with a free
constant and up to twice the charged degree. -/
noncomputable section
namespace PQSP.Serial
open Polynomial Finset

def target (t x : ℝ) : ℝ := x * ((2*x^2-1+t)/(1+t))^4

lemma divide_phi (f : ℝ → ℝ) (a : ℝ) :
    phi (fun x => (f x)/a) = phi f / a := by
  unfold phi part
  ring

set_option maxHeartbeats 2500000 in
lemma target_lower (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/9) :
    (347:ℝ)/200 < phi (target t) := by
  have hform : target t = fun x => x*(2*x^2-1+t)^4 / (1+t)^4 := by
    funext x
    rw [target,div_pow,mul_div_assoc]
  rw [hform,divide_phi,lt_div_iff₀ (by positivity)]
  unfold phi part
  have h2 := pow_le_pow_left₀ ht hu 2
  have h3 := pow_le_pow_left₀ ht hu 3
  have h4 := pow_le_pow_left₀ ht hu 4
  linarith only [hu,h2,h3,h4]

end PQSP.Serial

namespace PQSP
open Polynomial Finset

/-- A simultaneous lower bound for one-copy polynomial mixtures on
the entire quadratic-filter family. No bound on the largest degree. -/
theorem serial_notch_lower {ι : Type*} [Fintype ι] (t : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 1/9) (d : ι → ℕ) (P : ι → ℝ[X]) (a : ι → ℝ) (c : ℝ)
    (hdeg : ∀ i, (P i).natDegree ≤ 2*d i)
    (hnorm : ∀ i, ∀ x : ℝ, |x| ≤ 1 → |(P i).eval x| ≤ 1)
    (hid : ∀ x : ℝ, x * ((2*x^2-1+t)/(1+t))^4 = c + ∑ i, a i * (P i).eval x) :
    (347:ℝ)/200 < ∑ i, |a i| * Real.sqrt (1+(d i:ℝ)) := by
  have he : Serial.target t = fun x => c + ∑ i, a i * (P i).eval x :=
    funext hid
  have h := Serial.target_lower t ht hu
  rw [he, Serial.phi_mixture] at h
  refine lt_of_lt_of_le h (sum_le_sum fun i _ => ?_)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Serial.phi_bound _ _ (hdeg i) (hnorm i)) (abs_nonneg _)

end PQSP
