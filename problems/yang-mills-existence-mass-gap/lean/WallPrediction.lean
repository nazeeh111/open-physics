import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebra and a summability comparison for the time-slice estimates.
This file does not construct the Wilson theory or assume an axiom
asserting any covariance, spectral gap or continuum limit.
-/
namespace WallPrediction

open scoped BigOperators

/-- The symmetric spatial polarization for w = e₁ × p in six coordinates.
It is traceless, transverse and has the displayed squared Frobenius norm. -/
theorem transverse (x y z : ℝ) :
    let q := x ^ 2 + y ^ 2 + z ^ 2
    let u := y ^ 2 + z ^ 2
    let a := -u * (q - x ^ 2) / 2
    let b := u * x * y / 2
    let c := u * x * z / 2
    let d := q * z ^ 2 - u * (q - y ^ 2) / 2
    let e := -q * y * z + u * y * z / 2
    let f := q * y ^ 2 - u * (q - z ^ 2) / 2
    a + d + f = 0 ∧
    a * x + b * y + c * z = 0 ∧
    b * x + d * y + e * z = 0 ∧
    c * x + e * y + f * z = 0 ∧
    a ^ 2 + d ^ 2 + f ^ 2 + 2 * (b ^ 2 + c ^ 2 + e ^ 2) = q ^ 2 * u ^ 2 / 2 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- A summable weighted squared error preserves the tested inverse moments.
For a two-sided comparison apply also with x and y interchanged. -/
theorem weighted_transfer (w x y e : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hx : ∀ n, 0 ≤ x n)
    (h : ∀ n, x n ≤ y n + e n)
    (hy : Summable (fun n => w n * (y n)^2))
    (he : Summable (fun n => w n * (e n)^2)) :
    Summable (fun n => w n * (x n)^2) := by
  have ha := hy.add he
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hw n) (sq_nonneg _)) _ (ha.add ha)
  intro n
  have hb : (x n)^2 ≤ (y n + e n)^2 := pow_le_pow_left₀ (hx n) (h n) 2
  have hc : (x n)^2 ≤ (y n)^2 + (e n)^2 + ((y n)^2 + (e n)^2) := by
    linarith only [hb, sq_nonneg (y n - e n)]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left hc (hw n)

/-- Real finite probability version of the conditional score estimate.
The second orthogonality is for the marginal projection of the score. -/
theorem centered_score {ι : Type*} [Fintype ι] (p r d m : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i * r i * m i = 0)
    (h2 : ∑ i, p i * d i * m i = ∑ i, p i * (m i)^2) :
    (∑ i, p i * r i * d i)^2 ≤
      (∑ i, p i * (r i)^2) * ((∑ i, p i * (d i)^2) - ∑ i, p i * (m i)^2) := by
  have h3 : ∑ i, p i * r i * (d i - m i) = ∑ i, p i * r i * d i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, sub_zero]
  have h4 : ∑ i, p i * (d i - m i)^2 =
      (∑ i, p i * (d i)^2) - ∑ i, p i * (m i)^2 := by
    calc
      _ = ∑ i, (p i * (d i)^2 - 2 * (p i * d i * m i) + p i * (m i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2]
        ring
  rw [← h3, ← h4]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  · exact fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  · intro i _
    ring

/-- A half-strip cost. Its terminal coordinate is fixed at zero in use.
The center magnetic term is paid separately. -/
def cost (b : ℝ) (m : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ((u (i+1) - u i)^2 + b^2 * (u (i+1))^2)

/-- Stationarity cancels the cross term on a strip with fixed boundary data.
One additional value u (m+1) can always be defined by the recurrence. -/
theorem strip_stationary (b : ℝ) (m : ℕ) (u r : ℕ → ℝ)
    (hr0 : r 0 = 0) (hrm : r m = 0)
    (rec : ∀ i < m, u (i+2) - u (i+1) = u (i+1) - u i + b^2 * u (i+1)) :
    cost b m (fun i => u i + r i) = cost b m u + cost b m r := by
  let d (i : ℕ) := (u (i+1) - u i) * r i
  have ht : ∑ i ∈ Finset.range m, (d (i+1)-d i) = 0 := by
    rw [Finset.sum_range_sub]
    simp only [d, hr0, hrm, mul_zero, sub_zero]
  have he : cost b m (fun i => u i + r i) =
      cost b m u + cost b m r + 2 * ∑ i ∈ Finset.range m, (d (i+1)-d i) := by
    unfold cost
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    change _ = _ + 2 * ((u (i+2) - u (i+1)) * r (i+1) - (u (i+1)-u i) * r i)
    rw [rec i (Finset.mem_range.mp hi)]
    ring
  rwa [ht, mul_zero, add_zero] at he

/-- Minimality among all real profiles with the same two endpoint values. -/
theorem strip_minimal (b : ℝ) (m : ℕ) (u r : ℕ → ℝ)
    (hr0 : r 0 = 0) (hrm : r m = 0)
    (rec : ∀ i < m, u (i+2) - u (i+1) = u (i+1) - u i + b^2 * u (i+1)) :
    cost b m u ≤ cost b m (fun i => u i + r i) := by
  rw [strip_stationary b m u r hr0 hrm rec]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

#print axioms transverse
#print axioms weighted_transfer
#print axioms centered_score
#print axioms strip_stationary
#print axioms strip_minimal
end WallPrediction
