import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar parts of "A virial obstruction to a gapless stress spectrum".
The geometric version of the record-scale argument uses u n = U(K^n),
a = K^σ and d = K^(σ/2). The remaining lemmas keep the lower energy
bound, light-cone continuation and trace estimate as separate inputs.
-/
namespace VirialSample

/-- A lower geometric growth estimate forces arbitrarily late
one-step gains by any smaller positive factor. -/
theorem records (u : ℕ → ℝ) (a c d : ℝ)
    (hd : 0 < d) (ha : d < a) (hc : 0 < c)
    (N : ℕ) (h : ∀ n ≥ N, c * a ^ n ≤ u n) :
    ∃ n ≥ N, d * u n ≤ u (n+1) := by
  by_contra! hbad
  have hpos : 0 < a := hd.trans ha
  have aux : ∀ j : ℕ, u (N+j) ≤ d ^ j * u N := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        u (N+j+1) ≤ d * u (N+j) := (hbad (N+j) (Nat.le_add_right _ _)).le
        _ ≤ d * (d ^ j * u N) := mul_le_mul_of_nonneg_left ih hd.le
        _ = d ^ (j+1) * u N := by rw [pow_succ]; ring
  have r : 1 < a/d := (one_lt_div hd).mpr ha
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (u N / (c * a ^ N)) r
  rw [div_pow] at hj
  have hi := (div_lt_div_iff₀ (show 0 < c * a ^ N by positivity)
    (pow_pos hd j)).mp hj
  have lo := (h (N+j) (Nat.le_add_right _ _)).trans (aux j)
  rw [pow_add] at lo
  linarith only [hi, lo]

theorem secant (K h p U V d : ℝ) (hK : 1 < K)
    (record : d * U ≤ V) (slope : V - U ≤ (K*h-h)*p) :
    (d-1)/(K-1)*U ≤ h*p := by
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by linarith : 0 < K-1)).mpr
  linarith only [slope,record]

/-- After symmetrizing time, the shifted quadratic contribution
is independent of the zeroth, first and central second moments. -/
theorem cancellation (t b p J L : ℝ) :
    let m := fun s => J + L*s + p*s^2
    (b-1)^2*p + m t - (m (t+b) + m (t-b))/2 = (1-2*b)*p := by
  dsimp only
  ring

/-- Algebra of the two cutoff radii and the central time profile. -/
theorem exterior (B b r t : ℝ) (hB : B + 4 < b)
    (hr : b - 3/2 ≤ r) (ht : |t| ≤ b + 1/8) :
    B ≤ r ∧ |t| ≤ r + 2 := by
  constructor <;> linarith

/-- One scale where both errors are small relative to the mean energy
excludes a lower bound with the specified strict margin. -/
theorem incompatible (p b l z e : ℝ) (hp : 0 < p) (hl : l < 2*b-1)
    (small : 4*e ≤ (2*b-1-l)*p)
    (sample : |z - (1-2*b)*p| ≤ e)
    (lower : -l*p - e ≤ z) : False := by
  have pos : 0 < (2*b-1-l)*p := mul_pos (sub_pos.mpr hl) hp
  have neg : (2*b-1-l)*p ≤ 2*e := by linarith only [lower,(abs_le.mp sample).2]
  linarith only [pos,neg,small]

#print axioms records
#print axioms secant
#print axioms cancellation
#print axioms exterior
#print axioms incompatible

end VirialSample
