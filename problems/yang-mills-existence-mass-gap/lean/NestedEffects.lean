import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar implications in "Local measurements at bounded energy and a
translation criterion for a spectral gap". The point forms, locality,
charge law, analytic estimates and spectral theorem are not formalized.
-/
noncomputable section
namespace NestedEffects
open Filter
open scoped Topology

/-- The block balance after polar truncation and spatial averaging. -/
theorem block_balance {B W R T Λ C D : ℝ} (hb : 0 < B)
    (ht : T = D*R^3*Λ^2/B^2) (hl : Λ = 100*W^2/B)
    (hg : B ≤ C*T*R^4*W^2) :
    B^5 ≤ 10000*C*D*R^7*W^6 := by
  rw [ht,hl] at hg
  field_simp at hg
  rw [le_div_iff₀ (by positivity)] at hg
  linarith only [hg]

/-- In the paper take r = 2^32 after coarsening the original recurrence. -/
theorem decay (m : ℕ → ℝ) {C r b : ℝ}
    (hc : 0 ≤ C) (hr : 1 < r) (hb : 0 ≤ b)
    (hm : ∀ j, 0 ≤ m j) (init : m 0 ≤ 32*b)
    (step : ∀ j, m (j+1)^5 ≤ C*r^j*(m j+b/r^j)^6)
    (small : C*33^6*b*r^5 ≤ 32^5) (j : ℕ) :
    m j ≤ 32*b/r^j := by
  have rp : 0 < r := by linarith
  induction j with
  | zero => simpa using init
  | succ j ih =>
    have h1 := pow_le_pow_left₀ (add_nonneg (hm j) (by positivity : 0 ≤ b/r^j))
      (add_le_add_right ih (b/r^j)) 6
    have hx : m (j+1)^5 ≤ (32*b/r^(j+1))^5 := by
      calc
        m (j+1)^5 ≤ C*r^j*(m j+b/r^j)^6 := step j
        _ ≤ C*r^j*(32*b/r^j+b/r^j)^6 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C*33^6*b*r^5)*b^5/(r^(j+1))^5 := by
          rw [pow_succ]
          field_simp
          ring
        _ ≤ (32:ℝ)^5*b^5/(r^(j+1))^5 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right small (by positivity))
            (by positivity)
        _ = (32*b/r^(j+1))^5 := by rw [div_pow,mul_pow]
    by_contra! h
    exact (not_lt_of_ge hx) (pow_lt_pow_left₀ h (by positivity) (by decide))

theorem compressed_zero (m : ℕ → ℝ) {C r b x : ℝ}
    (hc : 0 ≤ C) (hr : 1 < r) (hb : 0 ≤ b)
    (hm : ∀ j, 0 ≤ m j) (init : m 0 ≤ 32*b)
    (step : ∀ j, m (j+1)^5 ≤ C*r^j*(m j+b/r^j)^6)
    (small : C*33^6*b*r^5 ≤ 32^5) (hx : 0 ≤ x) (bound : ∀ j, x ≤ m j) :
    x = 0 := by
  have hl : Tendsto (fun j : ℕ => 32*b/r^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hr)
  exact le_antisymm (ge_of_tendsto' hl (fun j => (bound j).trans
    (decay m hc hr hb hm init step small j))) hx

/-- Removing the harmless slack from the ordered-level operator comparison. -/
theorem level {p q u v ε : ℝ} (hp : u^2 ≤ p) (hq : v^2 ≤ q)
    (hx : p ≤ u*v + ε) : p ≤ q + 2*ε := by
  linarith only [hp,hq,hx,sq_nonneg (u-v)]

/-- With r = t^3, an amplified ball of radius h ≥ K*t^4 and n ≥ t/2
    contradicts the gradient inequality when K is large. -/
theorem detector_contradiction {t n h K C : ℝ}
    (ht : 0 < t) (hn : t ≤ 2*n) (hk : 0 ≤ K)
    (hh : K*t^4 ≤ h) (hC : 4*C < K)
    (grad : h*n^2 ≤ C*(t^3)^2) : False := by
  have hb : t^2 ≤ 4*n^2 := by
    linarith only [pow_le_pow_left₀ ht.le hn 2]
  have h1 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ K*t^4)
  have h2 := mul_le_mul_of_nonneg_right hh (sq_nonneg n)
  have h3 := mul_lt_mul_of_pos_right hC (by positivity : 0 < t^6)
  linarith only [grad,h1,h2,h3]

/-- The comparison between adjacent scales in the fifth-power weight. -/
theorem fifth_increment {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u+v)^5 - u^5 ≤ 40*u^4*v + 40*v^5 := by
  have h1 : (u+v)^4 ≤ 8*(u^4+v^4) := by
    linarith only [sq_nonneg ((u-v)^2),sq_nonneg (u^2-v^2)]
  have h2 := mul_le_mul_of_nonneg_right h1 hv
  have h3 : 0 ≤ 10*u^3*v^2 + 20*u^2*v^3 + 15*u*v^4 + 4*v^5 := by
    positivity
  linarith only [h2,h3]

#print axioms block_balance
#print axioms decay
#print axioms compressed_zero
#print axioms level
#print axioms detector_contradiction
#print axioms fifth_increment

end NestedEffects
