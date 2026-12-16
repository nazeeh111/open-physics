import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic and order arguments in "A logarithmic lower bound for the
spin-two stress measure in a gapless theory". The local measurement
and spectral disintegration are analytic inputs to the estimates here.
-/
noncomputable section
namespace CurlWeight

theorem iteration_threshold {b : ℝ} (h : b ≤ 1/2^93) :
    2^77 * (32^2+1) * b * 2^10 ≤ 32 := by
  linarith only [h]

theorem gradient_contradiction {p q : ℝ} (hp : 3/4 ≤ p) (hq : q ≤ 1/4)
    (h : p - q ≤ 52 * 2 * (2/2^10)) : False := by
  linarith

/-- Upper bound and minimality for a weighted supremum on a physical cut.
The order is given explicitly, so no compactness or maximizing point
is implicitly assumed. -/
def Cap (W : ℝ → ℝ) (N : ℕ) (a B C : ℝ) : Prop :=
  (∀ x : ℝ, 1 ≤ x → a*x ≤ B → W (a*x) ≤ C*x^N) ∧
  (∀ t : ℝ, (∀ x : ℝ, 1 ≤ x → a*x ≤ B → W (a*x) ≤ t*x^N) → C ≤ t)

theorem near_record {W : ℝ → ℝ} {N : ℕ} {a B C : ℝ}
    (cap : Cap W N a B C) (hc : 0 < C) :
    ∃ x : ℝ, 1 ≤ x ∧ a*x ≤ B ∧ C*x^N/2 < W (a*x) := by
  by_contra! h
  have ht := cap.2 (C/2) (fun x hx hb => by linarith only [h x hx hb])
  linarith only [hc,ht]

theorem shift {W : ℝ → ℝ} {N : ℕ} {a B C D x : ℝ}
    (cap : Cap W N a B C) (sub : Cap W N (a*x) B D) (hx : 1 ≤ x) :
    D ≤ C*x^N := by
  apply sub.2
  intro y hy hb
  rw [mul_assoc] at hb ⊢
  rw [mul_assoc C, ← mul_pow]
  exact cap.1 (x*y) (one_le_mul_of_one_le_of_one_le hx hy) hb

theorem good_tail {W : ℝ → ℝ} {N : ℕ} {a B C x : ℝ}
    (cap : Cap W N a B C) (hx : 1 ≤ x)
    (hn : C*x^N/2 < W (a*x)) (y : ℝ) (hy : 1 ≤ y) (hb : a*x*y ≤ B) :
    W (a*x*y) ≤ 2*y^N * W (a*x) := by
  rw [mul_assoc] at hb ⊢
  have he := cap.1 (x*y) (one_le_mul_of_one_le_of_one_le hx hy) hb
  rw [mul_pow] at he
  have hp : 0 ≤ y := by linarith
  linarith only [he,mul_le_mul_of_nonneg_right hn.le (pow_nonneg hp N)]

theorem floor_at_record {C u a x M : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hx : 1 ≤ x)
    (h : u * a^5 < C) (hn : C*x^6/2 < M) :
    u/2 * (a*x)^5 < M ∧ u/2 * (a*x)^6 < a*M := by
  have hp : 0 < x := by linarith
  have h1 := mul_lt_mul_of_pos_right h (pow_pos hp 6)
  have h2 : u/2 * a^5 * x^6 < M := by linarith only [hn,h1]
  have h3 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ u*a^5*x^5)
  constructor
  · linarith only [h2,h3]
  · linarith only [mul_lt_mul_of_pos_left h2 ha]

/-- A lower bound at the selected record gives a lower bound on
the original vacuum envelope. -/
theorem transfer {V : ℝ → ℝ} {N : ℕ} {a B C F D x M η : ℝ}
    (cap : Cap V N a B F) (sub : Cap V N (a*x) B D) (hx : 1 ≤ x)
    (hn : C*x^N/2 < M) (hη : 0 < η) (localBound : η/2*M ≤ D) :
    η*C/4 < F := by
  have hp : 0 < x := by linarith
  apply lt_of_mul_lt_mul_right _ (pow_pos hp N).le
  linarith only [shift cap sub hx,localBound,mul_lt_mul_of_pos_left hn hη]

/-- The integral estimate supplied for each x gives the bound at the
supremum by minimality. Here r denotes the positive square root of
the integral. -/
theorem resolvent {V : ℝ → ℝ} {N : ℕ} {a B F r d : ℝ}
    (cap : Cap V N a B F)
    (bound : ∀ x : ℝ, 1 ≤ x → a*x ≤ B → V (a*x) ≤ r*(2*x)^N)
    (h : d < F) (hd : 0 ≤ d) : (d/2^N)^2 < r^2 := by
  have hc : F ≤ r*2^N := by
    apply cap.2
    intro x hx hb
    rw [mul_assoc, ← mul_pow]
    exact bound x hx hb
  have hr : d/2^N < r := (div_lt_iff₀ (by positivity)).mpr (h.trans_le hc)
  exact pow_lt_pow_left₀ hr (by positivity) (by decide)

theorem window {h g w : ℝ} (h1 : 4*h*g ≤ w*8/693) :
    (693/2)*h*g ≤ w := by
  linarith only [h1]

/-- Input h = pi^2 * gamma, t = log(B^2 / u). The scale
v = B sqrt(u) loses half the logarithm. The other terms enter e. -/
theorem logarithmic {h t I e : ℝ} (ht : 0 < t)
    (h1 : 4*h*(t/2) ≤ (2/3465)*I + e) :
    3465*h - (3465/2)*e/t ≤ I/t := by
  rw [← sub_le_iff_le_add] at h1
  rw [sub_le_iff_le_add, ←add_div, le_div_iff₀ ht]
  linarith only [h1]

#print axioms iteration_threshold
#print axioms gradient_contradiction
#print axioms near_record
#print axioms shift
#print axioms good_tail
#print axioms floor_at_record
#print axioms transfer
#print axioms resolvent
#print axioms window
#print axioms logarithmic
end CurlWeight
