import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Successive differences of raw correlations, and propagation through
a positive phase average. A positive spectral atom at zero is allowed. -/

noncomputable section
namespace YangMills.Ratios

def Raw (c : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  r * c n + c (n+2) - (1+r) * c (n+1)

def Dec (c : ℕ → ℝ) (n : ℕ) := c n - c (n+1)

def LogConvex (d : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ d i) ∧ ∀ i, (d (i+1)) ^ 2 ≤ d i * d (i+2)

theorem sign_iff (c : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    0 ≤ Raw c r n ↔ Dec c (n+1) ≤ r * Dec c n := by
  unfold Raw Dec
  constructor <;> intro h <;> linarith

/-- A violating ratio persists. This includes the case of zero moments. -/
theorem propagate {d : ℕ → ℝ} (hc : LogConvex d) {q : ℝ}
    {i : ℕ} (h : q * d i ≤ d (i+1)) : q * d (i+1) ≤ d (i+2) := by
  rcases (hc.1 i).eq_or_lt with hi | hi
  · have hz : d (i+1) = 0 := by
      have a := hc.2 i
      rw [← hi, zero_mul] at a
      nlinarith only [a]
    rw [hz, mul_zero]
    exact hc.1 _
  apply le_of_mul_le_mul_left _ hi
  calc
    d i * (q * d (i+1)) = (q * d i) * d (i+1) := by ring
    _ ≤ d (i+1) * d (i+1) := mul_le_mul_of_nonneg_right h (hc.1 _)
    _ ≤ _ := by simpa only [pow_two] using hc.2 i

theorem growth {d : ℕ → ℝ} (hc : LogConvex d) {q : ℝ} (hq : 0 ≤ q)
    (h : q * d 0 ≤ d 1) (n : ℕ) : q^n * d 0 ≤ d n ∧ q * d n ≤ d (n+1) := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using And.intro (le_refl (d 0)) h
  | succ n ih =>
    constructor
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.1 hq).trans ih.2
    · exact propagate hc ih.2

theorem incompatible {r q a b : ℝ} (hr : 0 < r) (hq : r < q) (ha : 0 < a)
    (h : ∀ n : ℕ, q^n * a ≤ r^n * b) : False := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b / a) ((one_lt_div hr).mpr hq)
  rw [div_pow] at hn
  have h' := (div_lt_div_iff₀ ha (pow_pos hr n)).mp hn
  linarith only [h',h n]

theorem ratio_of_bound {c : ℕ → ℝ} (hc : LogConvex c) {r b : ℝ} (hr : 0 < r)
    (h : ∀ n, c n ≤ r^n * b) : c 1 ≤ r * c 0 := by
  by_contra! hbad
  have hp : 0 < c 0 := by
    rcases (hc.1 0).eq_or_lt with he | he
    · have hh := hc.2 0
      rw [← he, zero_mul] at hh
      rw [← he, mul_zero] at hbad
      exact False.elim ((not_lt_of_ge hh) (sq_pos_of_pos hbad))
    · exact he
  let q := c 1 / c 0
  have hq : r < q := (lt_div_iff₀ hp).mpr hbad
  have hx : q * c 0 ≤ c 1 := le_of_eq (div_mul_cancel₀ _ hp.ne')
  exact incompatible hr hq hp (fun n => (growth hc (hr.trans hq).le hx n).1.trans (h n))

theorem raw_of_covariance_bound {c : ℕ → ℝ} (hc : LogConvex c)
    {r b m : ℝ} (hr : 0 < r) (hr' : r < 1) (h : ∀ n, c n ≤ r^n * b) :
    0 ≤ Raw (fun n => m + c n) r 0 := by
  have h1 := ratio_of_bound hc hr h
  have h2 := hc.2 0
  change (c 1)^2 ≤ c 0 * c 2 at h2
  have h3 : c 1 ≤ c 0 := h1.trans (mul_le_of_le_one_left (hc.1 _) hr'.le)
  unfold Raw
  change 0 ≤ r * (m + c 0) + (m + c 2) - (1+r) * (m + c 1)
  rcases (hc.1 0).eq_or_lt with hn | hn
  · have he : c 1 = 0 := by linarith only [hn,h3,hc.1 1]
    rw [← hn,he]
    linarith only [hc.1 2]
  · apply le_of_mul_le_mul_left _ hn
    nlinarith only [h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3)]

/-- A positive full-support average on continuous functions. Only its
order and nonnegative homogeneity are used below. -/
structure Average (Z : Type*) [TopologicalSpace Z] where
  val : (Z → ℝ) → ℝ
  mono : ∀ f g, Continuous f → Continuous g → (∀ z, f z ≤ g z) → val f ≤ val g
  scale : ∀ a f, 0 ≤ a → Continuous f → val (fun z => a * f z) = a * val f
  strict : ∀ f, Continuous f → (∀ z, 0 ≤ f z) → ∀ z, 0 < f z → 0 < val f

/-- The phase law can have no atoms at all. One never divides by the
probability of a selected phase. -/
theorem phase_bound {Z : Type*} [TopologicalSpace Z] (L : Average Z)
    (d : ℕ → Z → ℝ) (ct : ∀ n, Continuous (d n))
    (hc : ∀ z, LogConvex (fun n => d n z))
    {r b : ℝ} (hr : 0 < r) (bound : ∀ n, L.val (d n) ≤ r^n * b)
    (z : Z) : d 1 z ≤ r * d 0 z := by
  by_contra! bad
  obtain ⟨q, hq, ht⟩ : ∃ q : ℝ, r < q ∧ q * d 0 z < d 1 z := by
    rcases ((hc z).1 0).eq_or_lt with he | he
    · refine ⟨r+1, by linarith, ?_⟩
      change 0 = d 0 z at he
      rw [← he, mul_zero] at bad ⊢
      exact bad
    · obtain ⟨q,h1,h2⟩ := exists_between ((lt_div_iff₀ he).mpr bad)
      exact ⟨q,h1,(lt_div_iff₀ he).mp h2⟩
  let w : Z → ℝ := fun y => max (d 1 y - q * d 0 y) 0
  have hw : Continuous w :=
    ((ct 1).sub (continuous_const.mul (ct 0))).max continuous_const
  have hp : 0 < L.val w :=
    L.strict w hw (fun _ => le_max_right _ _) z ((sub_pos.mpr ht).trans_le (le_max_left _ _))
  apply incompatible hr hq hp (b := r*b)
  intro n
  have hq0 := (hr.trans hq).le
  have hlow : ∀ y, q ^ n * w y ≤ d (n+1) y := by
    intro y
    by_cases h : d 1 y ≤ q * d 0 y
    · dsimp [w]
      rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
      exact (hc y).1 _
    · have hpos := not_le.mp h
      have hw' : w y ≤ d 1 y := max_le (sub_le_self _ (mul_nonneg hq0 ((hc y).1 0))) ((hc y).1 1)
      have hc' : LogConvex (fun k => d (k+1) y) := ⟨fun k => (hc y).1 _, fun k => (hc y).2 (k+1)⟩
      have h' := propagate (hc y) (i := 0) hpos.le
      exact (mul_le_mul_of_nonneg_left hw' (pow_nonneg hq0 _)).trans (growth hc' hq0 h' n).1
  rw [← L.scale _ w (pow_nonneg hq0 n) hw, ← mul_assoc, ← pow_succ]
  exact (L.mono _ _ (continuous_const.mul hw) (ct _) hlow).trans (bound _)

def small (n : ℕ) : ℝ :=
  (1/3)*((1/8:ℝ)^n + (1/4:ℝ)^n + (3/8:ℝ)^n)

def hidden (n : ℕ) : ℝ :=
  (1/3-11/100)*(1/8:ℝ)^n + (1/3+25/100)*(1/4:ℝ)^n +
    (1/3-17/100)*(3/8:ℝ)^n + (3/100)/(n+1:ℝ)

/-- The last term is the moment of a uniform transfer variable on [0,1].
The exact rational observations are equal, but a later shift fails. -/
theorem same_three :
    small 0 = hidden 0 ∧ small 1 = hidden 1 ∧ small 2 = hidden 2 ∧
    0 < Raw hidden (1/2) 0 ∧ Raw hidden (1/2) 6 < 0 := by
  norm_num [small, hidden, Raw]

end YangMills.Ratios
