import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite estimates and variable-coefficient transport in
"Wilson observations at fixed physical separation and the space of
degree-four fields". No gauge measure, posterior comparison,
disintegration, reconstruction or positive mass is postulated.
-/
namespace PhysicalShells
open Finset

/-- Count path costs from an incidence bound for each link.
The edge and path types need not coincide. -/
theorem path_cost {ι κ : Type*} (a : Finset ι) (b : Finset κ)
    (p : ι → κ → ℝ) (u : κ → ℝ) (M : ℝ) (hu : ∀ k ∈ b, 0 ≤ u k)
    (hm : ∀ k ∈ b, ∑ i ∈ a, p i k ≤ M) :
    ∑ i ∈ a, ∑ k ∈ b, p i k * u k ≤ M * ∑ k ∈ b, u k := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm k hk) (hu k hk)

/-- Cancellation in the one-site comparison is linear in the local error. -/
theorem frame_deviation (d e : ℝ) (he : 0 ≤ e)
    (h : d^2 / 2 ≤ 2 * d * e) : d ≤ 4 * e := by
  by_contra! hlt
  have hd : 0 < d := by linarith
  linarith only [h, mul_lt_mul_of_pos_left hlt hd]

theorem ambient_mean (D a e : ℝ)
    (ha : a ≤ e) (hD : D ≤ a+e) : D ≤ 2*e := by linarith

/-- A core with arbitrary terminal diameter, after n contractions. -/
theorem core (n : ℕ) (x : ℕ → ℝ) (e : ℝ) (he : 0 ≤ e)
    (step : ∀ i < n, x i ≤ x (i+1)/2 + e) :
    x 0 ≤ 2*e + (1/2:ℝ)^n * x n := by
  have hsum : x 0 ≤ 2*e - 2*e*(1/2:ℝ)^n + (1/2:ℝ)^n*x n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have g := ih fun j hj => step j (Nat.lt_succ_of_lt hj)
      have g' := mul_le_mul_of_nonneg_left (step n (Nat.lt_succ_self n))
        (by positivity : 0 ≤ (1/2:ℝ)^n)
      rw [pow_succ]
      linarith only [g, g']
  have hn : 0 ≤ e*(1/2:ℝ)^n := by positivity
  linarith only [hsum, hn]

/-- Retain every residual copy but only a constant fraction of
current charges in a chessboard argument. -/
theorem orientation (copies charged p residual : ℝ)
    (hc : 0 < copies) (hk : copies ≤ 16*charged) (hp : 0 ≤ p) :
    residual+p/16 ≤ (copies*residual + charged*p)/copies := by
  rw [le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_right hk hp]

theorem reset_cost (u m s p : ℝ)
    (hs : 0 < s) (hu : u ≤ m*s) (hp : 0 ≤ p) :
    u*p/s ≤ m*p := by
  rw [div_le_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right hu hp]

/-- One step backwards from a bound on the next coefficient. -/
theorem backward_step (x y z t h c a d : ℝ)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hsmall : d*h^2 ≤ 1/4) (hc : d ≤ c/2)
    (hy : y = a*x + h*z) (ht : t ≤ d*y)
    (hinv : z ≤ h*(t+c*a*x)) :
    z ≤ 2*h*c*a*x ∧ y ≤ (1+2*h^2*c)*a*x := by
  have hu : z ≤ 2*h*c*a*x := by
    rw [hy] at ht
    have h1 := mul_le_mul_of_nonneg_left ht hh
    have h2 := mul_le_mul_of_nonneg_right hsmall hz
    have h3 := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ h*a*x by positivity)
    linarith only [hinv,h1,h2,h3]
  refine ⟨hu, ?_⟩
  rw [hy]
  linarith only [mul_le_mul_of_nonneg_left hu hh]

/-- Fast propagation when the terminal leading coefficient vanishes.
The smallness inequalities are precisely the scalar conditions needed
for the argument. They allow variable scale ratios. -/
theorem fast_transport (n : ℕ) (x z h a : ℕ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hz : ∀ j, 0 ≤ z j)
    (hh : ∀ j, 0 ≤ h j) (ha : ∀ j, 0 ≤ a j)
    (hs : ∀ j < n, (2*h (j+1)*h (j+2)*a (j+1))*(h j)^2 ≤ 1/4)
    (hc : ∀ j < n, 2*h (j+1)*h (j+2)*a (j+1) ≤ h (j+1)/2)
    (hy : ∀ j < n, x (j+1) = a j*x j + h j*z j)
    (hinv : ∀ j < n, z j ≤ h j*(z (j+1)+h (j+1)*a j*x j))
    (zero : z n = 0) :
    (∀ j ≤ n, z j ≤ 2*h j*h (j+1)*a j*x j) ∧
    x n ≤ x 0 * ∏ j ∈ range n, ((1+2*(h j)^2*h (j+1))*a j) := by
  have hb : ∀ j ≤ n, z j ≤ 2*h j*h (j+1)*a j*x j := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (hh n)) (hh _)) (ha n)) (hx n)
    | of_succ j hj ih =>
      exact (backward_step _ _ _ _ _ _ _ _ (hx j) (hz j)
        (hh j) (ha j) (hs j hj) (hc j hj) (hy j hj) ih (hinv j hj)).1
  refine ⟨hb, ?_⟩
  suffices ∀ k ≤ n, x k ≤ x 0 * ∏ j ∈ range k, ((1+2*(h j)^2*h (j+1))*a j) from
    this n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := hk
    have hkp : 0 ≤ (1+2*(h k)^2*h (k+1))*a k := by
      have ht := hh (k+1)
      have hu := ha k
      positivity
    rw [prod_range_succ, ← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih hk'.le) hkp)
    rw [hy k hk']
    linarith only [mul_le_mul_of_nonneg_left (hb k hk'.le) (hh k)]

/-- Forward invariant cone for the accumulated error. -/
theorem forward_step (x y z t a h c w v : ℝ)
    (hz : 0 ≤ z) (ha : 0 ≤ a) (hh : 0 < h)
    (hc : 0 ≤ c)
    (h1 : a*w ≤ h) (h2 : 2*h*c*a*w ≤ 1) (h3 : 4*h^2 ≤ v)
    (hx : x ≤ w*z) (hy : y = a*x+h*z)
    (hinv : z ≤ h*(t+c*a*x)) :
    z/(2*h) ≤ t ∧ y ≤ v*t := by
  have hu : z/(2*h) ≤ t := by
    rw [div_le_iff₀ (by positivity : 0 < 2*h)]
    have hg := mul_le_mul_of_nonneg_left hx (show 0 ≤ h*c*a by positivity)
    linarith only [hinv,hg,mul_le_mul_of_nonneg_right h2 hz]
  refine ⟨hu, ?_⟩
  have ht : 0 ≤ t := le_trans (by positivity) hu
  rw [hy]
  have hz' := (div_le_iff₀ (by positivity : 0 < 2*h)).mp hu
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_right h1 hz,
    mul_le_mul_of_nonneg_left hz' hh.le, mul_le_mul_of_nonneg_right h3 ht]

/-- In the physical regime one may take w j = 4*(h j)^4. -/
theorem forward_transport (n : ℕ) (x z h a w : ℕ → ℝ)
    (hz : ∀ j, 0 ≤ z j) (hh : ∀ j, 0 < h j)
    (ha : ∀ j, 0 ≤ a j)
    (one : x 0 ≤ w 0*z 0)
    (h1 : ∀ j < n, a j*w j ≤ h j)
    (h2 : ∀ j < n, 2*h j*h (j+1)*a j*w j ≤ 1)
    (h3 : ∀ j < n, 4*(h j)^2 ≤ w (j+1))
    (hy : ∀ j < n, x (j+1) = a j*x j + h j*z j)
    (hinv : ∀ j < n, z j ≤ h j*(z (j+1)+h (j+1)*a j*x j)) :
    (∀ j ≤ n, x j ≤ w j*z j) ∧
    z 0 ≤ z n * ∏ j ∈ range n, 2*h j := by
  have hb : ∀ j ≤ n, x j ≤ w j*z j := by
    intro j hj
    induction j with
    | zero => exact one
    | succ j ih =>
      have hj' : j < n := hj
      exact (forward_step _ _ _ _ _ _ _ _ _ (hz j) (ha j)
        (hh j) (hh (j+1)).le (h1 j hj') (h2 j hj') (h3 j hj')
        (ih hj'.le) (hy j hj') (hinv j hj')).2
  refine ⟨hb, ?_⟩
  suffices ∀ k ≤ n, z 0 ≤ z k * ∏ j ∈ range k, 2*h j from this n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := hk
    have hu := (forward_step _ _ _ _ _ _ _ _ _ (hz k) (ha k)
      (hh k) (hh (k+1)).le (h1 k hk') (h2 k hk') (h3 k hk')
      (hb k hk'.le) (hy k hk') (hinv k hk')).1
    have hpos : 0 ≤ ∏ j ∈ range k, 2*h j :=
      prod_nonneg fun j _ => mul_nonneg (by norm_num) (hh j).le
    have hu' := (div_le_iff₀ (by have := hh k; positivity : 0 < 2*h k)).mp hu
    rw [prod_range_succ]
    refine (ih hk'.le).trans ?_
    convert mul_le_mul_of_nonneg_right hu' hpos using 1
    ring

/-- A part of the bounded-energy window remains visible
after the heat comparison. -/
theorem finite_energy (lower upper tail factor full near : ℝ)
    (hf : 0 ≤ factor) (hl : lower ≤ full)
    (hu : near ≤ upper) (ht : tail ≤ factor*near)
    (hs : factor*upper ≤ lower/2) :
    lower/2 ≤ full-tail := by
  linarith only [hl,ht,hs,mul_le_mul_of_nonneg_left hu hf]

theorem centered_gram (v x y t : ℝ) (hy : 0 ≤ y)
    (h : t = v*x + (1-v)*y) (hw : v ≤ 1) :
    v*x ≤ t := by
  linarith only [h, mul_nonneg (sub_nonneg.mpr hw) hy]

/-- A fixed positive tilt, however small, gives membership after
sending the retained resolution to infinity. -/
theorem fixed_tilt (v d : ℝ) (hv : 0 < v) (hd : 0 ≤ d)
    (h : ∀ n : ℕ, v*d ≤ (1/2:ℝ)^n) : d = 0 := by
  by_contra hn
  have hp : 0 < v*d := mul_pos hv (lt_of_le_of_ne hd (Ne.symm hn))
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1/2:ℝ)<1)
  exact (not_lt_of_ge (h n)) hn'

/-- Pointwise invertibility prevents a collapsed last channel. -/
theorem middle (m error : ℝ) (hm : 0 < m) (he : error ≤ m/2) :
    0 < m - error := by linarith

/-- Scalar pivot division in a Schur comparison. -/
theorem schur_error (a b c d : ℝ) (ha : a ≠ 0) :
    (d-c*b/a)*a = d*a - c*b := by
  field_simp

/-- If the middle law interchanges the suppressed and leading directions,
entrywise rank-one error cannot be quadratic in the small number e. -/
theorem singular_center (a b c d e r : ℝ)
    (ha : |a| ≤ r) (hd : |d| ≤ r) (hb : |b-e| ≤ r) (hc : |c-e| ≤ r)
    (hrank : a*d = b*c) :
    e/2 ≤ r := by
  by_contra! hx
  have hr := le_trans (abs_nonneg a) ha
  have hb' : r < b := by linarith only [hx,(abs_le.mp hb).1]
  have hc' : r < c := by linarith only [hx,(abs_le.mp hc).1]
  have hbc : r*r < b*c :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb'.le hr)
      (mul_lt_mul_of_pos_left hc' (hr.trans_lt hb'))
  have had : a*d ≤ r*r := by
    calc
      a*d ≤ |a*d| := le_abs_self _
      _ = |a| * |d| := abs_mul _ _
      _ ≤ r*r := mul_le_mul ha hd (abs_nonneg _) hr
  linarith only [hrank,hbc,had]

/-- Two-state persistent rare-event comparison at one reset probability. -/
theorem rare_survival (p : ℝ) (hp : 0 < p) (hs : p < 1/16) :
    (4*p)^2 < p := by
  linarith only [mul_lt_mul_of_pos_right hs hp]

/-- Sharp factor on translating a summable geometric tail of discrepancies. -/
theorem angle_tail (n : ℕ) (d : ℕ → ℝ) (a : ℝ)
    (h : ∀ j < n, |d (j+1)-d j| ≤ a*(1/2:ℝ)^j) :
    |d n-d 0| ≤ 2*a*(1-(1/2:ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have h2 := h n (Nat.lt_succ_self n)
    rw [pow_succ, abs_le]
    rcases abs_le.mp h1 with ⟨h11,h12⟩
    rcases abs_le.mp h2 with ⟨h21,h22⟩
    constructor <;> linarith only [h11,h12,h21,h22]

#print axioms path_cost
#print axioms frame_deviation
#print axioms ambient_mean
#print axioms core
#print axioms orientation
#print axioms reset_cost
#print axioms backward_step
#print axioms fast_transport
#print axioms forward_step
#print axioms forward_transport
#print axioms finite_energy
#print axioms centered_gram
#print axioms fixed_tilt
#print axioms middle
#print axioms schur_error
#print axioms singular_center
#print axioms rare_survival
#print axioms angle_tail

end PhysicalShells
