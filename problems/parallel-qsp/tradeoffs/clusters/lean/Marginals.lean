import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allocation with nondecreasing marginal costs

A table leaves c i empty places in slot i. The count x i says how many
of those places go to the second of two sites. We minimize the sum of
the row costs subject to these capacities and a prescribed total m.

A marginal is indexed by the number already taken. Thus marginal
number zero is the cost of the first copy. Values outside the
capacity need not agree with any extension of the row cost.
-/

noncomputable section
open Finset

namespace Marginals

abbrev Plan (k : ℕ) := Fin k → ℕ
abbrev Rows (k : ℕ) := Fin k → ℕ → ℝ

variable {k m : ℕ} {c x y : Plan k} {f : Rows k} {E ε : ℝ}

structure Valid (c : Plan k) (m : ℕ) (x : Plan k) : Prop where
  room : ∀ i, x i ≤ c i
  total : (∑ i, x i) = m

def cost (f : Rows k) (x : Plan k) : ℝ := ∑ i, f i (x i)

def marginal (f : Rows k) (i : Fin k) (v : ℕ) : ℝ := f i (v + 1) - f i v

def Rising (f : Rows k) (c : Plan k) : Prop :=
  ∀ i a b, a ≤ b → b < c i → marginal f i a ≤ marginal f i b

def move (x : Plan k) (i j : Fin k) : Plan k :=
  fun u => if u = i then x i - 1 else if u = j then x j + 1 else x u

/-- The saving from a feasible exchange is the difference between
the last selected marginal and the first unselected marginal. -/
theorem move_saving (f : Rows k) {i j : Fin k} (hne : i ≠ j) (hi : 0 < x i) :
    cost f x - cost f (move x i j) =
      marginal f i (x i - 1) - marginal f j (x j) := by
  have row (u) : f u (x u) - f u (move x i j u) =
      (if u = i then marginal f i (x i - 1) else 0) -
      (if u = j then marginal f j (x j) else 0) := by
    by_cases h : u = i
    · subst u
      simp [move, marginal, hne, Nat.sub_add_cancel hi]
    by_cases h' : u = j
    · subst u
      simp [move, marginal, hne.symm]
    simp [move, h, h']
  rw [cost, cost, ← sum_sub_distrib]
  simp only [row, sum_sub_distrib]
  simp

/-- One exchange preserves both the total and the capacity constraints. -/
theorem move_valid (hx : Valid c m x) {i j : Fin k}
    (hne : i ≠ j) (hi : 0 < x i) (hj : x j < c j) :
    Valid c m (move x i j) := by
  constructor
  · intro u
    by_cases h : u = i
    · subst u
      simpa [move] using (Nat.sub_le (x i) 1).trans (hx.room i)
    by_cases h' : u = j
    · subst u
      simp only [move, if_neg hne.symm, if_true]
      exact hj
    simpa [move, h, h'] using hx.room u
  · have h := move_saving (fun _ t => (t : ℝ)) hne hi
    simp only [cost, marginal, Nat.cast_succ, ← Nat.cast_sum, hx.total] at h
    have he : ((∑ u, move x i j u : ℕ) : ℝ) = m := by linarith
    exact_mod_cast he

def Checked (f : Rows k) (c x : Plan k) (E : ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 < x i → x j < c j → cost f x - cost f (move x i j) ≤ E

/-- An exchange check produces a single real price. Every chosen
marginal is at most this price and every unchosen one is at least
the price minus E. -/
theorem price_exists (hf : Rising f c) (he : 0 ≤ E)
    (check : Checked f c x E) :
    ∃ p : ℝ, (∀ i, 0 < x i → marginal f i (x i - 1) ≤ p) ∧
      (∀ j, x j < c j → p - E ≤ marginal f j (x j)) := by
  let S := univ.filter (fun i => 0 < x i)
  let T := univ.filter (fun j => x j < c j)
  by_cases hs : S.Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image S (fun i => marginal f i (x i - 1)) hs
    have hpos := (mem_filter.mp hi).2
    refine ⟨marginal f i (x i - 1), fun j hj => hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩), ?_⟩
    intro j hj
    by_cases h : i = j
    · subst j
      exact (sub_le_self _ he).trans (hf _ _ _ (Nat.sub_le _ _) hj)
    have hsave := check i j h hpos hj
    rw [move_saving f h hpos] at hsave
    linarith only [hsave]
  have empty (i) (hi : 0 < x i) : False := hs ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  by_cases ht : T.Nonempty
  · obtain ⟨j, _, hmin⟩ := exists_min_image T (fun j => marginal f j (x j)) ht
    refine ⟨marginal f j (x j), fun i hi => (empty i hi).elim, ?_⟩
    intro i hi
    exact (sub_le_self _ he).trans (hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  exact ⟨0, fun i hi => (empty i hi).elim,
    fun j hj => (ht ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩).elim⟩

/-- Summing consecutive increments bounds a secant by its two end slopes. -/
theorem secants (hf : Rising f c) (i : Fin k) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ c i) :
    ((b : ℝ) - a) * marginal f i a ≤ f i b - f i a ∧
    f i b - f i a ≤ ((b : ℝ) - a) * marginal f i (b - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    obtain ⟨lo, hi⟩ := ih (by omega)
    have h1 := hf i a b hab hb
    have h2 := hf i (b - 1) b (Nat.sub_le _ _) hb
    have h3 : (0 : ℝ) ≤ (b : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hab)
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    have h5 : f i (b + 1) - f i b = marginal f i b := rfl
    rw [Nat.cast_succ, Nat.succ_sub_one]
    constructor <;> linarith only [lo, hi, h1, h4, h5]

/-- A price bound in one slot. The error term is paid only on additions. -/
theorem row_bound (hf : Rising f c) (hx : Valid c m x) (hy : Valid c m y)
    {p : ℝ} (hs : ∀ i, 0 < x i → marginal f i (x i - 1) ≤ p)
    (ht : ∀ j, x j < c j → p - E ≤ marginal f j (x j)) (i : Fin k) :
    f i (x i) - f i (y i) ≤
      ((x i : ℝ) - y i) * p + ((y i - x i : ℕ) : ℝ) * E := by
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · have hpos : 0 ≤ (y i : ℝ) - x i := sub_nonneg.mpr (by exact_mod_cast h.le)
    have hprice := ht i (h.trans_le (hy.room i))
    rw [Nat.cast_sub h.le]
    linarith only [(secants hf i h.le (hy.room i)).1, mul_le_mul_of_nonneg_left hprice hpos]
  · simp [h]
  · have hpos : 0 ≤ (x i : ℝ) - y i := sub_nonneg.mpr (by exact_mod_cast h.le)
    have hprice := hs i (by omega)
    rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, zero_mul, add_zero]
    exact (secants hf i h.le (hx.room i)).2.trans (mul_le_mul_of_nonneg_left hprice hpos)

/-- The exact number of additions to reach y is bounded by both the
number of assigned copies and the number of remaining places. -/
theorem move_count (hx : Valid c m x) (hy : Valid c m y) :
    (∑ i, (y i - x i)) ≤ min m ((∑ i, c i) - m) := by
  have h1 : (∑ i, (y i - x i)) ≤ m :=
    (sum_le_sum fun i _ => Nat.sub_le (y i) (x i)).trans_eq hy.total
  have h2 : (∑ i, (y i - x i)) + m ≤ ∑ i, c i := by
    rw [← hx.total, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      have := hx.room i
      have := hy.room i
      omega
  exact le_min h1 (by omega)

/-- The loss is bounded by the checked saving times the number of
units that must change slots to reach this particular competitor. -/
theorem competitor (hf : Rising f c) (hx : Valid c m x) (hy : Valid c m y)
    (he : 0 ≤ E) (check : Checked f c x E) :
    cost f x - cost f y ≤ ((∑ i, (y i - x i) : ℕ) : ℝ) * E := by
  obtain ⟨p, hs, ht⟩ := price_exists hf he check
  have h := sum_le_sum (s := univ) fun i _ => row_bound hf hx hy hs ht i
  simpa only [cost, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum,
    hx.total, hy.total, sub_self, zero_mul, zero_add] using h

/-- The table certificate. Every feasible competitor satisfies this
bound, including an optimal one. -/
theorem exchange_certificate (hf : Rising f c) (hx : Valid c m x)
    (he : 0 ≤ E) (check : Checked f c x E) (hy : Valid c m y) :
    cost f x - cost f y ≤ ((min m ((∑ i, c i) - m) : ℕ) : ℝ) * E :=
  (competitor hf hx hy he check).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast move_count hx hy) he)

/-- A feasible plan is exactly optimal if and only if no unit exchange saves cost. -/
theorem exact_iff (hf : Rising f c) (hx : Valid c m x) :
    Checked f c x 0 ↔ ∀ z, Valid c m z → cost f x ≤ cost f z := by
  constructor
  · intro h z hz
    have h1 := exchange_certificate hf hx le_rfl h hz
    simpa only [mul_zero, sub_nonpos] using h1
  · intro h i j hne hi hj
    exact sub_nonpos.mpr (h _ (move_valid hx hne hi hj))

/-- For general discrete convex rows the coefficient is exact, even
with two slots. The first row charges E per copy and the second is free.
This is a statement about cost sequences, with no realization claim for
a particular set of polynomial roots. -/
theorem sharp_factor (m n : ℕ) (he : 0 ≤ E) :
    ∃ (f : Rows 2) (c x y : Plan 2),
      (∑ i, c i) = m + n ∧ Rising f c ∧ Valid c m x ∧ Valid c m y ∧
      Checked f c x E ∧ cost f x - cost f y = (min m n : ℕ) * E := by
  let c : Plan 2 := fun i => if i = 0 then m else n
  let x : Plan 2 := fun i => if i = 0 then m else 0
  let y : Plan 2 := fun i => if i = 0 then m - min m n else min m n
  let f : Rows 2 := fun i t => if i = 0 then t * E else 0
  have val (i : Fin 2) (t) : marginal f i t = if i = 0 then E else 0 := by
    by_cases h : i = 0 <;> simp [marginal, f, h]
    ring
  refine ⟨f, c, x, y, ?_, ?_, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_⟩
  · simp [c, Fin.sum_univ_two]
  · intro i a b _ _
    rw [val, val]
  · intro i
    dsimp only [x, c]
    split <;> omega
  · simp [x, Fin.sum_univ_two]
  · intro i
    dsimp only [y, c]
    split <;> omega
  · simp [y, Fin.sum_univ_two, Nat.sub_add_cancel (min_le_left m n)]
  · intro i j h hi _
    rw [move_saving f h hi, val, val]
    split_ifs <;> linarith
  · simp [cost, x, y, f, Fin.sum_univ_two, Nat.cast_sub (min_le_left m n)]
    ring

/-! ## Continuous norms of complex polynomial rows

The product at the middle count, squared, is exactly the product at
its two neighbors. Taking a maximum at the middle count therefore
proves the discrete inequality even at zeros. No logarithm of a
zero point value or deletion of roots is required.
-/

section ComplexRows

open Polynomial

def interval : Set ℝ := Set.Icc (-1) 1

def peak (P : ℂ[X]) : ℝ :=
  sSup ((fun x : ℝ => ‖P.eval (x : ℂ)‖) '' interval)

/-- The norm is attained on the whole real interval. -/
theorem peak_attained (P : ℂ[X]) :
    ∃ x ∈ interval, peak P = ‖P.eval (x : ℂ)‖ ∧
      ∀ y ∈ interval, ‖P.eval (y : ℂ)‖ ≤ peak P := by
  have h0 : interval.Nonempty := ⟨0, by constructor <;> norm_num⟩
  have hc : Continuous (fun x : ℝ => ‖P.eval (x : ℂ)‖) :=
    (P.continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨x, hx, htop⟩ := isCompact_Icc.exists_isMaxOn h0 hc.continuousOn
  have hmax : IsGreatest ((fun y : ℝ => ‖P.eval (y : ℂ)‖) '' interval) ‖P.eval (x : ℂ)‖ := by
    refine ⟨⟨x,hx,rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact htop hy
  have he : peak P = ‖P.eval (x : ℂ)‖ := hmax.csSup_eq
  exact ⟨x, hx, he, fun y hy => (htop hy).trans_eq he.symm⟩

/-- The interval is infinite, while a nonzero polynomial has finitely
many complex roots. Hence its uniform norm is positive. -/
theorem peak_pos {P : ℂ[X]} (hp : P ≠ 0) : 0 < peak P := by
  obtain ⟨_, _, _, hub⟩ := peak_attained P
  by_contra! hn
  have hinf : interval.Infinite := Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)
  apply (hinf.image Complex.ofReal_injective.injOn)
  apply P.roots.toFinset.finite_toSet.subset
  rintro _ ⟨x,hx,rfl⟩
  have hzero := norm_eq_zero.mp (le_antisymm ((hub x hx).trans hn) (norm_nonneg _))
  exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hzero)

def rowPoly (P : ℂ[X]) (a b : ℂ) (N t : ℕ) : ℂ[X] :=
  P * (X - C a) ^ (N - t) * (X - C b) ^ t

theorem row_ne_zero {P : ℂ[X]} (hp : P ≠ 0) (a b : ℂ) (N t : ℕ) :
    rowPoly P a b N t ≠ 0 :=
  mul_ne_zero (mul_ne_zero hp (pow_ne_zero _ (X_sub_C_ne_zero a)))
    (pow_ne_zero _ (X_sub_C_ne_zero b))

/-- Identity before taking a norm. It also covers repeated sites. -/
theorem neighbor_product (P : ℂ[X]) (a b : ℂ) {N t : ℕ} (ht : t + 2 ≤ N) :
    rowPoly P a b N (t + 1) * rowPoly P a b N (t + 1) =
      rowPoly P a b N t * rowPoly P a b N (t + 2) := by
  simp only [rowPoly, show N - t = N - (t + 2) + 2 by omega,
    show N - (t + 1) = N - (t + 2) + 1 by omega, pow_add, pow_one, pow_two]
  ac_rfl

/-- For three polynomials satisfying the product identity, a
maximizer of the middle one witnesses the norm inequality. -/
theorem middle_norm {P Q R : ℂ[X]} (h : Q * Q = P * R) :
    peak Q * peak Q ≤ peak P * peak R := by
  obtain ⟨x, hx, he, _⟩ := peak_attained Q
  obtain ⟨_, _, _, hp⟩ := peak_attained P
  obtain ⟨_, _, _, hr⟩ := peak_attained R
  rw [he, ← norm_mul, ← eval_mul, h, eval_mul, norm_mul]
  exact mul_le_mul (hp x hx) (hr x hx) (norm_nonneg _)
    ((norm_nonneg _).trans (hp x hx))

def logRows (H : Fin k → ℂ[X]) (a b : ℂ) (c : Plan k) : Rows k :=
  fun i t => Real.log (peak (rowPoly (H i) a b (c i) t))

/-- This supplies the discrete convexity hypothesis in the certificate
and in prefix selection for arbitrary complex sites. -/
theorem log_rows_rising {H : Fin k → ℂ[X]} (h : ∀ i, H i ≠ 0) (a b : ℂ) (c : Plan k) :
    Rising (logRows H a b c) c := by
  intro i u v huv hv
  induction v, huv using Nat.le_induction with
  | base => exact le_rfl
  | succ v huv ih =>
    apply (ih (by omega)).trans
    have pos (t) := peak_pos (row_ne_zero (h i) a b (c i) t)
    have hab : v + 2 ≤ c i := hv
    have hmid := middle_norm (neighbor_product (H i) a b hab)
    have hlog := Real.log_le_log (mul_pos (pos (v + 1)) (pos (v + 1))) hmid
    rw [Real.log_mul (pos _).ne' (pos _).ne', Real.log_mul (pos _).ne' (pos _).ne'] at hlog
    simp only [marginal, logRows]
    linarith only [hlog]

/-- A specialization of the certificate to the actual polynomial
costs. The row products need only have nonzero fixed factors. -/
theorem polynomial_certificate {H : Fin k → ℂ[X]} (h : ∀ i, H i ≠ 0) {a b : ℂ}
    (hx : Valid c m x) (he : 0 ≤ E) (check : Checked (logRows H a b c) c x E)
    (hy : Valid c m y) :
    cost (logRows H a b c) x - cost (logRows H a b c) y ≤
      ((min m ((∑ i, c i) - m) : ℕ) : ℝ) * E :=
  exchange_certificate (log_rows_rising h a b c) hx he check hy

end ComplexRows

/-! ## What a checker needs from interval arithmetic -/

structure Box (l v u ε : ℝ) : Prop where
  lo : l ≤ v
  hi : v ≤ u
  width : u - l ≤ ε

/-- At most three row values in each slot are inspected. -/
structure LocalBounds (f L U : Rows k) (c x : Plan k) (ε : ℝ) : Prop where
  now : ∀ i, Box (L i (x i)) (f i (x i)) (U i (x i)) ε
  left : ∀ i, 0 < x i → Box (L i (x i - 1)) (f i (x i - 1)) (U i (x i - 1)) ε
  right : ∀ i, x i < c i → Box (L i (x i + 1)) (f i (x i + 1)) (U i (x i + 1)) ε

def savingUpper (L U : Rows k) (x : Plan k) (i j : Fin k) : ℝ :=
  U i (x i) + U j (x j) - L i (x i - 1) - L j (x j + 1)

section Intervals

variable {L U : Rows k} {lo full hi : ℝ}

/-- Bounding the four terms of a saving separately loses at most
four times the width of an input interval. -/
theorem saving_interval (hb : LocalBounds f L U c x ε) {i j : Fin k}
    (hn : i ≠ j) (hi : 0 < x i) (hj : x j < c j) :
    cost f x - cost f (move x i j) ≤ savingUpper L U x i j ∧
    savingUpper L U x i j ≤ cost f x - cost f (move x i j) + 4 * ε := by
  rw [move_saving f hn hi, marginal, marginal, Nat.sub_add_cancel hi, savingUpper]
  have h1 := hb.now i
  have h2 := hb.now j
  have h3 := hb.left i hi
  have h4 := hb.right j hj
  constructor
  · linarith only [h1.hi, h2.hi, h3.lo, h4.lo]
  · linarith only [h1.lo, h2.lo, h3.hi, h4.hi, h1.width, h2.width, h3.width, h4.width]

/-- Taking differences of two lower estimates loses at most one
interval width, since the two errors have the same sign. -/
theorem marginal_accuracy (hb : ∀ i t, t ≤ c i → Box (L i t) (f i t) (U i t) ε)
    (i : Fin k) (t : ℕ) (ht : t < c i) :
    |marginal L i t - marginal f i t| ≤ ε := by
  have h0 := hb i t ht.le
  have h1 := hb i (t+1) ht
  rw [marginal, marginal, abs_le]
  constructor <;> linarith only [h0.lo, h0.hi, h0.width, h1.lo, h1.hi, h1.width]

/-- Subtract the enclosure of the full log norm once. The left bound
holds for every feasible plan. The right one is attained or improved
by the proposed plan itself. -/
theorem table_interval (hf : Rising f c) (hx : Valid c m x)
    (hb : LocalBounds f L U c x ε) (ht : Box lo full hi ε) (he : 0 ≤ E)
    (check : ∀ i j, i ≠ j → 0 < x i → x j < c j → savingUpper L U x i j ≤ E) :
    let charge := ((min m ((∑ i, c i) - m) : ℕ) : ℝ) * E
    (∀ y, Valid c m y → cost L x - hi - charge ≤ cost f y - full) ∧
    cost f x - full ≤ cost U x - lo ∧
    (cost U x - lo) - (cost L x - hi - charge) ≤ (k + 1 : ℝ) * ε + charge := by
  have h : Checked f c x E := fun i j hn hi hj =>
    (saving_interval hb hn hi hj).1.trans (check i j hn hi hj)
  have hlow : cost L x ≤ cost f x := sum_le_sum fun i _ => (hb.now i).lo
  have hupp : cost f x ≤ cost U x := sum_le_sum fun i _ => (hb.now i).hi
  have width : cost U x - cost L x ≤ k * ε := by
    have hsum := sum_le_sum (s := univ) fun i _ => (hb.now i).width
    simpa only [cost, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] using hsum
  dsimp only
  refine ⟨?_, sub_le_sub hupp ht.lo, ?_⟩
  · intro y hy
    linarith only [hlow, ht.hi, exchange_certificate hf hx he h hy]
  · linarith only [width, ht.width]

end Intervals

/-! ## Choosing a prefix from sorted lists

The plan x records prefixes already chosen. An active slot has room
for at least one more copy. Inspect p further places, or stop at the
end of the list if earlier.
-/

section Selection

variable {p : ℕ} {i : Fin k}

def active (c x : Plan k) : Finset (Fin k) := univ.filter fun i => x i < c i

def batchSize (c : Plan k) (m : ℕ) (x : Plan k) : ℕ :=
  max 1 ((m - (∑ i, x i)) / (active c x).card)

def endpoint (c x : Plan k) (p : ℕ) (i : Fin k) : ℕ := min (x i + p) (c i)

def width (c x : Plan k) (p : ℕ) (i : Fin k) : ℕ := endpoint c x p i - x i

def advance (c x : Plan k) (p : ℕ) (i : Fin k) : Plan k :=
  fun j => x j + if j = i then width c x p i else 0

def Estimates (f g : Rows k) (c : Plan k) (ε : ℝ) : Prop :=
  ∀ i v, v < c i → |g i v - marginal f i v| ≤ ε

/-- A single legal choice. For the error argument only the strict
count inequality and the comparison of inspected entries are needed.
The progress condition is used to bound the length of a run. -/
structure Batch (f : Rows k) (c : Plan k) (m : ℕ) (ε : ℝ)
    (x : Plan k) (p : ℕ) (i : Fin k) : Prop where
  room : x i < c i
  positive : 0 < p
  short : (active c x).card * (p - 1) < m - (∑ j, x j)
  progress : m - (∑ j, x j) ≤ 2 * k * p
  close : ∀ j, x j < c j →
    marginal f i (endpoint c x p i - 1) ≤ marginal f j (endpoint c x p j - 1) + 2 * ε

/-- Arithmetic of the proposed prefix length. -/
theorem size_bounds (s l : ℕ) (hs : 0 < s) (hl : 0 < l) :
    let d := max 1 (s / l)
    0 < d ∧ l * (d - 1) < s ∧ s ≤ 2 * l * d := by
  have hmod := Nat.mod_lt s hl
  have hdiv := Nat.mod_add_div s l
  have htop : s < l * (s / l + 1) := by rw [mul_add, mul_one]; omega
  dsimp only
  by_cases h : s / l = 0
  · rw [h, max_eq_left (by decide : 0 ≤ 1), mul_one, Nat.sub_self, mul_zero]
    rw [h, zero_add, mul_one] at htop
    omega
  have hn : 1 ≤ (s / l : ℕ) := Nat.one_le_iff_ne_zero.mpr h
  rw [max_eq_right hn]
  have hh : l * (s / l - 1) + l = l * (s / l) := by
    rw [← mul_add_one, Nat.sub_add_cancel hn]
  have hlast := Nat.mul_le_mul_left l (show s / l + 1 ≤ 2 * (s / l) by rw [two_mul]; exact Nat.add_le_add_left hn _)
  rw [show l * (2 * (s / l)) = 2 * l * (s / l) by ring] at hlast
  exact ⟨hn, by omega, Nat.le_trans htop.le hlast⟩

theorem active_mem (c x : Plan k) (i : Fin k) : i ∈ active c x ↔ x i < c i := by
  simp [active]

/-- A minimum among the estimated inspected values gives a legal
choice, even with ties and without monotonicity of the estimates. -/
theorem selected {g : Rows k} (hg : Estimates f g c ε) (hm : (∑ j, x j) < m)
    (hi : x i < c i)
    (best : ∀ j, x j < c j →
      g i (endpoint c x (batchSize c m x) i - 1) ≤
      g j (endpoint c x (batchSize c m x) j - 1)) :
    Batch f c m ε x (batchSize c m x) i := by
  have hl : 0 < (active c x).card := card_pos.mpr ⟨i, (active_mem _ _ _).mpr hi⟩
  have hl' : (active c x).card ≤ k := by simpa using card_le_univ (active c x)
  obtain ⟨hp, hshort, hprog⟩ := size_bounds _ _ (Nat.sub_pos_of_lt hm) hl
  have hpos : 0 < batchSize c m x := hp
  have ok (j) (hj : x j < c j) : endpoint c x (batchSize c m x) j - 1 < c j := by
    unfold endpoint
    omega
  refine ⟨hi, hp, hshort, hprog.trans ?_, ?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hl')
  · intro j hj
    have h1 := (abs_le.mp (hg i _ (ok i hi))).1
    have h2 := (abs_le.mp (hg j _ (ok j hj))).2
    linarith only [h1, h2, best j hj]

theorem choose_batch {g : Rows k} (hg : Estimates f g c ε) (hm : (∑ j, x j) < m)
    (hc : m ≤ ∑ j, c j) : ∃ i, Batch f c m ε x (batchSize c m x) i := by
  have nonempty : (active c x).Nonempty := by
    by_contra h
    have hle (i) : c i ≤ x i :=
      le_of_not_gt fun hi => h ⟨i, (active_mem c x i).mpr hi⟩
    exact (not_le_of_gt hm) (hc.trans (sum_le_sum fun i _ => hle i))
  obtain ⟨i, hi, hmin⟩ := exists_min_image (active c x)
    (fun j => g j (endpoint c x (batchSize c m x) j - 1)) nonempty
  exact ⟨i, selected hg hm ((active_mem _ _ _).mp hi)
    (fun j hj => hmin j ((active_mem _ _ _).mpr hj))⟩

theorem advance_sum (c x : Plan k) (p : ℕ) (i : Fin k) :
    (∑ j, advance c x p i j) = (∑ j, x j) + width c x p i := by
  simp [advance, sum_add_distrib]

theorem advance_chosen (h : x i ≤ c i) :
    advance c x p i i = endpoint c x p i := by
  simp only [advance, if_true, width]
  exact Nat.add_sub_of_le (by unfold endpoint; omega)

theorem advance_other {j : Fin k} (h : j ≠ i) : advance c x p i j = x j := by
  simp [advance, h]

theorem advance_le (c x : Plan k) (p : ℕ) (i j : Fin k) :
    x j ≤ advance c x p i j := Nat.le_add_right _ _

/-- Every accepted prefix is nonempty and fits in the remaining budget. -/
theorem advance_size (h : Batch f c m ε x p i) :
    (∑ j, x j) < (∑ j, advance c x p i j) ∧ (∑ j, advance c x p i j) ≤ m := by
  have hp := h.positive
  have hr := h.room
  have ha : 1 ≤ (active c x).card := card_pos.mpr ⟨i, (active_mem _ _ _).mpr hr⟩
  have h1 := Nat.mul_le_mul_right (p-1) ha
  rw [one_mul] at h1
  have hs := h1.trans_lt h.short
  rw [advance_sum]
  unfold width endpoint
  omega

theorem advance_room (h : Batch f c m ε x p i) (hx : ∀ j, x j ≤ c j) :
    ∀ j, advance c x p i j ≤ c j := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [advance_chosen h.room.le]
    exact min_le_right _ _
  rw [advance_other hj]
  exact hx j

end Selection

#print axioms move_saving
#print axioms move_valid
#print axioms price_exists
#print axioms secants
#print axioms row_bound
#print axioms move_count
#print axioms competitor
#print axioms exchange_certificate
#print axioms exact_iff
#print axioms sharp_factor
#print axioms peak_attained
#print axioms peak_pos
#print axioms row_ne_zero
#print axioms neighbor_product
#print axioms middle_norm
#print axioms log_rows_rising
#print axioms polynomial_certificate
#print axioms saving_interval
#print axioms marginal_accuracy
#print axioms table_interval
#print axioms size_bounds
#print axioms active_mem
#print axioms selected
#print axioms choose_batch
#print axioms advance_sum
#print axioms advance_chosen
#print axioms advance_other
#print axioms advance_le
#print axioms advance_size
#print axioms advance_room

end Marginals
