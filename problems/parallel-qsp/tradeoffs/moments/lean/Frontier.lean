import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Budget bounds for finite peak tests

Each slot gets e exceptional copies and L + 1 - e + z, L - z copies
of the two frequent roots. The three peak tests give the score

  max (p - e * ℓ - d * z) (d * z) 0.

Here p is the step at the raised endpoint, ℓ its loss per exceptional
copy, and d the separation of the two logarithm columns. This score
is a finite model. A comparison with continuous polynomial norms
requires separate analytic estimates.

The lower bound allows multiple exceptional copies in a slot.
The construction attains the integer price under explicit reserve
conditions. It uses at most one exceptional copy in each slot.
The main statements are `exact_price`, `rounding_gap` and `gap_attained`.

The later theorems `lp_certificate`, `dual_total` and `exact_dual`
allow arbitrary finite families of tests. They prove the certificate
implication for real data and the aggregate bound for count tables.
The last two results concern the rescaling for prescribed exceptional
counts and its effect on the budget.
-/

noncomputable section
open Finset

namespace IntegerFrontier

variable {k a L B s G : ℕ} {p ℓ d : ℝ}

/-! ## A finite integer model with two frequent roots -/

/-- One slot, after removing the common column. -/
def score (p ℓ d : ℝ) (e z : ℤ) : ℝ :=
  max (max (p - (e : ℝ) * ℓ - d * z) (d * z)) 0

/-- The number of reserved copies missing in a slot. -/
def missing (e z : ℤ) : ℤ := max (e - 1 - z) 0 + max z 0

/-- Surplus exceptional copies beyond the first one in a slot. -/
def surplus (e : ℤ) : ℤ := max (e - 1) 0

/-- Signed transfers into the first frequent site, counted only in
slots without an exceptional copy. -/
def freePart (e z : ℤ) : ℤ := if e = 0 then z else 0

/-- The row formula gives degree 2L + 1 automatically. These conditions
impose nonnegative counts, the site totals and the budget. -/
structure Valid (a L B : ℕ) (e z : Fin k → ℤ) : Prop where
  nonneg : ∀ i, 0 ≤ e i
  first : ∀ i, 0 ≤ (L : ℤ) + 1 - e i + z i
  second : ∀ i, 0 ≤ (L : ℤ) - z i
  exceptional : ∑ i, e i = (a : ℤ)
  transfers : ∑ i, z i = 0
  budget : (∑ i, missing (e i) (z i)) ≤ (B : ℤ)

/-- Each unit transferred on the slots without an exceptional copy
requires two missing copies overall. A collision consumes more budget. -/
theorem budget_bound {e z : Fin k → ℤ} (v : Valid a L B e z) :
    2 * (∑ i, freePart (e i) (z i)) + (∑ i, surplus (e i)) ≤ (B : ℤ) := by
  have row (i) : 2 * freePart (e i) (z i) + surplus (e i) ≤
      missing (e i) (z i) + z i := by
    have h := v.nonneg i
    unfold freePart surplus missing
    split <;> omega
  have h := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, v.transfers, add_zero] at h
  exact h.trans v.budget

/-- A supporting line for the score of a free slot gives a lower
bound for every allocation. Even an odd budget only permits floor(B/2)
net transfers. The count of collisions is retained. -/
theorem aggregate {e z : Fin k → ℤ} (v : Valid a L B e z)
    (ha : a ≤ k) {b t : ℝ} (ht : 0 ≤ t)
    (line : ∀ j : ℤ, b - t * j ≤ score p ℓ d 0 j) :
    ((k - a : ℕ) : ℝ) * b - t * ((B / 2 : ℕ) : ℝ) +
      (∑ i, (surplus (e i) : ℝ)) * b ≤ ∑ i, score p ℓ d (e i) (z i) := by
  have row (i) : (1 - (e i : ℝ) + surplus (e i)) * b -
      t * freePart (e i) (z i) ≤ score p ℓ d (e i) (z i) := by
    by_cases h : e i = 0
    · have hs : surplus 0 = 0 := by decide
      simpa [h, hs, freePart] using line (z i)
    · have hi := v.nonneg i
      have he : surplus (e i) = e i - 1 := by unfold surplus; omega
      rw [he, Int.cast_sub, Int.cast_one, freePart, if_neg h, Int.cast_zero, mul_zero, sub_zero]
      rw [show 1 - (e i : ℝ) + ((e i : ℝ) - 1) = 0 by ring, zero_mul]
      exact le_max_right _ _
  have h := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Int.cast_sum, v.exceptional, Int.cast_natCast] at h
  have hc : 0 ≤ ∑ i, surplus (e i) := sum_nonneg fun _ _ => le_max_right _ _
  have hu : (∑ i, freePart (e i) (z i)) ≤ ((B / 2 : ℕ) : ℤ) := by
    have := budget_bound v
    omega
  have hr : (∑ i, (freePart (e i) (z i) : ℝ)) ≤ ((B / 2 : ℕ) : ℝ) := by
    have hcast : ((∑ i, freePart (e i) (z i) : ℤ) : ℝ) ≤ (((B / 2 : ℕ) : ℤ) : ℝ) :=
      Int.cast_le.mpr hu
    simpa only [Int.cast_sum, Int.cast_natCast] using hcast
  rw [Nat.cast_sub ha]
  linarith only [h, mul_le_mul_of_nonneg_left hr ht]

/-- Value at the integer just below the kink of the free-slot score. -/
def base (p d : ℝ) (s : ℕ) : ℝ := p - d * s

/-- Saving from taking the next integer, if that helps. -/
def saving (p d : ℝ) (s : ℕ) : ℝ := max (base p d s - d * (s + 1 : ℝ)) 0

/-- The three affine pieces of the exact integer budget curve.
n is the minimum number of slots without an exceptional copy. -/
def price (n B s : ℕ) (p d : ℝ) : ℝ :=
  let b := base p d s
  let g := saving p d s
  let M := ((B / 2 : ℕ) : ℝ)
  max (n * p - d * M) (max (n * (b + g * s) - g * M) (n * (b - g)))

/-- Every integer lies on one side or the other of the open gap
between s and s+1. This yields two supporting lines beyond p-dz. -/
theorem supports (ℓ : ℝ) (hd : 0 ≤ d) (hu : p ≤ 2 * d * (s + 1 : ℝ)) :
    ∀ j : ℤ,
      base p d s + saving p d s * s - saving p d s * j ≤ score p ℓ d 0 j ∧
      base p d s - saving p d s ≤ score p ℓ d 0 j := by
  let b := base p d s
  let g := saving p d s
  have hg : 0 ≤ g := le_max_right _ _
  have hg' : g ≤ d := by
    unfold g saving base
    exact max_le (by linarith only [hu]) hd
  have hg'' : b - d * (s + 1 : ℝ) ≤ g := le_max_left _ _
  intro j
  change b + g * s - g * j ≤ _ ∧ b - g ≤ _
  simp only [score, Int.cast_zero, zero_mul, sub_zero]
  by_cases h : j ≤ (s : ℤ)
  · have hr : (j : ℝ) ≤ s := by exact_mod_cast h
    have h1 := mul_le_mul_of_nonneg_right hg' (sub_nonneg.mpr hr)
    have h2 := mul_le_mul_of_nonneg_left hr hd
    have left : p - d * j ≤ max (max (p - d * j) (d * j)) 0 :=
      (le_max_left _ _).trans (le_max_left _ _)
    unfold b base
    constructor <;> linarith only [h1, h2, left, hg]
  · have hr : (s : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : (s : ℤ) + 1 ≤ j)
    have right : d * (j : ℝ) ≤ max (max (p - d * j) (d * j)) 0 :=
      (le_max_right _ _).trans (le_max_left _ _)
    constructor <;> linarith only [hg'', right, mul_le_mul_of_nonneg_left hr hg,
      mul_le_mul_of_nonneg_left hr hd]

/-- Each collision adds at least p/2 beyond the integer price. -/
theorem lower_price {e z : Fin k → ℤ} (v : Valid a L B e z)
    (ha : a ≤ k) (hd : 0 ≤ d) (hl : 2 * d * s ≤ p) (hu : p ≤ 2 * d * (s + 1 : ℝ)) :
    price (k - a) B s p d + (∑ i, (surplus (e i) : ℝ)) * (p / 2) ≤
      ∑ i, score p ℓ d (e i) (z i) := by
  have hp : 0 ≤ p := (by positivity : 0 ≤ 2 * d * (s : ℝ)).trans hl
  let b := base p d s
  let g := saving p d s
  have hg : 0 ≤ g := le_max_right _ _
  have hmin : p / 2 ≤ b - g := by
    unfold b g saving base
    rcases le_total (p - d * s - d * (s + 1 : ℝ)) 0 with h | h
    · rw [max_eq_right h]; linarith only [hl]
    · rw [max_eq_left h]; linarith only [hu]
  have hw : 0 ≤ ∑ i, (surplus (e i) : ℝ) := by
    apply sum_nonneg
    intro i _
    exact Int.cast_nonneg.mpr (le_max_right _ _)
  have left : ∀ j : ℤ, p - d * j ≤ score p ℓ d 0 j := by
    intro j
    simp only [score, Int.cast_zero, zero_mul, sub_zero]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have h1 := aggregate v ha hd left
  have h2 := aggregate (p := p) (ℓ := ℓ) (d := d) (b := b + g * s) v ha hg
    (fun j => (supports ℓ hd hu j).1)
  have h3 := aggregate (p := p) (ℓ := ℓ) (d := d) (b := b - g) v ha (t := 0)
    le_rfl (fun j => by rw [zero_mul, sub_zero]; exact (supports ℓ hd hu j).2)
  have hh : p / 2 ≤ b + g * s := by
    linarith only [hmin, hg, mul_nonneg hg (Nat.cast_nonneg (α := ℝ) s)]
  rw [← le_sub_iff_add_le]
  refine max_le ?_ (max_le ?_ ?_)
  · linarith only [h1, mul_le_mul_of_nonneg_left (by linarith : p / 2 ≤ p) hw]
  · linarith only [h2, mul_le_mul_of_nonneg_left hh hw]
  · linarith only [h3, mul_le_mul_of_nonneg_left hmin hw]

/-! ## Constructing an optimal count table -/

/-- Fill identical integer intervals, keeping the sum exact. -/
theorem distribute (S : Finset (Fin k)) {l u N : ℕ} (hlu : l ≤ u)
    (hlo : S.card * l ≤ N) (hhi : N ≤ S.card * u) :
    ∃ x : Fin k → ℕ, (∑ i ∈ S, x i) = N ∧ ∀ i ∈ S, l ≤ x i ∧ x i ≤ u := by
  induction S using Finset.induction_on generalizing N with
  | empty =>
    simp only [card_empty, zero_mul] at hhi
    exact ⟨fun _ => 0, by simp [show N = 0 by omega]⟩
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi, add_mul, one_mul] at hlo hhi
    have hmul := Nat.mul_le_mul_left S.card hlu
    let t := max l (N - S.card * u)
    have ht : l ≤ t ∧ t ≤ u ∧ t ≤ N := by unfold t; omega
    obtain ⟨x, hs, hlim⟩ := ih (N := N - t) (by unfold t; omega) (by unfold t; omega)
    let y := fun j => if j = i then t else x j
    have hy (j) (hj : j ∈ S) : y j = x j := by
      have h : j ≠ i := by rintro rfl; exact hi hj
      exact if_neg h
    refine ⟨y, ?_, ?_⟩
    · rw [sum_insert hi, sum_congr rfl hy, hs, show y i = t from if_pos rfl]
      omega
    · intro j hj
      rcases mem_insert.mp hj with h | h
      · rw [h, show y i = t from if_pos rfl]
        exact ⟨ht.1, ht.2.1⟩
      · rw [hy j h]
        exact hlim j h

/-- A clean assignment with an exact number N of paired transfers.
The free slots use an interval on which the score is affine. The
others absorb the opposite transfers at zero cost. -/
theorem fill_line {l u N : ℕ} {b t : ℝ} (ha : a ≤ k) (hd : 0 ≤ d)
    (hlu : l ≤ u) (hlo : (k - a) * l ≤ N) (hhi : N ≤ (k - a) * u)
    (hcap : N ≤ a * G) (hbudget : N ≤ B / 2)
    (huL : u ≤ L) (hGL : G ≤ L) (hcost : p + d * G ≤ ℓ)
    (line : ∀ j : ℕ, l ≤ j → j ≤ u → score p ℓ d 0 j = b - t * j) :
    ∃ e z : Fin k → ℤ, Valid a L B e z ∧
      (∀ i, e i ≤ 1 ∧ -(G : ℤ) ≤ z i ∧ z i ≤ (u : ℤ)) ∧
      (∑ i, score p ℓ d (e i) (z i)) = ((k - a : ℕ) : ℝ) * b - t * N := by
  have hsize : k - a ≤ (univ : Finset (Fin k)).card := by simp
  obtain ⟨S, hsub, hc⟩ := exists_subset_card_eq hsize
  let R := univ \ S
  have hr : R.card = a := by
    have h : R.card + S.card = k :=
      (card_sdiff_add_card_eq_card hsub).trans (by simp)
    omega
  obtain ⟨x, hx, hxl⟩ := distribute S (N := N) hlu (by rw [hc]; exact hlo)
    (by rw [hc]; exact hhi)
  obtain ⟨y, hy, hyl⟩ := distribute R (N := N) (Nat.zero_le G)
    (by simp) (by rw [hr]; exact hcap)
  let e : Fin k → ℤ := fun i => if i ∈ S then 0 else 1
  let z : Fin k → ℤ := fun i => if i ∈ S then (x i : ℤ) else -(y i : ℤ)
  have groups {α : Type} [AddCommMonoid α] (f : ℤ → ℤ → α) :
      (∑ i, f (e i) (z i)) =
        (∑ i ∈ S, f 0 (x i)) + ∑ i ∈ R, f 1 (-(y i : ℤ)) := by
    rw [← sum_sdiff hsub, add_comm]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i hi
      simp only [e, z, if_pos hi]
    · apply sum_congr rfl
      intro i hi
      have hn := (mem_sdiff.mp hi).2
      simp only [e, z, if_neg hn]
  have bounds (i) : 0 ≤ e i ∧ e i ≤ 1 ∧ -(G : ℤ) ≤ z i ∧ z i ≤ (u : ℤ) := by
    by_cases h : i ∈ S
    · have hlim := hxl i h
      simp only [e, z, if_pos h]
      omega
    · have hlim := hyl i (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      simp only [e, z, if_neg h]
      omega
  refine ⟨e, z, ⟨fun i => (bounds i).1, ?_, ?_, ?_, ?_, ?_⟩, fun i => (bounds i).2, ?_⟩
  · intro i
    have h := bounds i
    omega
  · intro i
    have h := bounds i
    omega
  · have h := groups (fun i _ => i)
    simpa [hr] using h
  · have h := groups (fun _ j => j)
    simpa [← Nat.cast_sum, hx, hy] using h
  · have h0 (j : ℕ) : missing 0 j = (j : ℤ) := by unfold missing; omega
    have h1 (j : ℕ) : missing 1 (-(j : ℤ)) = (j : ℤ) := by unfold missing; omega
    rw [groups missing]
    simp only [h0, h1, ← Nat.cast_sum, hx, hy]
    omega
  · have neg (i) (hi : i ∈ R) : score p ℓ d 1 (-(y i : ℤ)) = 0 := by
      have h : (y i : ℝ) ≤ G := by exact_mod_cast (hyl i hi).2
      simp only [score, Int.cast_one, Int.cast_neg, Int.cast_natCast, one_mul, mul_neg]
      apply max_eq_right
      exact max_le (by linarith only [hcost, mul_le_mul_of_nonneg_left h hd])
        (neg_nonpos.mpr (by positivity))
    have pos (i) (hi : i ∈ S) : score p ℓ d 0 (x i) = b - t * x i :=
      line _ (hxl i hi).1 (hxl i hi).2
    rw [groups (score p ℓ d), sum_congr rfl pos, sum_congr rfl neg]
    simp only [sum_const_zero, add_zero, sum_sub_distrib, sum_const, hc,
      nsmul_eq_mul, ← mul_sum, ← Nat.cast_sum, hx]

/-- The collision term is nonnegative in the parameter range. -/
theorem all_plans {e z : Fin k → ℤ} (v : Valid a L B e z)
    (ha : a ≤ k) (hd : 0 ≤ d) (hl : 2 * d * s ≤ p) (hu : p ≤ 2 * d * (s + 1 : ℝ)) :
    price (k - a) B s p d ≤ ∑ i, score p ℓ d (e i) (z i) := by
  have hs : 0 ≤ ∑ i, (surplus (e i) : ℝ) :=
    sum_nonneg fun _ _ => Int.cast_nonneg.mpr (le_max_right _ _)
  have hp : 0 ≤ p := (by positivity : 0 ≤ 2 * d * (s : ℝ)).trans hl
  exact (le_add_of_nonneg_right (mul_nonneg hs (by positivity : 0 ≤ p / 2))).trans
    (lower_price v ha hd hl hu)

/-- The free-slot score is affine up to s and equals d(s+1) at the
next integer. -/
theorem values (ℓ : ℝ) (hd : 0 ≤ d) (hl : 2 * d * s ≤ p)
    (hu : p ≤ 2 * d * (s + 1 : ℝ)) :
    (∀ j : ℕ, j ≤ s → score p ℓ d 0 j = p - d * j) ∧
      score p ℓ d 0 ((s + 1 : ℕ) : ℤ) = d * (s + 1 : ℝ) := by
  constructor
  · intro j h
    have h1 := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ s by exact_mod_cast h) hd
    have h2 : 0 ≤ d * (j : ℝ) := by positivity
    simp only [score, Int.cast_zero, zero_mul, sub_zero, Int.cast_natCast]
    rw [max_eq_left (by linarith only [hl, h1] : d * j ≤ p - d * j)]
    exact max_eq_left (by linarith only [hl, h1, h2])
  · simp only [score, Int.cast_zero, zero_mul, sub_zero, Int.cast_natCast,
      Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one]
    rw [max_eq_right (by linarith only [hu] : p - d * (s + 1 : ℝ) ≤ d * (s + 1 : ℝ))]
    exact max_eq_left (by positivity)

/-- Under the reserve conditions, distributing the transfers over
the two groups attains the price. The counts obey explicit bounds. -/
theorem attain_price (ha : a ≤ k) (hd : 0 ≤ d)
    (hl : 2 * d * s ≤ p) (hu : p ≤ 2 * d * (s + 1 : ℝ))
    (hsL : s + 1 ≤ L) (hGL : G ≤ L) (hcap : (k - a) * (s + 1) ≤ a * G)
    (hcost : p + d * G ≤ ℓ) :
    ∃ e z : Fin k → ℤ, Valid a L B e z ∧
      (∀ i, e i ≤ 1 ∧ -(G : ℤ) ≤ z i ∧ z i ≤ (s : ℤ) + 1) ∧
      (∑ i, score p ℓ d (e i) (z i)) = price (k - a) B s p d := by
  let n := k - a
  let M := B / 2
  let b := base p d s
  have candidate (l u N : ℕ) (q t : ℝ) (hlu : l ≤ u) (hus : u ≤ s + 1)
      (hlo : n * l ≤ N) (hhi : N ≤ n * u) (hbudget : N ≤ M)
      (line : ∀ j : ℕ, l ≤ j → j ≤ u → score p ℓ d 0 j = q - t * j)
      (hvalue : (n : ℝ) * q - t * N ≤ price n B s p d) :
      ∃ e z : Fin k → ℤ, Valid a L B e z ∧
        (∀ i, e i ≤ 1 ∧ -(G : ℤ) ≤ z i ∧ z i ≤ (s : ℤ) + 1) ∧
        (∑ i, score p ℓ d (e i) (z i)) = price n B s p d := by
    have hreserve := hhi.trans ((Nat.mul_le_mul_left n hus).trans hcap)
    obtain ⟨e, z, v, bounds, cost⟩ := fill_line ha hd hlu hlo hhi hreserve hbudget
      (hus.trans hsL) hGL hcost line
    refine ⟨e, z, v, ?_, le_antisymm (cost.le.trans hvalue) (all_plans v ha hd hl hu)⟩
    intro i
    have h := bounds i
    omega
  obtain ⟨below, next⟩ := values ℓ hd hl hu
  have middle : score p ℓ d 0 s = b := below s le_rfl
  by_cases low : M ≤ n * s
  · exact candidate 0 s M p d (by omega) (by omega) (by simp) low le_rfl
      (fun j _ hj => below j hj) (le_max_left _ _)
  by_cases stop : b ≤ d * (s + 1 : ℝ)
  · have hg : saving p d s = 0 := max_eq_right (sub_nonpos.mpr stop)
    apply candidate s s (n * s) b 0 le_rfl (by omega) le_rfl le_rfl (by omega)
    · intro j h1 h2
      rw [show j = s by omega, middle, zero_mul, sub_zero]
    · apply le_trans _ (le_max_of_le_right (le_max_right _ _))
      rw [hg, zero_mul, sub_zero, sub_zero]
  let g := saving p d s
  have he : g = b - d * (s + 1 : ℝ) := max_eq_left (sub_nonneg.mpr (lt_of_not_ge stop).le)
  by_cases high : n * (s + 1) ≤ M
  · apply candidate (s + 1) (s + 1) (n * (s + 1)) (b - g) 0 le_rfl le_rfl le_rfl le_rfl high
    · intro j h1 h2
      rw [show j = s + 1 by omega, next, he]
      ring
    · rw [zero_mul, sub_zero]
      exact (le_max_right _ _).trans (le_max_right _ _)
  apply candidate s (s + 1) M (b + g * s) g (by omega) le_rfl
    (by omega) (by omega) le_rfl
  · intro j h1 h2
    rcases show j = s ∨ j = s + 1 by omega with h | h
    · rw [h, middle, add_sub_cancel_right]
    · rw [h, next, Nat.cast_add, Nat.cast_one, he]
      ring
  · exact (le_max_left _ _).trans (le_max_right _ _)

/-- Exact optimum of the finite three-test problem over all integer
assignments. No divisibility or parity condition on B is needed. -/
theorem exact_price (ha : a ≤ k) (hd : 0 ≤ d)
    (hl : 2 * d * s ≤ p) (hu : p ≤ 2 * d * (s + 1 : ℝ))
    (hsL : s + 1 ≤ L) (hGL : G ≤ L) (hcap : (k - a) * (s + 1) ≤ a * G)
    (hcost : p + d * G ≤ ℓ) :
    IsLeast {r : ℝ | ∃ e z : Fin k → ℤ, Valid a L B e z ∧
      (∑ i, score p ℓ d (e i) (z i)) = r} (price (k - a) B s p d) := by
  obtain ⟨e,z,v,_,hc⟩ := attain_price (B := B) ha hd hl hu hsL hGL hcap hcost
  refine ⟨⟨e,z,v,hc⟩, ?_⟩
  rintro r ⟨e',z',v',hc'⟩
  rw [← hc']
  exact all_plans v' ha hd hl hu

/-! ## Sharp cost of the integer constraint -/

/-- The two lines in the continuous budget law. -/
def relaxed (n B : ℕ) (p d : ℝ) : ℝ :=
  max (n * p / 2) (n * p - d * B / 2)

/-- Rounding the continuous budget law costs at most d/2 per free
slot, including the loss from an odd budget. -/
theorem rounding_gap {n : ℕ} (hn : 1 ≤ n) (hd : 0 ≤ d)
    (hl : 2 * d * s ≤ p) (hu : p ≤ 2 * d * (s + 1 : ℝ)) :
    relaxed n B p d ≤ price n B s p d ∧
      price n B s p d ≤ relaxed n B p d + n * d / 2 := by
  let b := base p d s
  let g := saving p d s
  let M := B / 2
  let R := relaxed n B p d
  have hb : b = p - d * s := rfl
  have hg : 0 ≤ g := le_max_right _ _
  have hv : b - d * (s + 1 : ℝ) ≤ g := le_max_left _ _
  have hg' : g ≤ d := by
    unfold g saving base
    exact max_le (by linarith only [hu]) hd
  have h0 : p / 2 ≤ b - g := by
    by_cases h : b - d * (s + 1 : ℝ) ≤ 0
    · rw [show g = 0 from max_eq_right h]; linarith only [hb, hl]
    · rw [show g = b - d * (s + 1 : ℝ) from max_eq_left (le_of_not_ge h)]
      linarith only [hu]
  have h1 : 2 * b - g ≤ p + d := by linarith only [hb, hv]
  have hm : 2 * (M : ℝ) ≤ B := by exact_mod_cast (show 2 * M ≤ B by unfold M; omega)
  have hm' : (B : ℝ) ≤ 2 * M + 1 := by
    exact_mod_cast (show B ≤ 2 * M + 1 by unfold M; omega)
  have nn : (0 : ℝ) ≤ n := by positivity
  have h2 : (n : ℝ) * p / 2 ≤ R := le_max_left _ _
  have h3 : (n : ℝ) * p - d * B / 2 ≤ R := le_max_right _ _
  have line : (n : ℝ) * p - d * M ≤ R + n * d / 2 := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h3, mul_le_mul_of_nonneg_left hm' hd, mul_le_mul_of_nonneg_left h hd]
  change R ≤ max ((n : ℝ) * p - d * M)
    (max (n * (b + g * s) - g * M) (n * (b - g))) ∧ _
  constructor
  · apply max_le
    · apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
      linarith only [mul_le_mul_of_nonneg_left h0 nn]
    · apply le_trans _ (le_max_left _ _)
      linarith only [mul_le_mul_of_nonneg_left hm hd]
  · refine max_le line (max_le ?_ ?_)
    · change (n : ℝ) * (b + g * s) - g * M ≤ R + n * d / 2
      have hnb := congrArg (fun x : ℝ => (n : ℝ) * x) hb
      dsimp only at hnb
      by_cases h : M ≤ n * s
      · have ht : (M : ℝ) ≤ (n : ℝ) * s := by exact_mod_cast h
        linarith only [hnb, line, mul_le_mul_of_nonneg_right hg' (sub_nonneg.mpr ht)]
      have ht : (n : ℝ) * s ≤ (M : ℝ) := by exact_mod_cast (le_of_not_ge h)
      by_cases high : n + 2 * (n * s) ≤ 2 * M
      · have hh : (n : ℝ) + 2 * (n * (s : ℝ)) ≤ 2 * M := by exact_mod_cast high
        linarith only [h2, mul_le_mul_of_nonneg_left h1 nn, mul_le_mul_of_nonneg_left hh hg]
      · have hh : (B : ℝ) ≤ (n : ℝ) + 2 * (n * (s : ℝ)) := by
          exact_mod_cast (show B ≤ n + 2 * (n * s) by unfold M at high; omega)
        linarith only [hnb, h3, mul_le_mul_of_nonneg_left ht hg, mul_le_mul_of_nonneg_left hh hd]
    · change (n : ℝ) * (b - g) ≤ R + n * d / 2
      linarith only [h2, mul_le_mul_of_nonneg_left h1 nn, mul_nonneg nn hg]

/-- Half-integer kinks attain the rounding bound once the continuous
curve is flat. -/
theorem gap_attained {n : ℕ} (hn : 1 ≤ n) (hd : 0 ≤ d)
    (he : p = d * (2 * (s : ℝ) + 1)) (hB : n * (2 * s + 1) ≤ B) :
    price n B s p d = relaxed n B p d + n * d / 2 := by
  have hl : 2 * d * s ≤ p := by linarith only [he, hd]
  have hu : p ≤ 2 * d * (s + 1 : ℝ) := by linarith only [he, hd]
  refine le_antisymm (rounding_gap hn hd hl hu).2 ?_
  have h : (n : ℝ) * (2 * (s : ℝ) + 1) ≤ B := by exact_mod_cast hB
  have hr : relaxed n B p d = n * p / 2 := by
    apply max_eq_left
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h hd]
  apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
  have hb : base p d s = d * (s + 1 : ℝ) := by rw [base, he]; ring
  have hg : saving p d s = 0 := by rw [saving, hb, sub_self, max_self]
  rw [hr, hg, hb, he]
  linarith

/-- Every minimizer of the finite model spreads the exceptional copies
over distinct slots when the raised endpoint has positive height. -/
theorem no_collisions {e z : Fin k → ℤ} (v : Valid a L B e z)
    (ha : a ≤ k) (hd : 0 ≤ d) (hp : 0 < p)
    (hl : 2 * d * s ≤ p) (hu : p ≤ 2 * d * (s + 1 : ℝ))
    (opt : (∑ i, score p ℓ d (e i) (z i)) ≤ price (k - a) B s p d) :
    ∀ i, e i ≤ 1 := by
  have hs := lower_price (ℓ := ℓ) v ha hd hl hu
  have hz : (∑ i, (surplus (e i) : ℝ)) * (p / 2) ≤ 0 := by linarith only [hs, opt]
  intro i
  by_contra h
  have ht : 0 < surplus (e i) := by unfold surplus; omega
  have hi : (0 : ℝ) < surplus (e i) := Int.cast_pos.mpr ht
  have hsum := single_le_sum (f := fun j => (surplus (e j) : ℝ))
    (fun _ _ => Int.cast_nonneg.mpr (le_max_right _ _)) (mem_univ i)
  exact (not_lt_of_ge hz) (mul_pos (hi.trans_le hsum) (by positivity))

/-- A sufficient reserve in the balanced family. It follows just from
kp = aℓ, 1 ≤ a ≤ k-a, p ≥ 4d and ℓ ≤ dL. -/
theorem reserves (ha : 0 < a) (hbal : a ≤ k - a) (hd : 0 < d)
    (hp : k * p = a * ℓ) (hbig : 4 * d ≤ p) (hL : ℓ ≤ d * L)
    (hs : 2 * d * s ≤ p) :
    ∃ G : ℕ, s + 1 ≤ L ∧ G ≤ L ∧ (k - a) * (s + 1) ≤ a * G ∧ p + d * G ≤ ℓ := by
  let n := k - a
  let T := n * (s + 1)
  let G := T / a + 1
  have cap : T ≤ a * G := by
    have h := Nat.mod_add_div T a
    have hmod := Nat.mod_lt T ha
    unfold G
    rw [mul_add, mul_one]
    omega
  have upper : a * G ≤ T + a := by
    have h := Nat.mod_add_div T a
    unfold G
    rw [mul_add, mul_one]
    omega
  have h0 : s + 1 ≤ G := by
    have h := (Nat.mul_le_mul_right (s + 1) hbal).trans cap
    exact le_of_mul_le_mul_left h ha
  have cost : p + d * G ≤ ℓ := by
    have hpos : (0 : ℝ) < a := by exact_mod_cast ha
    have hn : (a : ℝ) + n = k := by exact_mod_cast (show a + n = k by unfold n; omega)
    have hh : (a : ℝ) * G ≤ n * (s + 1 : ℝ) + a := by
      unfold T at upper
      exact_mod_cast upper
    have h1 : (a : ℝ) ≤ n := by exact_mod_cast hbal
    have h2 : d * (s + 2 : ℝ) ≤ p := by linarith only [hs, hbig]
    apply (mul_le_mul_left hpos).mp
    linarith only [mul_le_mul_of_nonneg_left hh hd.le, mul_le_mul_of_nonneg_left h1 hd.le,
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n), hp,
      congrArg (fun x : ℝ => x * p) hn]
  have room : G ≤ L := by
    have h : d * (G : ℝ) ≤ d * L := by linarith only [cost, hd, hbig, hL]
    exact_mod_cast (le_of_mul_le_mul_left h hd)
  exact ⟨G, h0.trans room, room, cap, cost⟩

/-- Oscillation after eliminating the zero-sum constraint when the
column difference is (-d,0,d). -/
def span3 (d z : ℝ) : ℝ :=
  max (max (1 - d * z) 0) (d * z) - min (min (1 - d * z) 0) (d * z)

/-- Closed form of the relaxed two-site linear program. -/
theorem two_columns {t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    IsLeast {v : ℝ | ∃ z : ℝ, 2 * |z| ≤ t ∧ span3 d z = v}
      (max (1 / 2) (1 - d * t / 2)) := by
  have value (z : ℝ) (hz : 0 ≤ d * z) (h : d * z ≤ 1 / 2) : span3 d z = 1 - d * z := by
    have h1 : 0 ≤ 1 - d * z := by linarith only [h]
    rw [span3, max_eq_left h1, max_eq_left (by linarith : d * z ≤ 1 - d * z),
      min_eq_right h1, min_eq_left hz, sub_zero]
  constructor
  · by_cases low : d * t ≤ 1
    · refine ⟨t / 2, ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        linarith
      · rw [value _ (by positivity) (by linarith only [low]),
          max_eq_right (by linarith only [low] : (1 : ℝ) / 2 ≤ 1 - d * t / 2)]
        ring
    · have he : d * ((1 / 2) / d) = 1 / 2 := mul_div_cancel₀ _ hd.ne'
      refine ⟨(1 / 2) / d, ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        apply (mul_le_mul_left hd).mp
        linarith only [he, lt_of_not_ge low]
      · rw [value _ (by positivity) he.le, he, max_eq_left
          (by linarith only [lt_of_not_ge low] : (1 : ℝ) - d * t / 2 ≤ 1 / 2)]
        ring
  · rintro v ⟨z, hz, h⟩
    have hlo : min (min (1 - d * z) 0) (d * z) ≤ 0 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h1 : 1 - d * z ≤ max (max (1 - d * z) 0) (d * z) :=
      (le_max_left _ _).trans (le_max_left _ _)
    have h2 : d * z ≤ max (max (1 - d * z) 0) (d * z) := le_max_right _ _
    have ht' : 2 * z ≤ t := by linarith only [hz, le_abs_self z]
    rw [← h, span3]
    exact max_le (by linarith only [h1, h2, hlo])
      (by linarith only [h1, hlo, mul_le_mul_of_nonneg_left ht' hd.le])

/-! ## Dual bounds for any number of sites -/

section Dual

variable {m r : ℕ}

/-- A probability distribution on the test points. -/
structure Law (w : Fin r → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  total : (∑ j, w j) = 1

def mean (w f : Fin r → ℝ) : ℝ := ∑ j, w j * f j

/-- The test at j applied to the row x with a correction v at index o. -/
def test (F : Fin m → Fin r → ℝ) (x : Fin m → ℝ)
    (v : ℝ) (o j : Fin r) : ℝ :=
  (∑ i, x i * F i j) + if j = o then v else 0

/-- Exchange the sums over tests and sites. -/
theorem weighted_identity (w : Fin r → ℝ) (F : Fin m → Fin r → ℝ)
    (x : Fin m → ℝ) (v : ℝ) (o : Fin r) :
    (∑ i, x i * mean w (F i)) + v * w o = ∑ j, w j * test F x v o j := by
  simp only [mean, test, mul_add, sum_add_distrib, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  congr 1
  · apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  · simp [mul_comm]

/-- A weighted average of the tests is a lower bound on the maximum. -/
theorem weighted_test {w : Fin r → ℝ} (hw : Law w) {F : Fin m → Fin r → ℝ}
    {x : Fin m → ℝ} {v C : ℝ} {o : Fin r} (h : ∀ j, test F x v o j ≤ C) :
    (∑ i, x i * mean w (F i)) + v * w o ≤ C := by
  calc
    _ = ∑ j, w j * test F x v o j := weighted_identity w F x v o
    _ ≤ ∑ j, w j * C := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hw.nonneg j)
    _ = C := by rw [← sum_mul, hw.total, one_mul]

/-- A trial point in the linear program for the oscillation. -/
def feasible (F : Fin m → Fin r → ℝ) (o : Fin r) (t : ℝ)
    (x : Fin m → ℝ) (l u : ℝ) : Prop :=
  (∑ i, x i) = 0 ∧ (∑ i, |x i|) ≤ t ∧ (∀ j, l ≤ test F x 1 o j ∧ test F x 1 o j ≤ u)

/-- Weak duality gives a checkable lower bound, including when the
column and row counts differ. -/
theorem lp_bound {μ ν : Fin r → ℝ} (hμ : Law μ) (hν : Law ν)
    {F : Fin m → Fin r → ℝ} {c β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ i, |mean μ (F i) - c - mean ν (F i)| ≤ β)
    {o : Fin r} {t l u : ℝ} {x : Fin m → ℝ} (hx : feasible F o t x l u) :
    μ o - ν o - β * t ≤ u - l := by
  obtain ⟨zero, budget, tests⟩ := hx
  have top := weighted_test hμ (fun j => (tests j).2)
  have bottom : l ≤ (∑ i, x i * mean ν (F i)) + 1 * ν o := by
    rw [weighted_identity]
    calc
      _ = ∑ j, ν j * l := by rw [← sum_mul, hν.total, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (tests j).1 (hν.nonneg j)
  have cost (i) : -(β * |x i|) ≤ x i * (mean μ (F i) - c - mean ν (F i)) := by
    apply neg_le.mp
    apply (neg_le_abs _).trans
    rw [abs_mul, mul_comm β]
    exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
  have total := sum_le_sum (s := univ) fun i _ => cost i
  simp only [sum_neg_distrib, ← mul_sum, mul_sub, sum_sub_distrib,
    ← sum_mul, zero, zero_mul, sub_zero] at total
  linarith only [top, bottom, total, mul_le_mul_of_nonneg_left budget hβ]

/-- Matching feasible values on the two sides certify the exact optimum.
This implication makes no assumption about the algorithm used to find them. -/
theorem lp_certificate {μ ν : Fin r → ℝ} (hμ : Law μ) (hν : Law ν)
    {F : Fin m → Fin r → ℝ} {c β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ i, |mean μ (F i) - c - mean ν (F i)| ≤ β)
    {o : Fin r} {t l u : ℝ} {x : Fin m → ℝ} (hx : feasible F o t x l u)
    (matchValue : u - l = μ o - ν o - β * t) :
    IsLeast {v : ℝ | ∃ y a b, feasible F o t y a b ∧ b - a = v} (u - l) := by
  refine ⟨⟨x, l, u, hx, rfl⟩, ?_⟩
  rintro v ⟨y, a, b, hy, h⟩
  rw [← h, matchValue]
  exact lp_bound hμ hν hβ hf hy

/-- Negative entries pay at most the uncertainty in the column price. -/
theorem column_floor (x : ℝ) {u v β : ℝ} (h : |u - v| ≤ β) :
    x * min u v - β * max (-x) 0 ≤ x * u := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right (neg_nonpos.mpr hx), mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hx
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_left (neg_nonneg.mpr hx')]
    have hn := (abs_nonneg _).trans h
    have hl : u - β ≤ min u v :=
      le_min (by linarith only [hn]) (by linarith only [(abs_le.mp h).2])
    linarith only [mul_le_mul_of_nonpos_left hl hx']

/-- Two laws give a common column price after centering by c.
The first law is used in slots without exceptional copies. -/
def dualColumn (μ ν : Fin r → ℝ) (c : ℝ) (f : Fin r → ℝ) : ℝ :=
  min (mean μ f - c) (mean ν f)

/-- A lower test in one slot, valid for any number of columns.
β controls the failure of the two laws to give a constant difference. -/
theorem dual_slot {μ ν : Fin r → ℝ} (hμ : Law μ) (hν : Law ν)
    {F : Fin m → Fin r → ℝ} {c β : ℝ}
    (hf : ∀ i, |mean μ (F i) - c - mean ν (F i)| ≤ β)
    {e : ℤ} (he : 0 ≤ e) {x : Fin m → ℝ} (hx : (∑ i, x i) = 1 - e)
    {C : ℝ} {o : Fin r} (ht : ∀ j, test F x (p - ℓ * e) o j ≤ C) :
    (∑ i, x i * dualColumn μ ν c (F i)) + (p - ℓ * e) * ν o +
      (1 - (e : ℝ) + surplus e) * (p * (μ o - ν o) + c) -
      β * (∑ i, max (-x i) 0) ≤ C := by
  by_cases hz : e = 0
  · have hw := weighted_test hμ ht
    have hs := sum_le_sum (s := univ) fun i _ => column_floor (x i) (hf i)
    simp only [sum_sub_distrib, ← mul_sum, mul_sub, ← sum_mul, hx] at hs
    have h0 : surplus 0 = 0 := by decide
    simp only [hz, h0, Int.cast_zero, mul_zero, sub_zero, add_zero, one_mul, dualColumn] at hs hw ⊢
    linarith only [hw, hs]
  · have hw := weighted_test hν ht
    have hcol (i) : x i * dualColumn μ ν c (F i) - β * max (-x i) 0 ≤
        x i * mean ν (F i) := by
      have h := hf i
      rw [abs_sub_comm] at h
      rw [dualColumn, min_comm]
      exact column_floor _ h
    have hs := sum_le_sum (s := univ) fun i _ => hcol i
    rw [sum_sub_distrib, ← mul_sum] at hs
    have h0 : surplus e = e - 1 := by unfold surplus; omega
    rw [h0, Int.cast_sub, Int.cast_one, show 1 - (e : ℝ) + ((e : ℝ) - 1) = 0 by ring]
    linarith only [hw, hs]

/-- General aggregate lower bound from two probability laws. The input
is the table of finite column tests. Columns need not be independent.
Any allowed sign or location of count changes is included. -/
theorem dual_total {μ ν : Fin r → ℝ} (hμ : Law μ) (hν : Law ν)
    {F : Fin m → Fin r → ℝ} {c β D : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ i, |mean μ (F i) - c - mean ν (F i)| ≤ β)
    (ha : a ≤ k) {e : Fin k → ℤ} (he : ∀ l, 0 ≤ e l) (hs : ∑ l, e l = (a : ℤ))
    (hp : k * p = a * ℓ) {x : Fin k → Fin m → ℝ} {b : Fin m → ℝ}
    (hr : ∀ l, ∑ i, x l i = 1 - e l) (hc : ∀ i, ∑ l, x l i = b i)
    (hd : (∑ l, ∑ i, max (-x l i) 0) ≤ D)
    {C : Fin k → ℝ} {o : Fin r}
    (ht : ∀ l j, test F (x l) (p - ℓ * e l) o j ≤ C l) :
    (∑ i, b i * dualColumn μ ν c (F i)) +
      (((k - a : ℕ) : ℝ) + ∑ l, (surplus (e l) : ℝ)) *
        (p * (μ o - ν o) + c) - β * D ≤ ∑ l, C l := by
  have h := sum_le_sum (s := univ) fun l _ => dual_slot hμ hν hf (he l) (hr l) (ht l)
  have columns : (∑ l, ∑ i, x l i * dualColumn μ ν c (F i)) =
      ∑ i, b i * dualColumn μ ν c (F i) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul, hc i]
  have shift : (∑ l, (p - ℓ * e l) * ν o) = 0 := by
    rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, ← Int.cast_sum, hs, Int.cast_natCast, hp, mul_comm ℓ, sub_self, zero_mul]
  have count : (∑ l, (1 - (e l : ℝ) + surplus (e l))) =
      ((k - a : ℕ) : ℝ) + ∑ l, (surplus (e l) : ℝ) := by
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Int.cast_sum, hs, Int.cast_natCast, Nat.cast_sub ha]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, columns, shift, add_zero,
    ← sum_mul, count, ← mul_sum] at h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hd hβ) _).trans h

/-- With an exact annihilator of all column differences the lower
bound is independent of the total number of transfers. -/
theorem exact_dual {μ ν : Fin r → ℝ} (hμ : Law μ) (hν : Law ν)
    {F : Fin m → Fin r → ℝ} {c : ℝ} (hf : ∀ i, mean μ (F i) - mean ν (F i) = c)
    (ha : a ≤ k) {e : Fin k → ℤ} (he : ∀ l, 0 ≤ e l) (hs : ∑ l, e l = (a : ℤ))
    (hp : k * p = a * ℓ) {x : Fin k → Fin m → ℝ} {b : Fin m → ℝ}
    (hr : ∀ l, ∑ i, x l i = 1 - e l) (hc : ∀ i, ∑ l, x l i = b i)
    {C : Fin k → ℝ} {o : Fin r}
    (ht : ∀ l j, test F (x l) (p - ℓ * e l) o j ≤ C l) :
    (∑ i, b i * mean ν (F i)) +
      (((k - a : ℕ) : ℝ) + ∑ l, (surplus (e l) : ℝ)) *
        (p * (μ o - ν o) + c) ≤ ∑ l, C l := by
  have heq (i) : mean μ (F i) - c = mean ν (F i) := by linarith only [hf i]
  have hz (i) : |mean μ (F i) - c - mean ν (F i)| ≤ 0 := by
    rw [heq, sub_self, abs_zero]
  have hh := dual_total hμ hν le_rfl hz ha he hs hp hr hc le_rfl ht
  simpa only [dualColumn, heq, min_self, zero_mul, sub_zero] using hh

end Dual

/-! ## Uneven exceptional counts

For each occupied slot i, h i is its signed mass in absolute value.
The proportion b i of that mass must cover the exceptional peak.
A common direction suffices even when the proportions differ.
-/

section Rays

variable {n r : ℕ}

/-- The corrective direction is rescaled separately in each row.
The total mass is preserved. In every adjusted row a common index l
still attains the largest test, even after paying for the peak at o. -/
theorem profile_mix (h b : Fin n → ℝ) (P : Fin r → ℝ) (o l : Fin r) {A : ℝ}
    (hne : l ≠ o) (hh : ∀ i, 0 ≤ h i) (hb : ∀ i, b i ≤ 1)
    (hm : (∑ i, h i * b i) = (∑ i, h i) * A) (ha : A < 1)
    (hl : ∀ j, P l ≤ P j) (hu : A ≤ P o - P l) :
    ∃ θ : Fin n → ℝ,
      (∀ i, 0 ≤ θ i ∧ θ i * (1 - (P o - P l)) ≤ 1 - b i) ∧
      (∑ i, h i * θ i) = ∑ i, h i ∧
      ∀ i j, -(h i) * (θ i * P j + if j = o then 1 - θ i - b i else 0)
        ≤ -(h i) * (θ i * P l + if l = o then 1 - θ i - b i else 0) := by
  let θ := fun i => (1 - b i) * (1 - A)⁻¹
  have pos := sub_pos.mpr ha
  have ht (i) : 0 ≤ θ i :=
    mul_nonneg (sub_nonneg.mpr (hb i)) (inv_pos.mpr pos).le
  have slack (i) : θ i * (1 - (P o - P l)) ≤ 1 - b i := by
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hu 1) (ht i))
    rw [show θ i = (1 - b i) * (1 - A)⁻¹ from rfl, mul_assoc, inv_mul_cancel₀ pos.ne', mul_one]
  refine ⟨θ, fun i => ⟨ht i, slack i⟩, ?_, ?_⟩
  · calc
      _ = (∑ i, h i * (1 - b i)) * (1 - A)⁻¹ := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        exact (mul_assoc _ _ _).symm
      _ = ((∑ i, h i) * (1 - A)) * (1 - A)⁻¹ := by
        simp only [mul_sub, mul_one, sum_sub_distrib, hm]
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ pos.ne', mul_one]
  · intro i j
    rw [if_neg hne, add_zero]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (hh i))
    by_cases hj : j = o
    · rw [if_pos hj, hj]
      linarith only [slack i]
    · rw [if_neg hj, add_zero]
      exact mul_le_mul_of_nonneg_left (hl j) (ht i)

/-- The two groups move copies in opposite directions. Rescaling
within the occupied group does not increase the total negative mass. -/
theorem paired_deficits (α : Fin r → ℝ) (q : Fin n → ℝ) {H : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = H) :
    (∑ j, max (-(H * α j)) 0) + (∑ i, ∑ j, max (q i * α j) 0) =
      H * (∑ j, |α j|) := by
  have hH : 0 ≤ H := hs ▸ sum_nonneg (fun i _ => hq i)
  rw [sum_comm (f := fun i j => max (q i * α j) 0), ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases ha : 0 ≤ α j
  · have h (i) : max (q i * α j) 0 = q i * α j := max_eq_left (mul_nonneg (hq i) ha)
    simp only [h, ← sum_mul, hs, max_eq_right (neg_nonpos.mpr (mul_nonneg hH ha)),
      abs_of_nonneg ha, zero_add]
  · have hn := le_of_not_ge ha
    have h (i) : max (q i * α j) 0 = 0 := max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hq i) hn)
    simp only [h, sum_const_zero, add_zero, max_eq_left
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hH hn)), abs_of_nonpos hn, mul_neg]

end Rays

#print axioms budget_bound
#print axioms aggregate
#print axioms supports
#print axioms lower_price
#print axioms distribute
#print axioms fill_line
#print axioms all_plans
#print axioms values
#print axioms attain_price
#print axioms exact_price
#print axioms rounding_gap
#print axioms gap_attained
#print axioms no_collisions
#print axioms reserves
#print axioms two_columns
#print axioms weighted_identity
#print axioms weighted_test
#print axioms lp_bound
#print axioms lp_certificate
#print axioms column_floor
#print axioms dual_slot
#print axioms dual_total
#print axioms exact_dual
#print axioms profile_mix
#print axioms paired_deficits

end IntegerFrontier
