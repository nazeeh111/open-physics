import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing two groups of peaks by moving copies of one root

A slot can be tested at either of two groups of peaks. Its costs are
real numbers. The sum of the larger costs over all slots is the
quantity to control. Adding an integer copy at one slot decreases
the first cost by a common positive step.

The main result `balance` includes integer capacity limits. Theorems
`unavoidable` and `attained` prove sharpness in this finite model.
`three_peaks` allows errors at the middle peak. The last theorem,
`common_order`, pairs two residual profiles after a bounded transfer.

These statements concern finite lists. The analytic construction of
the lists from polynomial peaks is separate.
-/

noncomputable section
open Finset

namespace PeakTransfer

variable {k : ℕ}

/-- Select the largest values, breaking ties arbitrarily. -/
theorem take_largest (f : Fin k → ℝ) (t : Finset (Fin k)) (d : ℕ) (hd : d ≤ t.card) :
    ∃ s ⊆ t, s.card = d ∧ ∀ i ∈ s, ∀ j ∈ t, j ∉ s → f j ≤ f i := by
  induction d generalizing t with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ d ih =>
    obtain ⟨a, ha, hmax⟩ := exists_max_image t f (card_pos.mp (by omega))
    have hcard : (t.erase a).card = t.card - 1 := card_erase_of_mem ha
    obtain ⟨s, hsub, hs, htop⟩ := ih (t.erase a) (by omega)
    have hne : a ∉ s := fun h => (mem_erase.mp (hsub h)).1 rfl
    refine ⟨insert a s, insert_subset ha (hsub.trans (erase_subset _ _)),
      ?_, ?_⟩
    · rw [card_insert_of_not_mem hne, hs]
    · intro i hi j hj hout
      rcases mem_insert.mp hi with rfl | hi
      · exact hmax j hj
      · exact htop i hi j (mem_erase.mpr ⟨fun h => hout (mem_insert.mpr (.inl h)), hj⟩)
          (fun h => hout (mem_insert.mpr (.inr h)))

/-- Rounding a real list of integer total preserves that total. Each error
has magnitude strictly below one, and any two errors differ by at most one. -/
theorem round_range (x : Fin k → ℝ) (m : ℤ) (hx : ∑ i, x i = (m : ℝ)) :
    ∃ u : Fin k → ℤ, (∑ i, u i) = m ∧
      (∀ i, |x i - (u i : ℝ)| < 1) ∧
      (∀ i j, (x i - (u i : ℝ)) - (x j - (u j : ℝ)) ≤ 1) := by
  let a : Fin k → ℤ := fun i => ⌊x i⌋
  let f : Fin k → ℝ := fun i => x i - (a i : ℝ)
  let t := univ.filter (fun i => 0 < f i)
  have lo (i) : 0 ≤ f i := sub_nonneg.mpr (Int.floor_le _)
  have hi (i) : f i < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  let d : ℤ := m - ∑ i, a i
  have hsum : (d : ℝ) = ∑ i, f i := by
    simp only [d, f, Int.cast_sub, Int.cast_sum, sum_sub_distrib, hx]
  have h0 : 0 ≤ d := by
    have h : (0 : ℝ) ≤ d := hsum.symm ▸ sum_nonneg (fun i _ => lo i)
    exact_mod_cast h
  have h1 : (d : ℝ) ≤ (t.card : ℝ) := by
    rw [hsum]
    calc
      _ ≤ ∑ i, if i ∈ t then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        split_ifs with h
        · exact (hi i).le
        · exact le_of_not_gt (fun hp => h (mem_filter.mpr ⟨mem_univ _, hp⟩))
      _ = _ := by rw [← sum_filter]; simp
  have hs : d ≤ (t.card : ℤ) := by exact_mod_cast h1
  obtain ⟨s, hst, hsc, htop⟩ := take_largest f t d.toNat (by omega)
  let u : Fin k → ℤ := fun i => a i + if i ∈ s then 1 else 0
  have raised (i) (h : i ∈ s) : x i - (u i : ℝ) = f i - 1 := by
    simp only [u, f, if_pos h, Int.cast_add, Int.cast_one]; ring
  have down (i) (h : i ∉ s) : x i - (u i : ℝ) = f i := by
    simp only [u, f, if_neg h, add_zero]
  refine ⟨u, ?_, ?_, ?_⟩
  · have hc : (s.card : ℤ) = m - ∑ i, a i := by
      change (s.card : ℤ) = d
      omega
    dsimp only [u]
    rw [sum_add_distrib, ← sum_filter]
    simp [hc]
  · intro i
    rw [abs_lt]
    by_cases h : i ∈ s
    · rw [raised i h]
      have ht : 0 < f i := (mem_filter.mp (hst h)).2
      constructor <;> linarith only [ht, hi i]
    · rw [down i h]
      constructor <;> linarith only [lo i, hi i]
  · intro i j
    by_cases h : i ∈ s
    · rw [raised i h]
      by_cases h' : j ∈ s
      · rw [raised j h']; linarith only [hi i, lo j]
      · rw [down j h']; linarith only [hi i, lo j]
    · rw [down i h]
      by_cases h' : j ∈ s
      · rw [raised j h']
        have hle : f i ≤ f j := by
          rcases lt_or_eq_of_le (lo i) with hpos | he
          · exact htop j h' i (mem_filter.mpr ⟨mem_univ _, hpos⟩) h
          · exact he ▸ lo j
        linarith only [hle]
      · rw [down j h']; linarith only [hi i, lo j]

/-- Integer capacity constraints survive any rounding of error below one. -/
theorem capacity {x : ℝ} {u a b : ℤ} (hu : |x - (u : ℝ)| < 1)
    (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) : a ≤ u ∧ u ≤ b := by
  have h := abs_lt.mp hu
  have left : (a : ℝ) < (u : ℝ) + 1 := by linarith
  have right : (u : ℝ) < (b : ℝ) + 1 := by linarith
  have l : a < u + 1 := by exact_mod_cast left
  have r : u < b + 1 := by exact_mod_cast right
  omega

/-- The number of cross pairs in any division of k slots into two sets. -/
theorem cross_pairs (a b : ℕ) (h : a + b = k) : a * b ≤ k * k / 4 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), ← h]
  nlinarith [sq_nonneg ((a:ℤ) - b)]

/-- The exact cut estimate before maximizing over the two set sizes. -/
theorem cut_bound (x : Fin k → ℝ) (A : Finset (Fin k)) {D : ℝ}
    (hd : ∀ i j, x i - x j ≤ D) :
    (k : ℝ) * (∑ i ∈ A, x i) ≤
      A.card * (∑ i, x i) + A.card * ((k - A.card : ℕ) : ℝ) * D := by
  let B := univ \ A
  have hu : A ⊆ univ := subset_univ _
  have hc : A.card + B.card = k := by
    rw [add_comm, show B = univ \ A from rfl, card_sdiff_add_card_eq_card hu,
      card_univ, Fintype.card_fin]
  have hb : ∑ j ∈ B, x j = (∑ j, x j) - ∑ i ∈ A, x i :=
    eq_sub_of_add_eq (sum_sdiff hu)
  have hsum : (∑ i ∈ A, ∑ j ∈ B, (x i - x j)) ≤ ∑ _i ∈ A, ∑ _j ∈ B, D :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hd i j
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hb] at hsum
  have hk : (k : ℝ) = A.card + (B.card : ℝ) := by exact_mod_cast hc.symm
  rw [show k - A.card = B.card by omega, hk]
  linarith only [hsum]

/-- The worst value of a(k-a)/k over integer a between 0 and k. -/
def height (k : ℕ) : ℝ := ((k * k / 4 : ℕ) : ℝ) / k

/-- Each slot selects one peak. Keep the number choosing each group
in the estimate, so that a deficit in one group's total can help. -/
theorem peak_cut (p q : Fin k → ℝ) {D : ℝ}
    (hd : ∀ i j, (p i - q i) - (p j - q j) ≤ D) :
    ∃ a b : ℕ, a + b = k ∧
      (k : ℝ) * (∑ i, max (p i) (q i)) ≤
       a * (∑ i, p i) + b * (∑ i, q i) + (a : ℝ) * b * D := by
  let A := univ.filter (fun i => q i < p i)
  have ha : A.card ≤ k := by simpa using card_le_univ A
  let b := k - A.card
  have hab : A.card + b = k := Nat.add_sub_of_le ha
  have hk : (k : ℝ) = A.card + (b : ℝ) := by exact_mod_cast hab.symm
  have hmax : (∑ i, max (p i) (q i)) =
      (∑ i, q i) + ∑ i ∈ A, (p i - q i) := by
    rw [show A = univ.filter (fun i => q i < p i) from rfl, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : q i < p i
    · rw [if_pos h, max_eq_left h.le]; ring
    · rw [if_neg h, max_eq_right (le_of_not_gt h), add_zero]
  have hcut := cut_bound (fun i => p i - q i) A hd
  simp only [sum_sub_distrib] at hcut
  refine ⟨A.card, b, hab, ?_⟩
  rw [hmax, sum_sub_distrib, mul_add, hk, add_mul]
  rw [hk] at hcut
  linarith only [hcut]

/-- If the differences have range D, choosing the best of two peaks
in each slot costs at most h_k D more than choosing one group globally. -/
theorem peak_price (hk : 0 < k) (p q : Fin k → ℝ) {D : ℝ}
    (hd : ∀ i j, (p i - q i) - (p j - q j) ≤ D) (hn : 0 ≤ D) :
    (∑ i, max (p i) (q i)) ≤ max (∑ i, p i) (∑ i, q i) + height k * D := by
  obtain ⟨a,b,hab,cut⟩ := peak_cut p q hd
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hmax := add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left (∑ i, p i) (∑ i, q i))
      (by positivity : (0 : ℝ) ≤ a))
    (mul_le_mul_of_nonneg_left (le_max_right (∑ i, p i) (∑ i, q i))
      (by positivity : (0 : ℝ) ≤ b))
  have hc : (a : ℝ) * b ≤ ((k * k / 4 : ℕ) : ℝ) := by
    exact_mod_cast cross_pairs a b hab
  have hsum : (a : ℝ) + b = k := by exact_mod_cast hab
  rw [← add_mul, hsum] at hmax
  apply (mul_le_mul_left hk').mp
  rw [mul_add, ← mul_assoc (k : ℝ) (height k) D, height, mul_div_cancel₀ _ hk'.ne']
  exact cut.trans (add_le_add hmax (mul_le_mul_of_nonneg_right hc hn))

/-- Real numbers of copies which equalize the difference of the two
peak costs. Here m can be zero for a transfer of existing copies. -/
def target (p q : Fin k → ℝ) (c : ℝ) (m : ℤ) (i : Fin k) : ℝ :=
  (m : ℝ) / k + (p i - q i - ((∑ j, p j) - (∑ j, q j)) / k) / c

/-- Cost at the first group after assigning u copies. -/
def shifted (p : Fin k → ℝ) (c : ℝ) (m : ℤ) (u : Fin k → ℤ) (i : Fin k) : ℝ :=
  p i + c * ((m : ℝ) / k - (u i : ℝ))

/-- Allocate m copies at common step c. Integer lower and upper limits
in each slot are respected whenever they contain the real target.
For transfers one can take m = 0 and use the available reserves as limits. -/
theorem balance (hk : 0 < k) (p q : Fin k → ℝ) {c : ℝ} (hc : 0 < c) (m : ℤ) :
    ∃ u : Fin k → ℤ, (∑ i, u i) = m ∧
      (∀ i, |target p q c m i - (u i : ℝ)| < 1) ∧
      (∀ i (a b : ℤ), (a : ℝ) ≤ target p q c m i → target p q c m i ≤ (b : ℝ) →
          a ≤ u i ∧ u i ≤ b) ∧
      (∀ i j, (shifted p c m u i - q i) - (shifted p c m u j - q j) ≤ c) ∧
      (∑ i, max (shifted p c m u i) (q i)) ≤
          max (∑ i, p i) (∑ i, q i) + height k * c := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hsum : ∑ i, target p q c m i = (m : ℝ) := by
    simp only [target, sum_add_distrib, ← sum_div, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk',
      sub_self, zero_div, add_zero]
    rw [← mul_sub, mul_div_assoc, mul_div_cancel₀ _ hk', mul_div_assoc,
      mul_div_cancel₀ _ hk', sub_self, zero_div, add_zero]
  obtain ⟨u, hu, err, hspan⟩ := round_range _ _ hsum
  have hcost (i) : shifted p c m u i - q i =
      ((∑ j, p j) - (∑ j, q j)) / k + c * (target p q c m i - (u i : ℝ)) := by
    dsimp only [shifted, target]
    rw [mul_sub, mul_sub, mul_add, mul_div_cancel₀ _ hc.ne']
    ring
  have hd (i j) : (shifted p c m u i - q i) - (shifted p c m u j - q j) ≤ c := by
    rw [hcost, hcost]
    linarith only [mul_le_mul_of_nonneg_left (hspan i j) hc.le]
  have hp : (∑ i, shifted p c m u i) = ∑ i, p i := by
    simp only [shifted, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk',
      ← Int.cast_sum, hu, sub_self, mul_zero, add_zero]
  refine ⟨u,hu,err,fun i _ _ => capacity (err i),hd,?_⟩
  have h := peak_price hk (shifted p c m u) q hd hc.le
  rw [hp] at h
  exact h

/-- Splitting as evenly as possible realizes the largest cut. -/
theorem middle_cut (k : ℕ) : (k / 2) * (k - k / 2) = k * k / 4 := by
  let a := k / 2
  let b := k - a
  have h : a + b = k := by omega
  have near : b = a ∨ b = a + 1 := by omega
  change a * b = k * k / 4
  refine le_antisymm (cross_pairs a b h) (Nat.le_of_lt_succ ?_)
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4), ← h]
  rcases near with he | he <;> rw [he] <;> nlinarith

/-- With both initial costs zero and floor(k/2) copies to distribute,
every integer assignment incurs at least h_k c. Negative entries are
allowed in this lower bound. -/
theorem unavoidable (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) (u : Fin k → ℤ)
    (hu : ∑ i, u i = ((k / 2 : ℕ) : ℤ)) :
    height k * c ≤ ∑ i, max (shifted (fun _ => 0) c ((k / 2 : ℕ) : ℤ) u i) 0 := by
  let r := ((k / 2 : ℕ) : ℝ) / k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    rw [show r = ((k / 2 : ℕ) : ℝ) / k from rfl, div_le_iff₀ hk', one_mul]
    exact_mod_cast Nat.div_le_self k 2
  have hl (i) : c * r * (1 - (u i : ℝ)) ≤
      max (shifted (fun _ => 0) c ((k / 2 : ℕ) : ℤ) u i) 0 := by
    by_cases h : u i ≤ 0
    · apply le_trans _ (le_max_left _ _)
      have h' : (u i : ℝ) ≤ 0 := by exact_mod_cast h
      simp only [shifted, zero_add, Int.cast_natCast, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc
      change r * (1 - (u i : ℝ)) ≤ r - (u i : ℝ)
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr') h']
    · apply le_trans _ (le_max_right _ _)
      have h' : (1 : ℝ) ≤ (u i : ℝ) := by exact_mod_cast (by omega : 1 ≤ u i)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hr) (sub_nonpos.mpr h')
  have ht : height k = r * ((k : ℝ) - ((k / 2 : ℕ) : ℝ)) := by
    rw [height, ← middle_cut, Nat.cast_mul, Nat.cast_sub (Nat.div_le_self k 2)]
    unfold r
    ring
  have h := sum_le_sum (s := univ) (fun i _ => hl i)
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Int.cast_sum, hu, Int.cast_natCast] at h
  rw [ht]
  linarith only [h]

/-- The example attaining the general constant needs at most one
copy per slot. Together with unavoidable, this gives the exact minimum. -/
theorem attained (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    ∃ u : Fin k → ℤ, (∑ i, u i) = ((k / 2 : ℕ) : ℤ) ∧
       (∀ i, u i = 0 ∨ u i = 1) ∧
       (∑ i, max (shifted (fun _ => 0) c ((k / 2 : ℕ) : ℤ) u i) 0) = height k * c := by
  obtain ⟨u, hu, _, caps, _, hle⟩ := balance hk (fun _ => 0) (fun _ => 0) hc (k / 2 : ℕ)
  refine ⟨u,hu,?_,le_antisymm ?_ (unavoidable hk hc.le u hu)⟩
  · intro i
    have h := caps i 0 1
    simp only [target, Int.cast_zero, Int.cast_one, Int.cast_natCast, sub_self, zero_div,
      add_zero] at h
    have ht := h (by positivity) (by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < k), one_mul]
      exact_mod_cast Nat.div_le_self k 2)
    omega
  · simpa using hle

/-- A centered list lies within its range of zero. -/
theorem centered (hk : 0 < k) (x : Fin k → ℝ) {D : ℝ} (hs : ∑ i, x i = 0)
    (hd : ∀ i j, x i - x j ≤ D) (i : Fin k) : |x i| ≤ D := by
  have hk' : (0 : ℝ) < k := by positivity
  have top := sum_le_sum (s := univ) fun j _ => hd i j
  have bot := sum_le_sum (s := univ) fun j _ => hd j i
  simp only [sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at top bot
  rw [abs_le]
  constructor
  · apply (mul_le_mul_left hk').mp
    linarith only [bot]
  · apply (mul_le_mul_left hk').mp
    linarith only [top]

/-- Subtraction in the same order also avoids adding the two ranges. -/
theorem ordered_difference (x y : Fin k → ℝ) {D : ℝ}
    (mx : Monotone x) (my : Monotone y)
    (rx : ∀ i j, x i - x j ≤ D) (ry : ∀ i j, y i - y j ≤ D) :
    ∀ i j, (x i - y i) - (x j - y j) ≤ D := by
  intro i j
  rcases le_total i j with h | h
  · linarith only [mx h, ry j i]
  · linarith only [my h, rx i j]

/-- Three ordered groups of peaks. Normalize the transfer step at the
right peak to zero and the one at the left to c. At the middle it is
a fraction θ of c. The same transfers work for any additive errors e
at the middle peak. The range D is common to all three original lists. -/
theorem three_peaks (hk : 0 < k) (P M R : Fin k → ℝ) {c D θ : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (sp : ∑ i, P i = 0) (sm : ∑ i, M i = 0) (sr : ∑ i, R i = 0)
    (mp : Monotone P) (mm : Monotone M) (mr : Monotone R)
    (rp : ∀ i j, P i - P j ≤ D) (rm : ∀ i j, M i - M j ≤ D)
    (rr : ∀ i j, R i - R j ≤ D) :
    ∃ u : Fin k → ℤ, (∑ i, u i) = 0 ∧ (∀ i, |(u i : ℝ)| < D / c + 1) ∧
      ∀ e : Fin k → ℝ,
        (∑ i, max (max (P i - c * (u i : ℝ)) (R i)) (M i - θ * c * (u i : ℝ) + e i)) ≤
          height k * (D + c) + ∑ i, |e i| := by
  obtain ⟨u,hs,err,_,_,bound⟩ := balance hk P R hc 0
  have small (i) : |(u i : ℝ)| < D / c + 1 := by
    have diff := centered hk (fun j => P j - R j) (by rw [sum_sub_distrib, sp, sr, sub_zero])
      (ordered_difference P R mp mr rp rr) i
    have h : |target P R c 0 i| ≤ D / c := by
      simp only [target, Int.cast_zero, zero_div, zero_add, sp, sr, sub_self, sub_zero,
        abs_div, abs_of_pos hc]
      exact div_le_div_of_nonneg_right diff hc.le
    rw [abs_lt]
    have ha := abs_le.mp h
    have hb := abs_lt.mp (err i)
    constructor <;> linarith only [ha, hb]
  refine ⟨u,hs,small,?_⟩
  intro e
  let W := fun i => max (P i - c * (u i : ℝ)) (R i)
  have outer : ∑ i, W i ≤ height k * c := by
    simpa only [W, shifted, Int.cast_zero, zero_div, zero_sub, mul_neg, ← sub_eq_add_neg,
      sp, sr, max_self, zero_add] using bound
  let B := fun i => θ * P i + (1 - θ) * R i
  have rest : 0 ≤ 1 - θ := sub_nonneg.mpr hθ'
  have sb : ∑ i, B i = 0 := by
    simp only [B, sum_add_distrib, ← mul_sum, sp, sr, mul_zero, add_zero]
  have mb : Monotone B := by
    intro i j h
    exact add_le_add (mul_le_mul_of_nonneg_left (mp h) hθ)
      (mul_le_mul_of_nonneg_left (mr h) rest)
  have rb (i j) : B i - B j ≤ D := by
    dsimp only [B]
    linarith only [mul_le_mul_of_nonneg_left (rp i j) hθ,
      mul_le_mul_of_nonneg_left (rr i j) rest]
  have inner := peak_price hk M B (ordered_difference M B mm mb rm rb) hD
  rw [sm, sb, max_self, zero_add] at inner
  have row (i) : max (W i) (M i - θ * c * (u i : ℝ) + e i) ≤
      W i + (max (M i) (B i) - B i) + |e i| := by
    have hL : P i - c * (u i : ℝ) ≤ W i := le_max_left _ _
    have hR : R i ≤ W i := le_max_right _ _
    have hB : B i - θ * c * (u i : ℝ) ≤ W i := by
      dsimp only [B]
      linarith only [mul_le_mul_of_nonneg_left hL hθ, mul_le_mul_of_nonneg_left hR rest]
    apply max_le
    · linarith only [le_max_right (M i) (B i), abs_nonneg (e i)]
    · linarith only [hB, le_max_left (M i) (B i), le_abs_self (e i)]
  have h := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sb, sub_zero] at h
  exact h.trans (by linarith only [inner, outer])

/-- A common-order estimate for two residual profiles. A and B measure
their shortfalls below (2-c) h_k per unit length. The shortfalls pay
for the excess range of the difference. -/
theorem profile_price (hk : 0 < k) (p q : Fin k → ℝ) {c L A B : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : (∑ i, p i) ≤ L * ((2 - c) * height k - A))
    (hq : (∑ i, q i) ≤ L * ((2 - c) * height k - B))
    (hd : ∀ i j, (p i - q i) - (p j - q j) ≤ L * (c + (A + B) / k)) :
    (∑ i, max (p i) (q i)) ≤ 2 * height k * L := by
  obtain ⟨a, b, hab, cut⟩ := peak_cut p q hd
  have hsum : (a : ℝ) + b = k := by exact_mod_cast hab
  have hk' : (0 : ℝ) < k := by positivity
  have hc' : (a : ℝ) * b ≤ k * height k := by
    rw [height, mul_div_cancel₀ _ hk'.ne']
    exact_mod_cast cross_pairs a b hab
  have deficit : (a : ℝ) * b * ((A + B) / k) ≤ a * A + b * B := by
    rw [← mul_div_assoc, div_le_iff₀ hk', ← hsum]
    linarith only [mul_nonneg (sq_nonneg (a : ℝ)) hA, mul_nonneg (sq_nonneg (b : ℝ)) hB]
  have total := add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ a))
    (mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ b))
  have parts := congrArg (fun z : ℝ => z * L * ((2 - c) * height k)) hsum
  dsimp only at parts
  apply (mul_le_mul_left hk').mp
  linarith only [cut, total, parts, mul_le_mul_of_nonneg_left deficit hL,
    mul_le_mul_of_nonneg_right hc' (mul_nonneg hL hc)]

/-- Pairing the lists in opposite orders does not increase the larger
of their ranges. The order can depend on the rounded counts. -/
theorem opposite (x y : Fin k → ℝ) {D : ℝ}
    (hx : ∀ i j, x i - x j ≤ D) (hy : ∀ i j, y i - y j ≤ D) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i j, x i + y (σ i) - (x j + y (σ j)) ≤ D := by
  -- A minimizing permutation cannot pair two strict rises.
  let F := fun (σ : Equiv.Perm (Fin k)) (i : Fin k) => x i * y (σ i)
  obtain ⟨σ, _, hmin⟩ := exists_min_image univ (fun σ => ∑ i, F σ i) univ_nonempty
  refine ⟨σ, ?_⟩
  intro i j
  by_cases hxij : x i ≤ x j
  · linarith only [hxij, hy (σ i) (σ j)]
  by_cases hyij : y (σ i) ≤ y (σ j)
  · linarith only [hyij, hx i j]
  have hne : i ≠ j := by intro h; exact hxij (le_of_eq (congrArg x h))
  let τ := (Equiv.swap i j).trans σ
  have step (l) : F τ l - F σ l =
      (if l = i then x i * (y (σ j) - y (σ i)) else 0) +
      (if l = j then x j * (y (σ i) - y (σ j)) else 0) := by
    by_cases hi : l = i
    · subst l; simp [F, τ, hne, mul_sub]
    by_cases hj : l = j
    · subst l; simp [F, τ, hne.symm, mul_sub]
    simp [F, τ, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  have diff : (∑ l, (F τ l - F σ l)) =
      x i * (y (σ j) - y (σ i)) + x j * (y (σ i) - y (σ j)) := by
    simp only [step, sum_add_distrib]
    simp
  rw [sum_sub_distrib] at diff
  have strict := mul_pos (sub_pos.mpr (lt_of_not_ge hxij)) (sub_pos.mpr (lt_of_not_ge hyij))
  linarith only [strict, diff, hmin τ (mem_univ τ)]

/-- A common order for the two residual profiles. X and Y are the
charges before the transfer, U and V are residual costs per unit
length. Assume the two profile estimates and t ≤ c L. If the initial
difference has range at most 4t, no slot needs to gain or lose more
than four copies. -/
theorem common_order (hk : 0 < k) (X Y U V : Fin k → ℝ) {t c L A B : ℝ}
    (ht : 0 < t) (hc : 0 ≤ c) (hL : 0 ≤ L) (hstep : t ≤ L * c)
    (sx : ∑ i, X i = 0) (sy : ∑ i, Y i = 0)
    (hr : ∀ i j, (Y i - X i) - (Y j - X j) ≤ 4 * t)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : (∑ i, U i) ≤ (2 - c) * height k - A)
    (hv : (∑ i, V i) ≤ (2 - c) * height k - B)
    (hd : ∀ i j, (U i - V i) - (U j - V j) ≤ c + (A + B) / k) :
    ∃ u : Fin k → ℤ, (∑ i, u i) = 0 ∧ (∀ i, |u i| ≤ 4) ∧
      ∃ σ : Equiv.Perm (Fin k),
        (∑ i, max (X i + L * U (σ i)) (Y i - t * (u i : ℝ) + L * V (σ i))) ≤
          2 * height k * L := by
  obtain ⟨u, hs, _, caps, span, _⟩ := balance hk Y X ht 0
  have small (i) : |u i| ≤ 4 := by
    have h : |target Y X t 0 i| ≤ 4 := by
      simp only [target, Int.cast_zero, zero_div, zero_add, sy, sx, sub_self, sub_zero,
        abs_div, abs_of_pos ht]
      rw [div_le_iff₀ ht]
      exact centered hk (fun j => Y j - X j) (by rw [sum_sub_distrib, sy, sx, sub_zero]) hr i
    rw [abs_le] at h ⊢
    exact caps i (-4) 4 (by simpa using h.1) (by simpa using h.2)
  let D := L * (c + (A + B) / k)
  have hD : t ≤ D := hstep.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hL)
  let x := fun i => X i - (Y i - t * (u i : ℝ))
  let y := fun i => L * (U i - V i)
  have hx (i j) : x i - x j ≤ D := by
    have h := (span j i).trans hD
    simp only [shifted, Int.cast_zero, zero_div] at h
    dsimp only [x]
    linarith only [h]
  have hy (i j) : y i - y j ≤ D := by
    dsimp only [y, D]
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hd i j) hL
  obtain ⟨σ, hrange⟩ := opposite x y hx hy
  refine ⟨u, hs, small, σ, profile_price hk _ _ hc hL hA hB ?_ ?_ ?_⟩
  · rw [sum_add_distrib, sx, zero_add, ← mul_sum, Equiv.sum_comp σ U]
    exact mul_le_mul_of_nonneg_left hu hL
  · rw [sum_add_distrib, sum_sub_distrib, sy, ← mul_sum, ← Int.cast_sum, hs, Int.cast_zero,
      mul_zero, sub_zero, zero_add, ← mul_sum, Equiv.sum_comp σ V]
    exact mul_le_mul_of_nonneg_left hv hL
  · intro i j
    have h := hrange i j
    dsimp only [x, y, D] at h
    linarith only [h]

#print axioms take_largest
#print axioms round_range
#print axioms capacity
#print axioms cross_pairs
#print axioms cut_bound
#print axioms peak_cut
#print axioms peak_price
#print axioms balance
#print axioms middle_cut
#print axioms unavoidable
#print axioms attained
#print axioms centered
#print axioms ordered_difference
#print axioms three_peaks
#print axioms profile_price
#print axioms opposite
#print axioms common_order

end PeakTransfer
