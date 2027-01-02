import CycleResidues

/-!
# Finite words and prefix delays

Repeated letter names may group arbitrary primitive labels. The number
of labels in a group need not divide the period.
-/

noncomputable section
open Finset
namespace Cycle

variable {n : ℕ} {G : Type*} [DecidableEq G]

/-- Number of copies of b in the first m letters of the periodic word. -/
def wordCount (n : ℕ) (g : ℕ → G) (b : G) (m : ℕ) : ℕ :=
  ∑ i ∈ range m, if g (i % n) = b then 1 else 0

/-- Deficit of a letter relative to the proportional count. -/
def lag (n : ℕ) (g : ℕ → G) (b : G) (m : ℕ) : ℝ :=
  ((fiber n g b).card : ℝ) * m / n - wordCount n g b m

/-- Maximum deficit on one period, now including the empty prefix. -/
def delay (hn : 0 < n) (g : ℕ → G) (b : G) : ℝ :=
  (range n).sup' (nonempty_range_iff.mpr hn.ne') (lag n g b)

/-- Total delay over all letters. -/
def totalDelay [Fintype G] (hn : 0 < n) (g : ℕ → G) : ℝ :=
  ∑ b, delay hn g b

theorem word_remainder (g : ℕ → G) (b : G) {m : ℕ} (hm : m ≤ n) :
    wordCount n g b m = ((fiber n g b).filter (fun i => i < m)).card := by
  have e : (fiber n g b).filter (fun i => i < m) = (range m).filter (fun i => g i = b) := by
    ext i
    simp only [fiber, mem_filter, mem_range]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans_le hm,h.2⟩,h.1⟩⟩
  rw [e, card_filter]
  exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hm)]

theorem word_period (n : ℕ) (g : ℕ → G) (b : G) :
    wordCount n g b n = (fiber n g b).card := by
  unfold wordCount fiber
  rw [card_filter]
  exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem word_add (n q m : ℕ) (g : ℕ → G) (b : G) :
    wordCount n g b (n*q+m) = wordCount n g b (n*q) + wordCount n g b m := by
  simp only [wordCount, sum_range_add, Nat.mul_add_mod]

theorem word_periods (n q : ℕ) (g : ℕ → G) (b : G) :
    wordCount n g b (n*q) = q * (fiber n g b).card := by
  induction q with
  | zero => simp [wordCount]
  | succ q ih =>
    rw [Nat.mul_succ, word_add, ih, word_period, Nat.succ_mul]

/-- Primitive counts with p extra labels give exactly the periodic word count. -/
theorem word_quota (g : ℕ → G) (b : G) (q : ℕ) {p : ℕ} (hp : p ≤ n) :
    ∑ i ∈ fiber n g b, quota q p i = wordCount n g b (n*q+p) := by
  unfold quota
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter, word_add,
      word_periods, word_remainder g b hp, Nat.mul_comm]

theorem lag_period (hn : 0 < n) (g : ℕ → G) (b : G) :
    lag n g b n = 0 := by
  have hr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold lag
  rw [word_period, mul_div_cancel_right₀ _ hr, sub_self]

theorem lag_discrepancy (g : ℕ → G) (b : G) {t : ℕ} (ht : t ∈ range n) :
    lag n g b (t+1) = discrepancy n (fiber n g b) t := by
  have h : t + 1 ≤ n := mem_range.mp ht
  unfold lag discrepancy
  rw [word_remainder g b h]
  simp only [Nat.lt_succ_iff]

theorem delay_eq_price (hn : 0 < n) (g : ℕ → G) (b : G) :
    delay hn g b = price hn (fiber n g b) := by
  apply le_antisymm
  · refine sup'_le _ _ fun t ht => ?_
    cases t with
    | zero =>
      have t : n-1 ∈ range n := mem_range.mpr (by omega)
      have e := le_sup' (discrepancy n (fiber n g b)) t
      rw [← lag_discrepancy g b t, Nat.sub_add_cancel hn, lag_period hn] at e
      have z : lag n g b 0 = 0 := by simp [lag, wordCount]
      rw [z]
      exact e
    | succ t =>
      have t' : t ∈ range n := mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp ht))
      rw [lag_discrepancy g b t']
      exact le_sup' (discrepancy n (fiber n g b)) t'
  · refine price_le hn _ fun t ht => ?_
    rw [← lag_discrepancy g b ht]
    have e : t + 1 ≤ n := mem_range.mp ht
    rcases e.eq_or_lt with eq | lt
    · rw [eq, lag_period hn]
      have v := le_sup' (lag n g b) (mem_range.mpr hn)
      simpa only [lag, wordCount, range_zero, sum_empty, Nat.cast_zero, mul_zero, zero_div,
        sub_zero] using v
    · exact le_sup' (lag n g b) (mem_range.mpr lt)

/-- All possible words on a common period use the same cyclic field. -/
theorem word_bound [Fintype G] {X : Type*} [Fintype X] [Nonempty X]
    (hn : 0 < n) (F : ℕ → X → ℝ) (g : ℕ → G) :
    (∑ b, peak F (fiber n g b)) - fullPeak n F ≤ cost n F * totalDelay hn g := by
  unfold totalDelay
  simp_rw [delay_eq_price hn]
  exact price_of_grouping hn F g


/-- Start a periodic word a places later. -/
def rotateWord (n a : ℕ) (g : ℕ → G) (i : ℕ) : G :=
  g ((a+i)%n)

theorem word_concatenate (n a m : ℕ) (g : ℕ → G) (b : G) :
    wordCount n g b (a+m) = wordCount n g b a + wordCount n (rotateWord n a g) b m := by
  unfold wordCount rotateWord
  rw [sum_range_add]
  simp_rw [Nat.add_mod_mod]

theorem rotate_size (n a : ℕ) (g : ℕ → G) (b : G) :
    (fiber n (rotateWord n a g) b).card = (fiber n g b).card := by
  have h := word_concatenate n a n g b
  rw [Nat.add_comm a n] at h
  have e := word_add n 1 a g b
  rw [Nat.mul_one] at e
  rw [e, word_period, word_period] at h
  omega

theorem lag_rotate (n a m : ℕ) (g : ℕ → G) (b : G) :
    lag n (rotateWord n a g) b m = lag n g b (a+m) - lag n g b a := by
  unfold lag
  rw [rotate_size, word_concatenate, Nat.cast_add, Nat.cast_add]
  ring

theorem lag_repeat (hn : 0 < n) (q m : ℕ) (g : ℕ → G) (b : G) :
    lag n g b (n*q+m) = lag n g b m := by
  have hr : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold lag
  rw [word_add, word_periods, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

theorem lag_le_delay (hn : 0 < n) (g : ℕ → G) (b : G) (m : ℕ) :
    lag n g b m ≤ delay hn g b := by
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [lag_repeat hn]
  exact le_sup' (lag n g b) (mem_range.mpr (Nat.mod_lt _ hn))

theorem rotated_delay (hn : 0 < n) (a : ℕ) (g : ℕ → G) (b : G) :
    delay hn (rotateWord n a g) b = delay hn g b - lag n g b a := by
  apply le_antisymm
  · refine sup'_le _ _ fun m _ => ?_
    rw [lag_rotate]
    linarith [lag_le_delay hn g b (a+m)]
  · rw [sub_le_iff_le_add]
    refine sup'_le _ _ fun t _ => ?_
    have h := lag_le_delay hn (rotateWord n a g) b (n*a-a+t)
    have ha := Nat.le_mul_of_pos_left a hn
    rw [lag_rotate, show a+(n*a-a+t) = n*a+t by omega, lag_repeat hn] at h
    exact sub_le_iff_le_add.mp h

theorem counts_sum [Fintype G] (n : ℕ) (g : ℕ → G) (m : ℕ) :
    ∑ b, wordCount n g b m = m := by
  unfold wordCount
  rw [sum_comm]
  simp

theorem lag_zero_sum [Fintype G] (hn : 0 < n) (g : ℕ → G) (a : ℕ) :
    ∑ b, lag n g b a = 0 := by
  have hr : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have cards : ∑ b, ((fiber n g b).card : ℝ) = n := by
    simp_rw [← word_period]
    rw [← Nat.cast_sum, counts_sum]
  unfold lag
  simp_rw [div_eq_mul_inv]
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, cards, ← Nat.cast_sum, counts_sum]
  field_simp

/-- A change of starting position preserves the total grouping coefficient. -/
theorem rotation_invariant [Fintype G] (hn : 0 < n) (a : ℕ) (g : ℕ → G) :
    totalDelay hn (rotateWord n a g) = totalDelay hn g := by
  unfold totalDelay
  simp_rw [rotated_delay hn]
  rw [sum_sub_distrib, lag_zero_sum hn, sub_zero]

end Cycle
