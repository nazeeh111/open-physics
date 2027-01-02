import CycleSimplex

/-!
# Simultaneous grouping from a single cycle

A partition is encoded by a map from label indices to group names.
Empty groups are harmless. The point at which one group is evaluated
may differ from every other group's point.
-/

noncomputable section
open Finset
namespace Cycle

variable {X G : Type*} {n : ℕ} {F : ℕ → X → ℝ} {M : ℕ → ℝ} {L : ℝ}

/-- The discrepancy of a group on the prefix ending at edge t. -/
def discrepancy (n : ℕ) (A : Finset ℕ) (t : ℕ) : ℝ :=
  (A.card : ℝ) * ((t + 1 : ℕ) : ℝ) / n - ((A.filter (· ≤ t)).card : ℝ)

/-- The maximum prefix discrepancy, including the full prefix. -/
def price (hn : 0 < n) (A : Finset ℕ) : ℝ :=
  (range n).sup' (nonempty_range_iff.mpr hn.ne') (discrepancy n A)

/-- The group of labels with one name. -/
def fiber [DecidableEq G] (n : ℕ) (g : ℕ → G) (b : G) : Finset ℕ :=
  (range n).filter (fun i => g i = b)

/-- The log value of the group at one test. -/
def groupLog (F : ℕ → X → ℝ) (A : Finset ℕ) (x : X) : ℝ :=
  ∑ i ∈ A, F i x

theorem vertex_group (n : ℕ) (A : Finset ℕ) (t : ℕ) :
    ∑ i ∈ A, vertex n t i = discrepancy n A t := by
  unfold vertex discrepancy
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_boole, mul_div_assoc]

theorem vertex_group_le (hn : 0 < n) (A : Finset ℕ) (t : ℕ) (ht : t ∈ range n) :
    ∑ i ∈ A, vertex n t i ≤ price hn A := by
  rw [vertex_group]
  exact le_sup' (discrepancy n A) ht

theorem price_le (hn : 0 < n) (A : Finset ℕ) {r : ℝ}
    (h : ∀ t ∈ range n, discrepancy n A t ≤ r) : price hn A ≤ r :=
  sup'_le _ _ h

theorem group_support (hn : 0 < n) (A : Finset ℕ)
    {p : ℕ → ℝ} (hp : Probability n p) : ∑ i ∈ A, blend n p i ≤ price hn A := by
  unfold blend
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ range n, p t * price hn A := by
      refine sum_le_sum fun t ht => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (vertex_group_le hn A t ht) (hp.1 t ht)
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

/-- One shared vector of offsets works for all subsets and all tests. -/
theorem common_offsets (hn : 0 < n) (h : InSimplex n F L) :
    ∃ c : ℕ → ℝ, ∑ i ∈ range n, c i = 0 ∧
      ∀ A ⊆ range n, ∀ x : X,
        groupLog F A x ≤
            (A.card : ℝ) * mean n (fun i => F i x) + (∑ i ∈ A, c i) + L * price hn A := by
  obtain ⟨hL, c, hc, he⟩ := h
  refine ⟨c, hc, ?_⟩
  intro A hA x
  obtain ⟨p, hp, heq⟩ := he x
  have terms := sum_congr (s₁ := A) rfl fun i hi => heq i (hA hi)
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at terms
  unfold groupLog
  linarith [mul_le_mul_of_nonneg_left (group_support hn A hp) hL]

theorem simplex_grouping [Fintype G] [DecidableEq G] (hn : 0 < n)
    (hs : InSimplex n F L) {H : ℝ}
    (bound : ∀ x, ∑ i ∈ range n, F i x ≤ H)
    (g : ℕ → G) (x : G → X) :
    ∑ b, groupLog F (fiber n g b) (x b) ≤
             H + L * ∑ b, price hn (fiber n g b) := by
  obtain ⟨c, hc, h⟩ := common_offsets hn hs
  let a := H / n
  have ha : (n : ℝ) * a = H := by
    have hr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    unfold a
    field_simp
  have hmean (y : X) : mean n (fun i => F i y) ≤ a :=
    div_le_div_of_nonneg_right (bound y) (Nat.cast_nonneg n)
  calc
    _ ≤ ∑ b, ((∑ i ∈ fiber n g b, (a + c i)) +
                    L * price hn (fiber n g b)) := by
      refine sum_le_sum fun b _ => ?_
      have hb := h (fiber n g b) (filter_subset _ _) (x b)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact hb.trans (add_le_add_right (add_le_add_right
        (mul_le_mul_of_nonneg_left (hmean (x b)) (Nat.cast_nonneg _)) _) _)
    _ = _ := by
      unfold fiber
      rw [sum_add_distrib, sum_fiberwise, ← mul_sum, sum_add_distrib, hc, add_zero,
        sum_const, card_range, nsmul_eq_mul, ha]

/-- A single system of cyclic caps implies every partition bound at once. -/
theorem simultaneous [Fintype G] [DecidableEq G] [Nonempty X] (hn : 0 < n)
    (h : Caps n F M) {H : ℝ} (bound : ∀ x, ∑ i ∈ range n, F i x ≤ H)
    (g : ℕ → G) (x : G → X) :
    ∑ b, groupLog F (fiber n g b) (x b) ≤
      H + (∑ t ∈ range n, M t) * ∑ b, price hn (fiber n g b) :=
  simplex_grouping hn (caps_simplex hn h) bound g x

/-- A real row majorized by grouped tests has the same upper bound. -/
theorem majorized [Fintype G] [DecidableEq G] [Nonempty X] (hn : 0 < n)
    (h : Caps n F M) {H : ℝ} (bound : ∀ x, ∑ i ∈ range n, F i x ≤ H)
    (g : ℕ → G) (y : G → ℝ)
    (hy : ∀ b, ∃ x, y b ≤ groupLog F (fiber n g b) x) :
    ∑ b, y b ≤ H + (∑ t ∈ range n, M t) * ∑ b, price hn (fiber n g b) := by
  choose x hx using hy
  exact (sum_le_sum fun b _ => hx b).trans (simultaneous hn h bound g x)

end Cycle
