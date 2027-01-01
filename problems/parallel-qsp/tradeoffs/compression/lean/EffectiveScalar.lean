import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite parts of the sorted-row discrepancy estimate. Each function on
natural numbers lists the entries placed in one group. Only rows below q
are read. The hypotheses on two such functions are the two comparisons
enforced by the sorting rule.
-/

noncomputable section
open Finset
namespace Tradeoffs.EffectiveScalar

private theorem sumSq (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i)^2 + (f j)^2 - (2 * f i) * f j) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    linarith [sq_nonneg (f i - f j)]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul] at h
  linarith

private theorem spread (s : Finset ℕ) (f : ℕ → ℝ) {r : ℕ} (hr : r ∈ s) :
    (∑ i ∈ s, (f i - f r)^2) ≤
        (s.card:ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i)^2 := by
  have hcard : 1 ≤ s.card := card_pos.mpr ⟨r, hr⟩
  have h := sumSq (s.erase r) (fun i => f i - f r)
  rw [sum_erase_eq_sub hr, sum_erase_eq_sub hr, card_erase_of_mem hr,
    Nat.cast_sub hcard, Nat.cast_one] at h
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
    nsmul_eq_mul, ← sum_mul, ← mul_sum] at h ⊢
  linarith

def Opposite (x y : ℕ → ℝ) (q : ℕ) : Prop :=
  ∀ r < q, (∑ s ∈ range r, (x s - y s)) * (x r - y r) ≤ 0

def Separated (x y : ℕ → ℝ) (q : ℕ) : Prop :=
  ∀ r < q, ∀ s < r, x r ≤ x s ∧ x r ≤ y s ∧ y r ≤ x s ∧ y r ≤ y s

private theorem step (a b : ℝ) (h : a*b ≤ 0) :
    |a+b| ≤ max |a| |b| := by
  rcases le_total a 0 with ha | ha
  · rcases ha.eq_or_lt with ha | ha
    · simp [ha]
    have hb : 0 ≤ b := le_of_not_gt fun h' => (not_lt_of_ge h) (mul_pos_of_neg_of_neg ha h')
    apply abs_le_max_abs_abs (a := a) (c := b) <;> linarith
  · rcases ha.eq_or_lt with ha | ha
    · simp [← ha]
    have hb : b ≤ 0 := le_of_not_gt fun h' => (not_lt_of_ge h) (mul_pos ha h')
    rw [max_comm]
    apply abs_le_max_abs_abs (a := b) (c := a) <;> linarith

theorem finalGap (x y : ℕ → ℝ) (q : ℕ) (h : Opposite x y q)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ i < q, |x i - y i| ≤ D) :
    |∑ i ∈ range q, (x i - y i)| ≤ D := by
  induction q with
  | zero => simpa using hD
  | succ q ih =>
    have h1 : Opposite x y q := fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 := ih h1 (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    rw [sum_range_succ]
    exact le_trans (step _ _ (h q (Nat.lt_succ_self q)))
      (max_le h2 (hb q (Nat.lt_succ_self q)))

private theorem moved (a b c d : ℝ)
    (h : (a ≤ c ∧ a ≤ d ∧ b ≤ c ∧ b ≤ d) ∨
         (c ≤ a ∧ d ≤ a ∧ c ≤ b ∧ d ≤ b)) :
    (a-b)^2 ≤ (c-a)^2 + (d-b)^2 := by
  rcases h with ⟨hac, had, hbc, hbd⟩ | ⟨hca, hda, hcb, hdb⟩
  · rcases le_total a b with hab | hba
    · exact le_add_of_le_of_nonneg (sq_le_sq' (by linarith) (by linarith))
        (sq_nonneg _)
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (sq_le_sq' (by linarith) (by linarith))
  · rcases le_total a b with hab | hba
    · have h1 : (a-b)^2 ≤ (b-d)^2 := sq_le_sq' (by linarith) (by linarith)
      linarith [sq_nonneg (c-a)]
    · have h1 : (a-b)^2 ≤ (a-c)^2 := sq_le_sq' (by linarith) (by linarith)
      linarith [sq_nonneg (d-b)]

def total (q : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range q, x i

def mass (q : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range q, (x i)^2

theorem twoGroups {q : ℕ} (hq : 0 < q) (x y : ℕ → ℝ)
    (h : Opposite x y q) (hs : Separated x y q) :
    (q:ℝ) * ((total q x)^2 + (total q y)^2) -
    2*((q:ℝ)-1)*total q x*total q y ≤ (q:ℝ)*(mass q x + mass q y) := by
  obtain ⟨r, hr, hb⟩ := exists_max_image (range q) (fun i => |x i - y i|)
    (nonempty_range_iff.mpr (Nat.ne_of_gt hq))
  have hm := finalGap x y q h (abs_nonneg (x r-y r)) (fun i hi => hb i (mem_range.mpr hi))
  rw [sum_sub_distrib] at hm
  have hcross :
      (∑ _i ∈ (range q).erase r, (x r - y r)^2) ≤
      ∑ i ∈ (range q).erase r, ((x i - x r)^2 + (y i - y r)^2) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hne, hmem⟩ := mem_erase.mp hi
    apply moved
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact Or.inl (hs r (mem_range.mp hr) i hl)
    · obtain ⟨a,b,c,d⟩ := hs i (mem_range.mp hmem) r hl
      exact Or.inr ⟨a,c,b,d⟩
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hr, card_range, Nat.cast_sub hq,
    Nat.cast_one, sum_erase_eq_sub hr] at hcross
  simp only [sub_self, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero, sub_zero,
    sum_add_distrib] at hcross
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hw := mul_le_mul_of_nonneg_left (sq_le_sq.mpr hm) (sub_nonneg.mpr hq')
  have hx := spread (range q) x hr
  have hy := spread (range q) y hr
  rw [card_range] at hx hy
  unfold total mass
  linarith only [hx, hy, hw, hcross]


private theorem combined {a b q T P N A B : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ b) (hq : 0 ≤ q)
    (cross : q * (b * A + a * B) + 2 * (q - 1) * T^2 ≤ q * (b*P + a*N))
    (pos : T^2 ≤ a*A) (neg : T^2 ≤ b*B) (rest : T^2 ≤ b*q*N) :
    (a+b)*((a+b)*q-a)*T^2 ≤ a*b^2*q*(P+N) := by
  have hb' := le_trans ha hb
  have h1 := mul_le_mul_of_nonneg_left cross (mul_nonneg ha hb')
  have h2 := mul_le_mul_of_nonneg_left pos (mul_nonneg hq (sq_nonneg b))
  have h3 := mul_le_mul_of_nonneg_left neg (mul_nonneg hq (sq_nonneg a))
  have h4 := mul_le_mul_of_nonneg_left rest (mul_nonneg ha (sub_nonneg.mpr hb))
  linarith only [h1, h2, h3, h4]

/-- The squared sharp bound at the actual sign multiplicities.
Let k = a+b. The asserted coefficient squared in front of k times
the total mass is 4 a b² q / (k² (kq-a)). -/
theorem sortedRows {q a b : ℕ} (hq : 0 < q) (hab : a ≤ b)
    (x y : ℕ → ℕ → ℝ)
    (hp : ∀ i < a, 0 ≤ total q (x i))
    (hn : ∀ j < b, total q (y j) ≤ 0)
    (hz : (∑ i ∈ range a, total q (x i)) + (∑ j ∈ range b, total q (y j)) = 0)
    (ho : ∀ i < a, ∀ j < b, Opposite (x i) (y j) q)
    (hs : ∀ i < a, ∀ j < b,
        Separated (x i) (y j) q ∨ Separated (fun r => -x i r) (fun r => -y j r) q) :
    ((a:ℝ) + b) * (((a:ℝ) + b)*q-a) *
      ((∑ i ∈ range a, |total q (x i)|) + (∑ j ∈ range b, |total q (y j)|))^2 ≤
    4 * a * (b:ℝ)^2 * q *
      ((∑ i ∈ range a, mass q (x i)) + (∑ j ∈ range b, mass q (y j))) := by
  have hp' : (∑ i ∈ range a, |total q (x i)|) = ∑ i ∈ range a, total q (x i) :=
    sum_congr rfl fun i hi => abs_of_nonneg (hp i (mem_range.mp hi))
  have hn' : (∑ j ∈ range b, |total q (y j)|) = -(∑ j ∈ range b, total q (y j)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj => abs_of_nonpos (hn j (mem_range.mp hj))
  let T := ∑ i ∈ range a, total q (x i)
  have ht : (∑ j ∈ range b, total q (y j)) = -T := by unfold T; linarith
  rw [hp', hn', ht]
  have pos := sumSq (range a) (fun i => total q (x i))
  have neg := sumSq (range b) (fun i => total q (y i))
  rw [card_range] at pos neg
  rw [ht, neg_sq] at neg
  have small : (∑ j ∈ range b, total q (y j)^2) ≤
      (q:ℝ) * ∑ j ∈ range b, mass q (y j) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    simpa only [card_range] using sumSq (range q) (y j)
  have rest : T^2 ≤ (b:ℝ)*q * ∑ j ∈ range b, mass q (y j) := by
    rw [mul_assoc]
    exact le_trans neg (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg b))
  have cross : (q:ℝ) * ((b:ℝ)*(∑ i ∈ range a, total q (x i)^2) +
        (a:ℝ)*(∑ j ∈ range b, total q (y j)^2)) + 2*((q:ℝ)-1)*T^2 ≤
      (q:ℝ) * ((b:ℝ)*(∑ i ∈ range a, mass q (x i)) +
        (a:ℝ)*(∑ j ∈ range b, mass q (y j))) := by
    have pair : ∀ i ∈ range a, ∀ j ∈ range b,
      (q:ℝ)*((total q (x i))^2+(total q (y j))^2) -
        2*((q:ℝ)-1)*total q (x i)*total q (y j) ≤
      (q:ℝ)*(mass q (x i)+mass q (y j)) := by
      intro i hi j hj
      have hij := ho i (mem_range.mp hi) j (mem_range.mp hj)
      rcases hs i (mem_range.mp hi) j (mem_range.mp hj) with ordered | reflected
      · exact twoGroups hq _ _ hij ordered
      have opp : Opposite (fun r => -x i r) (fun r => -y j r) q := by
        intro r hr
        simp only [neg_sub_neg, sum_sub_distrib]
        have hh := hij r hr
        rw [sum_sub_distrib] at hh
        linarith only [hh]
      simpa only [total, mass, sum_neg_distrib, neg_sq, mul_neg, neg_mul, neg_neg]
        using twoGroups hq _ _ opp reflected
    have summed := sum_le_sum (s := range a) fun i hi =>
      sum_le_sum (s := range b) (pair i hi)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const,
      nsmul_eq_mul, card_range, ht] at summed
    unfold T at *
    linarith only [summed]
  have h := combined (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) (Nat.cast_nonneg q)
      cross pos neg rest
  unfold T at *
  linarith only [h]


/-- The opposite inequality on the two-level examples scaled by kq.
The integers p i count how many high entries go to group i. -/
theorem twoLevelLower (k a q : ℕ) (p : ℕ → ℕ)
    (hsum : (∑ i ∈ range k, (p i : ℝ)) = (a:ℝ)) :
    2 * (q:ℝ) * a * ((k:ℝ)-a) ≤
      ∑ i ∈ range k, |(q:ℝ)*((k:ℝ)*p i-a)| := by
  have hp : ∀ i ∈ range k,
      (q:ℝ)*(a + ((k:ℝ)-2*a)*p i) ≤ |(q:ℝ)*((k:ℝ)*p i-a)| := by
    intro i _
    by_cases h : p i = 0
    · simp only [h, Nat.cast_zero, mul_zero, add_zero, zero_sub, mul_neg, abs_neg]
      exact le_abs_self _
    · have hi : (1:ℝ) ≤ p i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      apply le_trans _ (le_abs_self _)
      have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.mpr hi)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h := sum_le_sum hp
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_range, hsum] at h
  linarith only [h]

/-- Equalizing the high counts attains the lower bound. -/
theorem twoLevelAttained (k a q : ℕ) (ha : a ≤ k) (p : ℕ → ℕ)
    (hsum : (∑ i ∈ range k, (p i : ℝ)) = (a:ℝ))
    (hp : ∀ i < k, p i = 0 ∨ p i = 1) :
    (∑ i ∈ range k, |(q:ℝ)*((k:ℝ)*p i-a)|) =
       2 * (q:ℝ) * a * ((k:ℝ)-a) := by
  have hu : ∀ i ∈ range k,
      |(q:ℝ)*((k:ℝ)*p i-a)| = (q:ℝ)*(a + ((k:ℝ)-2*a)*p i) := by
    intro i hi
    rcases hp i (mem_range.mp hi) with h | h
    · rw [h, Nat.cast_zero, mul_zero, zero_sub, mul_neg, abs_neg,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      ring
    · rw [h, Nat.cast_one, mul_one]
      have hl : (a:ℝ) ≤ k := by exact_mod_cast ha
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hl))]
      ring
  rw [sum_congr rfl hu]
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_range, hsum]
  ring

/-- Substituting the mass of a copies of kq-a and kq-a copies of -a
makes the squared lower and upper expressions identical. -/
theorem twoLevelIdentity (k a q : ℝ) :
    k*(k*q-a)*(2*q*a*(k-a))^2 =
      4*a*(k-a)^2*q*(a*(k*q-a)^2 + (k*q-a)*(-a)^2) := by
  ring

end Tradeoffs.EffectiveScalar
