import Envelope

/-!
# Unequal packet degrees in the lower construction

This module converts a per-root log gain in an unmarked packet
into the advertised coefficient. It uses only the degree sum,
the two allowed sizes and an upper bound on the marked count.
-/

noncomputable section
open Finset
namespace Alignment

variable {k j n : ℕ} {S L : ℝ}

theorem marker_index (hk : 2 ≤ k) (hS : 0 < S) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k/2 ∧ E k S = gain k S j := by
  obtain ⟨j,hj,v⟩ := E_half_attained (by omega : 0 < k) hS.le
  refine ⟨j,?_,hj,v⟩
  by_contra! u
  have z : j = 0 := by omega
  rw [z,gain,Nat.cast_zero,min_eq_left hS.le,zero_mul] at v
  have K : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have a : 0 < factor k 1 := by
    unfold factor
    rw [Nat.cast_one]
    exact sub_pos.mpr ((div_lt_one (by linarith only [K] : (0:ℝ) < k)).mpr K)
  have b : 0 < gain k S 1 := mul_pos (lt_min (by norm_num) hS) a
  exact (b.trans_le (gain_le S (by omega : 1 ≤ k))).ne v.symm

theorem degree_count (hk : 0 < k) (hj : j ≤ k) (d : ℕ → ℕ) {q : ℕ}
    (sum : ∑ i ∈ range k, d i = n)
    (sizes : ∀ i < k, q ≤ d i ∧ d i ≤ q+1) {A : Finset ℕ}
    (sub : A ⊆ range k) (marked : A.card ≤ j) :
    ((k:ℝ)-j)*((n:ℝ)-j) ≤ k * ((∑ i ∈ range k \ A, d i : ℕ):ℝ) := by
  let U := ∑ i ∈ range k \ A, d i
  have lower : (k-j)*q ≤ U := by
    have a : k-j ≤ (range k \ A).card := by
      rw [card_sdiff sub,card_range]
      omega
    refine (Nat.mul_le_mul_right q a).trans ?_
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (sizes i (mem_range.mp (mem_sdiff.mp hi).1)).1
  have rest : n ≤ U + j*(q+1) := by
    have a : ∑ i ∈ A, d i ≤ ∑ _ ∈ A, (q+1) :=
      sum_le_sum fun i hi => (sizes i (mem_range.mp (sub hi))).2
    rw [sum_const,smul_eq_mul] at a
    have h : U + ∑ i ∈ A, d i = n := (sum_sdiff sub).trans sum
    rw [← h]
    exact Nat.add_le_add_left (a.trans (Nat.mul_le_mul_right _ marked)) U
  have K := (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  change _ ≤ (k:ℝ)*U
  rcases le_total ((n:ℝ)-j) ((k:ℝ)*q) with a|a
  · have v : ((k:ℝ)-j)*q ≤ U := by
      rw [← Nat.cast_sub hj, ← Nat.cast_mul]
      exact_mod_cast lower
    have b := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (by exact_mod_cast hj : (j:ℝ) ≤ k))
    have c := mul_le_mul_of_nonneg_left v K.le
    linarith only [b,c]
  · have v : (n:ℝ) ≤ U + j*((q:ℝ)+1) := by exact_mod_cast rest
    have b := mul_le_mul_of_nonneg_left v K.le
    have c := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg j)
    linarith only [b,c]

theorem marker_gain (hk : 0 < k) (hkn : k ≤ n) (hj : j ≤ k/2)
    (hS : 0 ≤ S) (hL : 0 ≤ L) (v : E k S = gain k S j)
    (d : ℕ → ℕ) {q : ℕ} (sum : ∑ i ∈ range k, d i = n)
    (sizes : ∀ i < k, q ≤ d i ∧ d i ≤ q+1) {A : Finset ℕ}
    (sub : A ⊆ range k) (marked : A.card ≤ j) :
    E k S * L ≤ ((∑ i ∈ range k \ A, d i : ℕ):ℝ) * (min (j:ℝ) S * L / ((n:ℝ)-j)) := by
  have K := (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  have N : (0:ℝ) < (n:ℝ)-j :=
    sub_pos.mpr (by exact_mod_cast (show j < n by omega))
  have b := degree_count hk (by omega : j ≤ k) d sum sizes sub marked
  have p := mul_le_mul_of_nonneg_right b
    (mul_nonneg (le_min (Nat.cast_nonneg j) hS) hL)
  rw [v,gain,factor]
  apply le_of_mul_le_mul_left _ (mul_pos K N)
  calc
    _ = ((k:ℝ)-j)*((n:ℝ)-j)*(min (j:ℝ) S * L) := by field_simp; ring
    _ ≤ _ := p
    _ = _ := by field_simp; ring

end Alignment
