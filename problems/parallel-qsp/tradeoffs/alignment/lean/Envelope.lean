import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exact budget coefficient

Indices start at zero. We first maximize over the whole grid.
Reflection reduces the maximum to the first half of the grid.
-/

noncomputable section
open Finset
namespace Alignment

variable {k n i j : ℕ} {S T : ℝ}

def factor (k j : ℕ) : ℝ := 1 - (j:ℝ)/k

def gain (k : ℕ) (S : ℝ) (j : ℕ) : ℝ := min (j:ℝ) S * factor k j

def E (k : ℕ) (S : ℝ) : ℝ :=
  (range (k+1)).sup' (nonempty_range_iff.mpr (by omega)) (gain k S)

theorem factor_nonneg (hk : 0 < k) (hj : j ≤ k) : 0 ≤ factor k j := by
  unfold factor
  exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast hj))

theorem factor_le (k j : ℕ) : factor k j ≤ 1 :=
  sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem factor_anti (k : ℕ) (h : i ≤ j) : factor k j ≤ factor k i := by
  unfold factor
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast h)
    (Nat.cast_nonneg _)) _

theorem gain_le (S : ℝ) (hj : j ≤ k) : gain k S j ≤ E k S :=
  le_sup' (gain k S) (mem_range.mpr (Nat.lt_succ_of_le hj))

theorem E_attained (k : ℕ) (S : ℝ) : ∃ j ≤ k, E k S = gain k S j := by
  obtain ⟨j,hj,v⟩ := exists_mem_eq_sup' (nonempty_range_iff.mpr
    (by omega : k+1 ≠ 0)) (gain k S)
  exact ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), v⟩

theorem E_nonneg (k : ℕ) (hS : 0 ≤ S) : 0 ≤ E k S := by
  have v := gain_le S (Nat.zero_le k)
  simpa [gain, min_eq_left hS] using v

theorem E_mono (hk : 0 < k) (h : S ≤ T) : E k S ≤ E k T := by
  obtain ⟨j,hj,v⟩ := E_attained k S
  rw [v]
  refine le_trans ?_ (gain_le T hj)
  exact mul_le_mul_of_nonneg_right (min_le_min le_rfl h) (factor_nonneg hk hj)

theorem E_width (hk : 0 < k) (h : k ≤ n) (hS : 0 ≤ S) : E k S ≤ E n S := by
  obtain ⟨j,hj,v⟩ := E_attained k S
  rw [v]
  refine le_trans ?_ (gain_le S (hj.trans h))
  unfold gain factor
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hk)
      (by exact_mod_cast h)) _) (le_min (Nat.cast_nonneg _) hS)

theorem E_step (hk : 0 < k) (h : T ≤ S) : E k S - E k T ≤ S-T := by
  obtain ⟨j,hj,v⟩ := E_attained k S
  have d : min (j:ℝ) S - min (j:ℝ) T ≤ S-T := by
    rcases le_total (j:ℝ) T with a|a
    · rw [min_eq_left a, min_eq_left (a.trans h), sub_self]
      exact sub_nonneg.mpr h
    · rw [min_eq_right a]
      exact sub_le_sub_right (min_le_right _ _) _
  have b := mul_le_mul_of_nonneg_right d (factor_nonneg hk hj)
  have c := mul_le_mul_of_nonneg_left (factor_le k j) (sub_nonneg.mpr h)
  rw [v]
  refine le_trans (sub_le_sub_left (gain_le T hj) _) ?_
  unfold gain
  rw [← sub_mul]
  exact b.trans (by simpa using c)

theorem E_lipschitz (hk : 0 < k) (S T : ℝ) : |E k S - E k T| ≤ |S-T| := by
  rcases le_total T S with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (E_mono hk h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact E_step hk h
  · rw [abs_sub_comm, abs_sub_comm S, abs_of_nonneg (sub_nonneg.mpr (E_mono hk h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact E_step hk h

theorem quadratic_mono (hk : 0 < k) (h : i ≤ j) (hj : j ≤ k/2) :
    (i:ℝ) * factor k i ≤ j * factor k j := by
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have a : (i:ℝ) ≤ j := by exact_mod_cast h
  have b : (i:ℝ) + j ≤ k := by exact_mod_cast (show i+j ≤ k by omega)
  unfold factor
  field_simp
  apply (div_le_div_iff_of_pos_right K).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem quadratic_flip (hk : 0 < k) (hj : j ≤ k) :
    ((k-j:ℕ):ℝ) * factor k (k-j) = (j:ℝ) * factor k j := by
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  unfold factor
  rw [Nat.cast_sub hj]
  field_simp
  ring

theorem reflect_gain (hk : 0 < k) (hS : 0 ≤ S) (hj : j ≤ k) (h : k/2 < j) :
    gain k S j ≤ gain k S (k-j) := by
  have hj' : k-j ≤ j := by omega
  unfold gain
  rcases le_total ((k-j:ℕ):ℝ) S with a|a
  · rw [min_eq_left a, quadratic_flip hk hj]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (factor_nonneg hk hj)
  · rw [min_eq_right a, min_eq_right (a.trans (by exact_mod_cast hj'))]
    exact mul_le_mul_of_nonneg_left (factor_anti k hj') hS

theorem E_half_attained (hk : 0 < k) (hS : 0 ≤ S) :
    ∃ j ≤ k/2, E k S = gain k S j := by
  obtain ⟨j,hj,v⟩ := E_attained k S
  rcases le_or_gt j (k/2) with a|a
  · exact ⟨j,a,v⟩
  · exact ⟨k-j, by omega, le_antisymm (v.le.trans (reflect_gain hk hS hj a))
      (gain_le S (by omega))⟩

theorem E_half (hk : 0 < k) (hS : 0 ≤ S) :
    E k S = (range (k/2+1)).sup' (nonempty_range_iff.mpr (by omega)) (gain k S) := by
  obtain ⟨j,hj,v⟩ := E_half_attained hk hS
  refine le_antisymm (v.le.trans (le_sup' _ (mem_range.mpr (by omega)))) ?_
  refine sup'_le _ _ ?_
  intro i hi
  have := mem_range.mp hi
  exact gain_le S (by omega)

/-- The two adjacent threshold values cover the uncapped regime. -/
theorem E_between (hk : 0 < k) (hS : 0 ≤ S) (h : j ≤ k/2) (hj : j+1 ≤ k)
    (lo : (j:ℝ) ≤ S) (hi : S ≤ (j:ℝ)+1) :
    E k S = max ((j:ℝ)*factor k j) (S*factor k (j+1)) := by
  have a : gain k S j = (j:ℝ)*factor k j := by unfold gain; rw [min_eq_left lo]
  have b : gain k S (j+1) = S*factor k (j+1) := by
    unfold gain
    rw [min_eq_right (by simpa using hi : S ≤ ((j+1:ℕ):ℝ))]
  refine le_antisymm ?_ (max_le (a.ge.trans (gain_le S (by omega)))
    (b.ge.trans (gain_le S hj)))
  obtain ⟨i,hi',v⟩ := E_attained k S
  rw [v]
  rcases le_or_gt i j with u|u
  · refine le_trans ?_ (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right (min_le_left (i:ℝ) S)
      (factor_nonneg hk hi')).trans (quadratic_mono hk u h)
  · refine le_trans ?_ (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right (min_le_right (i:ℝ) S)
      (factor_nonneg hk hi')).trans
      (mul_le_mul_of_nonneg_left (factor_anti k u) hS)

theorem E_floor (hk : 0 < k) (hS : 0 ≤ S) (h : ⌊S⌋₊ < k/2) :
    E k S = max ((⌊S⌋₊:ℝ)*factor k ⌊S⌋₊) (S*factor k (⌊S⌋₊+1)) :=
  E_between hk hS h.le (by omega) (Nat.floor_le hS) (Nat.lt_floor_add_one S).le

theorem E_capped (hk : 0 < k) (h : ((k/2:ℕ):ℝ) ≤ S) :
    E k S = ((k/2:ℕ):ℝ)*factor k (k/2) := by
  have hS := (Nat.cast_nonneg _).trans h
  obtain ⟨i,hi,v⟩ := E_half_attained hk hS
  refine le_antisymm ?_ ?_
  · rw [v]
    exact (mul_le_mul_of_nonneg_right (min_le_left (i:ℝ) S)
      (factor_nonneg hk (by omega : i ≤ k))).trans (quadratic_mono hk hi le_rfl)
  · have a := gain_le S (by omega : k/2 ≤ k)
    simpa [gain,min_eq_left h] using a

theorem half_product (k : ℕ) :
    ((k*k/4 : ℕ) : ℤ) = ((k/2:ℕ):ℤ) * ((k:ℤ)-((k/2:ℕ):ℤ)) := by
  have e : (k:ℤ)-2*((k/2:ℕ):ℤ) = 0 ∨ (k:ℤ)-2*((k/2:ℕ):ℤ) = 1 := by omega
  have a : (k:ℤ)*k = 4*(((k/2:ℕ):ℤ) * ((k:ℤ)-((k/2:ℕ):ℤ))) +
      ((k:ℤ)-2*((k/2:ℕ):ℤ))^2 := by ring
  rw [Int.natCast_ediv, Int.natCast_mul]
  norm_num
  rcases e with e|e <;> rw [e] at a <;> norm_num at a <;> omega

theorem E_quarter (hk : 0 < k) (h : ((k/2:ℕ):ℝ) ≤ S) :
    E k S = ((k*k/4:ℕ):ℝ)/k := by
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have a := congrArg (fun z : ℤ => (z:ℝ)) (half_product k)
  simp only [Int.cast_natCast,Int.cast_mul,Int.cast_sub] at a
  rw [E_capped hk h, a]
  unfold factor
  field_simp

end Alignment
