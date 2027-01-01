import OneEnd

/-!
# The exact two-end envelope

The second threshold replaces everything after its own position.
The two contributions can therefore be separated at the larger
threshold. Completing squares on the integer lattice then yields
the floor in the closed form. An explicit pair attains it.
-/

open Finset
namespace Frontier

def pairTerm (c d r : ℕ) : ℤ := max (term c r) (term d r)

def two (k c d : ℕ) : ℤ := ∑ r ∈ range k, pairTerm c d r

/-- Floor of k(3k−1)/4 in units of 1/(2k). -/
def top (k : ℕ) : ℤ := ((k:ℤ)*(3*k-1))/4

def first (k : ℕ) : ℕ := k/2

def second (k : ℕ) : ℕ := (k + first k)/2

theorem two_swap (k c d : ℕ) : two k c d = two k d c := by
  unfold two pairTerm
  simp_rw [max_comm (term c _)]

theorem pair_before {r d : ℕ} (c : ℕ) (h : r < d) :
    pairTerm c d r = term c r := by
  have e : term d r = (r:ℤ) := by
    unfold term step
    rw [if_neg (not_le.mpr h), max_eq_left (Int.natCast_nonneg _)]
  unfold pairTerm
  rw [e]
  exact max_eq_left (le_max_left _ _)

theorem pair_after {c d r : ℕ} (h : c ≤ d) (hr : d ≤ r) :
    pairTerm c d r = term d r := by
  unfold pairTerm term step
  rw [if_pos (h.trans hr), if_pos hr]
  exact max_eq_right (max_le_max le_rfl (by omega))

theorem two_split {k c d : ℕ} (h : c ≤ d) (hd : d ≤ k) :
    two k c d = one k d + (one d c - one d d) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  have e : ∀ r ∈ range d, pairTerm c d r = term c r :=
    fun _ hr => pair_before c (mem_range.mp hr)
  have f : ∀ r ∈ range m, pairTerm c d (d+r) = term d (d+r) :=
    fun _ _ => pair_after h (by omega)
  unfold two one
  rw [sum_range_add, sum_range_add, sum_congr rfl e, sum_congr rfl f]
  ring

theorem bonus_mono {m n : ℕ} (h : m ≤ n) (c : ℕ) :
    one m c - one m m ≤ one n c - one n n := by
  rw [initial_ramp, initial_ramp]
  unfold one
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => sub_nonneg.mpr (le_max_left _ _))

theorem raise_to_half {k d : ℕ} (hd : d ≤ k/2) :
    one k d ≤ one k (k/2) := by
  have weak : ∀ e, d ≤ e → e ≤ k/2 → one k d ≤ one k e := by
    intro e he
    induction e, he using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ e _ ih =>
      intro h
      have inc := below_change (k:=k) (c:=e) (by omega)
      have := ih (by omega)
      omega
  exact weak _ hd le_rfl

theorem sq_identity {k c d : ℕ} (h : c ≤ d) (hd : d ≤ k)
    (hk : k ≤ 2*d+1) (hc : d ≤ 2*c+1) :
    (k:ℤ)*(3*k-1)-4*two k c d =
      (2*(c:ℤ)-k)*(2*c-k+1) + 2*(2*(d:ℤ)-k-c)^2 := by
  rw [two_split h hd]
  have a := saturated k d hd hk
  have b := saturated d c h hc
  have z : 2 * one d d = (d:ℤ)*(d-1) := by rw [initial_ramp, doubled_ramp]
  unfold quadratic at a b
  linarith

theorem consecutive_nonneg (a : ℤ) : 0 ≤ a*(a+1) := by
  by_cases h : 0 ≤ a
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem upper_saturated {k c d : ℕ} (h : c ≤ d) (hd : d ≤ k) (hk : k ≤ 2*d+1) :
    two k c d ≤ top k := by
  have e : cut d ≤ d := by unfold cut; omega
  have w : two k c d ≤ two k (cut d) d := by
    rw [two_split h hd, two_split e hd]
    exact add_le_add_left (sub_le_sub_right (one_le h) _) _
  have p := sq_identity e hd hk (cut_large d)
  have a := consecutive_nonneg (2*(cut d:ℤ)-k)
  have b := sq_nonneg (2*(d:ℤ)-k-cut d)
  unfold top
  omega

theorem ordered_upper {k c d : ℕ} (h : c ≤ d) (hd : d ≤ k) :
    two k c d ≤ top k := by
  by_cases hk : k ≤ 2*d+1
  · exact upper_saturated h hd hk
  have e : d ≤ k/2 := by omega
  have w : two k c d ≤ two k c (k/2) := by
    rw [two_split h hd, two_split (h.trans e) (by omega)]
    exact add_le_add (raise_to_half e) (bonus_mono e c)
  exact w.trans (upper_saturated (h.trans e) (by omega) (by omega))

theorem two_le {k c d : ℕ} (hc : c ≤ k) (hd : d ≤ k) : two k c d ≤ top k := by
  rcases le_total c d with h|h
  · exact ordered_upper h hd
  · rw [two_swap]
    exact ordered_upper h hc

theorem first_lt {k : ℕ} (hk : 0 < k) : first k < k := by
  unfold first
  omega

theorem second_lt {k : ℕ} (hk : 0 < k) : second k < k := by
  unfold second first
  omega

theorem two_attained (k : ℕ) : two k (first k) (second k) = top k := by
  have h : first k ≤ second k := by unfold second first; omega
  have hd : second k ≤ k := by unfold second first; omega
  have hk : k ≤ 2*second k+1 := by unfold second first; omega
  have hc : second k ≤ 2*first k+1 := by unfold second first; omega
  have p := sq_identity h hd hk hc
  have a : 2*(first k:ℤ)-k = 0 ∨ 2*(first k:ℤ)-k = -1 := by unfold first; omega
  have b : 2*(second k:ℤ)-k-first k = 0 ∨ 2*(second k:ℤ)-k-first k = -1 := by
    unfold second
    omega
  unfold top
  rcases a with a|a <;> rcases b with b|b <;> rw [a,b] at p <;> norm_num at p <;> omega

theorem two_maximum {k : ℕ} (hk : 0 < k) :
    (range k).sup' (nonempty_range_iff.mpr hk.ne') (fun c =>
      (range k).sup' (nonempty_range_iff.mpr hk.ne') (two k c)) = top k := by
  apply le_antisymm
  · exact sup'_le _ _ fun _ hc => sup'_le _ _ fun _ hd =>
      two_le (mem_range.mp hc).le (mem_range.mp hd).le
  · rw [← two_attained k]
    refine le_trans ?_ (le_sup' _ (mem_range.mpr (first_lt hk)))
    exact le_sup' _ (mem_range.mpr (second_lt hk))

end Frontier
