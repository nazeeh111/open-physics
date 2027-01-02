import CycleFinite
import Mathlib.Algebra.BigOperators.Fin

/-!
# Grouping into residue classes

For every divisor d of n, the d groups of labels modulo d have total
price (d-1)/2. Degree quotas differing by one along a prefix are still
balanced after grouping. Both conclusions concern the same ordering.
-/

noncomputable section
open Finset
namespace Cycle

variable {n d : ℕ}

/-- The zero-based residue class of a label. -/
def residue (hd : 0 < d) (i : ℕ) : Fin d :=
  ⟨i % d, Nat.mod_lt i hd⟩

/-- The number of labels in a residue class on an initial segment. -/
def hits (m d r : ℕ) : ℕ :=
  ((range m).filter (fun i => i % d = r)).card

theorem hits_sum (m d r : ℕ) :
    hits m d r = ∑ i ∈ range m, if i % d = r then 1 else 0 := by
  unfold hits
  rw [card_filter]

theorem hits_short {m : ℕ} (hm : m ≤ d) (r : ℕ) :
    hits m d r = if r < m then 1 else 0 := by
  rw [hits_sum]
  have e : ∀ i ∈ range m, (if i % d = r then (1:ℕ) else 0) =
      (if i = r then 1 else 0) := by
    intro i hi
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hi) hm)]
  rw [sum_congr rfl e, sum_ite_eq' _ r (fun _ => 1)]
  simp

theorem hits_add (q m d r : ℕ) :
    hits (d*q+m) d r = hits (d*q) d r + hits m d r := by
  simp only [hits_sum, sum_range_add, Nat.mul_add_mod]

theorem hits_full (q : ℕ) {r : ℕ} (hr : r < d) : hits (d*q) d r = q := by
  induction q with
  | zero => simp [hits]
  | succ q ih =>
    rw [Nat.mul_succ, hits_add, ih, hits_short (le_refl d) r, if_pos hr]

theorem hits_formula (m : ℕ) {r : ℕ} (hr : r < d) :
    hits m d r = m / d + if r < m % d then 1 else 0 := by
  conv_lhs => rw [← Nat.div_add_mod m d]
  rw [hits_add, hits_full _ hr, hits_short (Nat.mod_lt m (Nat.zero_lt_of_lt hr)).le]

theorem residue_member (hd : 0 < d) (r : Fin d) (i : ℕ) :
    i ∈ fiber n (residue hd) r ↔ i < n ∧ i % d = r.val := by
  simp only [fiber, mem_filter, mem_range, Fin.ext_iff, residue]

theorem fiber_card (n : ℕ) (hd : 0 < d) (r : Fin d) :
    (fiber n (residue hd) r).card = hits n d r.val := by
  unfold hits
  congr 1
  ext i
  rw [residue_member, mem_filter, mem_range]

theorem fiber_prefix (hd : 0 < d) (r : Fin d) {m : ℕ} (hm : m ≤ n) :
    ((fiber n (residue hd) r).filter (fun i => i < m)).card = hits m d r.val := by
  unfold hits
  congr 1
  ext i
  rw [mem_filter, residue_member, mem_filter, mem_range]
  omega

theorem residue_size (hd : 0 < d) (dvd : d ∣ n) (r : Fin d) :
    (fiber n (residue hd) r).card = n / d := by
  rw [fiber_card, hits_formula n r.isLt, Nat.dvd_iff_mod_eq_zero.mp dvd]
  simp

theorem residue_formula (hn : 0 < n) (hd : 0 < d) (dvd : d ∣ n) (r : Fin d)
    {t : ℕ} (ht : t ∈ range n) :
    discrepancy n (fiber n (residue hd) r) t =
      (((t+1)%d : ℕ) : ℝ) / d - if r.val < (t+1)%d then 1 else 0 := by
  have hr : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have dr : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have nd : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mul_div_cancel' dvd
  have ht' : t+1 ≤ n := mem_range.mp ht
  have pref :
      ((fiber n (residue hd) r).filter (· ≤ t)).card = hits (t+1) d r.val := by
    simpa only [Nat.lt_succ_iff] using fiber_prefix hd r ht'
  have a : ((t+1 : ℕ) : ℝ) =
      (d : ℝ) * (((t+1)/d : ℕ) : ℝ) + (((t+1)%d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (t+1) d).symm
  have b : ((n/d : ℕ) : ℝ) * ((t+1 : ℕ) : ℝ) / n = ((t+1 : ℕ) : ℝ) / d := by
    apply (div_eq_div_iff hr dr).mpr
    calc
      _ = ((t+1 : ℕ) : ℝ) * ((d : ℝ) * ((n/d : ℕ) : ℝ)) := by ring
      _ = _ := by rw [nd]
  have e : ((t+1 : ℕ) : ℝ) / d = (((t+1)/d : ℕ) : ℝ) + (((t+1)%d : ℕ) : ℝ)/d := by
    rw [a, add_div]
    field_simp
  unfold discrepancy
  rw [residue_size hd dvd r, pref, hits_formula _ r.isLt, b, e, Nat.cast_add]
  split <;> simp

theorem residue_price (hn : 0 < n) (hd : 0 < d) (dvd : d ∣ n) (r : Fin d) :
    price hn (fiber n (residue hd) r) = (r.val : ℝ) / d := by
  have dr : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  apply le_antisymm
  · refine price_le hn _ fun t ht => ?_
    rw [residue_formula hn hd dvd r ht]
    split
    · have v : (((t+1)%d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt (t+1) hd
      have w := (div_lt_one dr).mpr v
      exact le_trans (sub_nonpos.mpr w.le) (div_nonneg (Nat.cast_nonneg _) dr.le)
    · rename_i h
      rw [sub_zero]
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt h) dr.le
  · have dn : d ≤ n := Nat.le_of_dvd hn dvd
    obtain ⟨t, ht, e⟩ : ∃ t ∈ range n, (t+1)%d = r.val := by
      by_cases z : r.val = 0
      · refine ⟨d-1, mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel hd, Nat.mod_self, z]
      · refine ⟨r.val-1, mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt r.isLt]
    have v := le_sup' (discrepancy n (fiber n (residue hd) r)) ht
    rw [residue_formula hn hd dvd r ht, e, if_neg (lt_irrefl _), sub_zero] at v
    exact v

theorem sum_indices (d : ℕ) : (∑ r ∈ range d, (r : ℝ)) = (d:ℝ) * (d-1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem all_residue_prices (hn : 0 < n) (hd : 0 < d) (dvd : d ∣ n) :
    ∑ r, price hn (fiber n (residue hd) r) = ((d:ℝ)-1)/2 := by
  simp_rw [residue_price hn hd dvd, div_eq_mul_inv]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)) d, sum_indices]
  have dr : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  field_simp
  ring

/-- Zero-based primitive sizes have one possible extra unit on a prefix. -/
def quota (q p i : ℕ) : ℕ := q + if i < p then 1 else 0

theorem grouped_quota (hd : 0 < d) (dvd : d ∣ n) (q : ℕ) {p : ℕ} (hp : p ≤ n)
    (r : Fin d) :
    ∑ i ∈ fiber n (residue hd) r, quota q p i =
      n / d * q + p / d + if r.val < p%d then 1 else 0 := by
  unfold quota
  rw [sum_add_distrib, sum_const, smul_eq_mul, residue_size hd dvd,
      ← card_filter, fiber_prefix hd r hp, hits_formula _ r.isLt, add_assoc]

theorem grouped_balance (hd : 0 < d) (dvd : d ∣ n) (q : ℕ) {p : ℕ} (hp : p ≤ n)
    (r s : Fin d) :
    ∑ i ∈ fiber n (residue hd) r, quota q p i ≤
      (∑ i ∈ fiber n (residue hd) s, quota q p i) + 1 := by
  rw [grouped_quota hd dvd q hp, grouped_quota hd dvd q hp]
  split <;> split <;> omega

/-- The same finite field simultaneously controls every divisor. -/
theorem divisor_bound {X : Type*} [Fintype X] [Nonempty X] (hn : 0 < n)
    (F : ℕ → X → ℝ) (hd : 0 < d) (dvd : d ∣ n) :
    (∑ r, peak F (fiber n (residue hd) r)) - fullPeak n F ≤
        cost n F * (((d:ℝ)-1)/2) := by
  have h := price_of_grouping hn F (residue hd)
  rw [all_residue_prices hn hd dvd] at h
  exact h

end Cycle
