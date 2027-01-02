import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The sharp nine-coefficient inequality for the four-spin activation bound.

Each row has three coefficients. Up to the smallest coefficient h, all
three contribute to a superlevel set but only two cost width. Above h,
every remaining coefficient costs width. We sum these layers algebraically,
splitting once more at the largest magnitude m with correlation at least
2/9. The quadratic budget pays for the layers below m.

The row and square bounds on correlations, the spectral-width estimate
and their physical consequences are external to this file.
-/

open Finset

noncomputable section
namespace Activation

abbrev Triple := Fin 3 → ℝ
abbrev Grid := Fin 3 → Triple

def smallest (g : Triple) : ℝ := univ.inf' univ_nonempty g

/-- Removing a minimum from a triple leaves its two largest entries. -/
def topTwo (g : Triple) : ℝ := (∑ j, g j) - smallest g

def cost (g : Grid) : ℝ := ∑ i, topTwo (g i)

def score (g r : Grid) : ℝ := ∑ i, ∑ j, g i j * r i j

def squares (r : Grid) : ℝ := ∑ i, ∑ j, (r i j)^2

/-- The maximum over the qualifying entries, with value zero if none qualify.
The coefficients will always be nonnegative. -/
def peak (g r : Grid) : ℝ :=
  univ.sup' univ_nonempty fun i =>
    univ.sup' univ_nonempty fun j => if 2/9 ≤ r i j then g i j else 0

/-- In a row the last term sums to a nonpositive number. The subtraction
of h/9 from each entry discounts one full layer in the cost. -/
def charge (g r h m : ℝ) : ℝ :=
  g/3 - h/9 + m*r^2 + min h m * (r - 1/3)/3

/-- The partial-row layers use r ≤ 1/3 + r². The full-row layers leave
a square (r − 1/3)². Above m even the full-row rate 2/9 suffices. -/
theorem cell {g r h m : ℝ} (hh : 0 ≤ h) (hg : h ≤ g) (hm : 0 ≤ m)
    (hcap : 2/9 ≤ r → g ≤ m) :
    g*r ≤ charge g r h m ∧
      (g*r = charge g r h m → g ≤ m ∧ (r ≠ 0 → g = m) ∧ (g ≠ 0 → r = 1/3)) := by
  unfold charge
  by_cases hgm : g ≤ m
  · rw [min_eq_left (hg.trans hgm)]
    have ha := mul_nonneg (sub_nonneg.mpr hgm) (sq_nonneg r)
    have hp : 0 < r^2 - r + 1/3 := by nlinarith [sq_nonneg (r - 1/2)]
    have hb := mul_nonneg (sub_nonneg.mpr hg) hp.le
    have hc := mul_nonneg hh (sq_nonneg (r - 1/3))
    have hid : g/3 - h/9 + m*r^2 + h*(r - 1/3)/3 - g*r =
        (m-g)*r^2 + (g-h)*(r^2-r+1/3) + h*(r-1/3)^2 := by ring
    constructor
    · linarith only [hid, ha, hb, hc]
    intro he
    have hgh : g = h := by
      by_contra hne
      have hb' := mul_pos (sub_pos.mpr (lt_of_le_of_ne hg (Ne.symm hne))) hp
      linarith only [hid, he, ha, hb', hc]
    refine ⟨hgm, ?_, ?_⟩
    · intro hr
      by_contra hne
      have ha' := mul_pos (sub_pos.mpr (lt_of_le_of_ne hgm hne)) (sq_pos_iff.mpr hr)
      linarith only [hid, he, ha', hb, hc]
    · intro hn
      by_contra hne
      have hpos : 0 < h := lt_of_le_of_ne hh (by rw [← hgh]; exact Ne.symm hn)
      have hc' := mul_pos hpos (sq_pos_iff.mpr (sub_ne_zero.mpr hne))
      linarith only [hid, he, ha, hb, hc']
  have hr : r < 2/9 := lt_of_not_ge (fun hle => hgm (hcap hle))
  have hstrict : g*r < g/3 - h/9 + m*r^2 + min h m*(r - 1/3)/3 := by
    rcases le_or_gt h m with hhm | hmh
    · rw [min_eq_left hhm]
      have ha := mul_nonneg (sub_nonneg.mpr hhm) (sq_nonneg r)
      have hb := mul_pos (sub_pos.mpr (hhm.trans_lt (lt_of_not_ge hgm)))
        (show 0 < 1/3-r by linarith)
      have hc := mul_nonneg hh (sq_nonneg (r-1/3))
      nlinarith only [ha, hb, hc]
    · rw [min_eq_right hmh.le]
      have ha := mul_pos (sub_pos.mpr hmh) (sub_pos.mpr hr)
      have hb := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ 1/3-r by linarith)
      have hc := mul_nonneg hm (sq_nonneg (r-1/3))
      nlinarith only [ha, hb, hc]
  exact ⟨hstrict.le, fun he => (hstrict.ne he).elim⟩

theorem row_charge {g r : Triple} {m : ℝ} (hg : ∀ j, 0 ≤ g j)
    (hm : 0 ≤ m) (hr : ∑ j, r j ≤ 1) :
    (∑ j, charge (g j) (r j) (smallest g) m) ≤
      topTwo g / 3 + m * ∑ j, (r j)^2 := by
  have hh : 0 ≤ smallest g := le_inf' univ_nonempty g (fun j _ => hg j)
  have hmul := mul_nonpos_of_nonneg_of_nonpos (le_min hh hm) (sub_nonpos.mpr hr)
  simp only [charge, topTwo, div_eq_mul_inv, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith only [hmul]

/-- Equality in a sum of nine pointwise inequalities is termwise. -/
theorem entries_equal {u v : Grid} (h : ∀ i j, u i j ≤ v i j)
    (he : (∑ i, ∑ j, u i j) = ∑ i, ∑ j, v i j) : ∀ i j, u i j = v i j := by
  have hrow (i : Fin 3) (_ : i ∈ univ) : (∑ j, u i j) ≤ ∑ j, v i j :=
    sum_le_sum fun j _ => h i j
  intro i j
  have hi := (sum_eq_sum_iff_of_le hrow).mp he i (mem_univ i)
  exact (sum_eq_sum_iff_of_le (fun k _ => h i k)).mp hi j (mem_univ j)

/-- Integrated superlevel estimate with the actual square budget. Any
nonnegative upper bound on the qualifying magnitudes works for m. -/
theorem weighted {g r : Grid} {m : ℝ} (hg : ∀ i j, 0 ≤ g i j)
    (hm : 0 ≤ m) (hcap : ∀ i j, 2/9 ≤ r i j → g i j ≤ m)
    (hrow : ∀ i, ∑ j, r i j ≤ 1) :
    score g r ≤ cost g / 3 + m * squares r ∧
      (score g r = cost g / 3 + m * squares r → ∀ i j,
        g i j ≤ m ∧ (r i j ≠ 0 → g i j = m) ∧ (g i j ≠ 0 → r i j = 1/3)) := by
  let v : Grid := fun i j => charge (g i j) (r i j) (smallest (g i)) m
  have hh (i : Fin 3) : 0 ≤ smallest (g i) :=
    le_inf' univ_nonempty (g i) (fun j _ => hg i j)
  have hcell (i j : Fin 3) := cell (hh i) (inf'_le (g i) (mem_univ j)) hm (hcap i j)
  have hle (i j : Fin 3) : g i j * r i j ≤ v i j := (hcell i j).1
  have hlow : score g r ≤ ∑ i, ∑ j, v i j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hle i j
  have hupp : (∑ i, ∑ j, v i j) ≤ cost g / 3 + m * squares r := by
    calc
      _ ≤ ∑ i, (topTwo (g i) / 3 + m * ∑ j, (r i j)^2) :=
        sum_le_sum fun i _ => row_charge (hg i) hm (hrow i)
      _ = _ := by simp only [cost, squares, sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum]
  refine ⟨hlow.trans hupp, ?_⟩
  intro he i j
  have heq := hlow.antisymm (hupp.trans he.ge)
  exact (hcell i j).2 (entries_equal hle heq i j)

/-- When the final bound is tight at a positive score, the square
budget is exhausted and each of its nine summands equals 1/9. -/
theorem rigid {g r : Grid} {m : ℝ} (hg : ∀ i j, 0 ≤ g i j)
    (hm : 0 ≤ m) (hcap : ∀ i j, 2/9 ≤ r i j → g i j ≤ m)
    (hrow : ∀ i, ∑ j, r i j ≤ 1) (hsq : squares r ≤ 1)
    (hpos : 0 < score g r) (htight : score g r = m + cost g / 3) :
    ∀ i j, g i j = m ∧ r i j = 1/3 := by
  obtain ⟨hb, he⟩ := weighted hg hm hcap hrow
  have hlim := mul_le_mul_of_nonneg_left hsq hm
  have hpoint := he (by linarith)
  have hmpos : 0 < m := by
    by_contra hn0
    have hn : m ≤ 0 := le_of_not_gt hn0
    have hzero (i j : Fin 3) : g i j = 0 :=
      le_antisymm ((hpoint i j).1.trans hn) (hg i j)
    simp [score, hzero] at hpos
  have hsqeq : squares r = 1 := by
    by_contra hne
    have hstrict := mul_lt_mul_of_pos_left (lt_of_le_of_ne hsq hne) hmpos
    linarith
  have hlimit (i j : Fin 3) : (r i j)^2 ≤ (1/9 : ℝ) := by
    by_cases hr : r i j = 0
    · rw [hr]; norm_num
    have hgpos : g i j ≠ 0 := by rw [(hpoint i j).2.1 hr]; exact hmpos.ne'
    rw [(hpoint i j).2.2 hgpos]
    norm_num
  have hsum : squares r = ∑ _i : Fin 3, ∑ _j : Fin 3, (1/9 : ℝ) := by
    rw [hsqeq]
    norm_num [sum_const, nsmul_eq_mul]
  intro i j
  have heq := entries_equal hlimit hsum i j
  have hr : r i j ≠ 0 := by intro hz; rw [hz] at heq; norm_num at heq
  have hgm := (hpoint i j).2.1 hr
  exact ⟨hgm, (hpoint i j).2.2 (by rw [hgm]; exact hmpos.ne')⟩

/-- The maximum with a cutoff is an admissible cap. -/
theorem peak_spec {g : Grid} (r : Grid) (hg : ∀ i j, 0 ≤ g i j) :
    0 ≤ peak g r ∧ ∀ i j, 2/9 ≤ r i j → g i j ≤ peak g r := by
  let f : Grid := fun i j => if 2/9 ≤ r i j then g i j else 0
  have hle (i j : Fin 3) : f i j ≤ peak g r :=
    (le_sup' (f i) (mem_univ j)).trans
      (le_sup' (fun k => univ.sup' univ_nonempty (f k)) (mem_univ i))
  constructor
  · apply le_trans _ (hle 0 0)
    dsimp [f]
    split
    · exact hg 0 0
    · exact le_rfl
  · intro i j he
    simpa only [f, if_pos he] using hle i j

theorem peak_attained {g r : Grid} (hpos : 0 < peak g r) :
    ∃ i j, 2/9 ≤ r i j ∧ peak g r = g i j := by
  let f : Grid := fun i j => if 2/9 ≤ r i j then g i j else 0
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty
    (fun i => univ.sup' univ_nonempty (f i))
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty (f i)
  have he : peak g r = f i j := hi.trans hj
  by_cases hr : 2/9 ≤ r i j
  · exact ⟨i, j, hr, by simpa only [f, if_pos hr] using he⟩
  · simp only [f, if_neg hr] at he
    exact (hpos.ne' he).elim

/-- Sharp activation inequality. The proof only needs the row sums and
the sum of squares. Even signed r is allowed here. -/
theorem activation {g r : Grid} (hg : ∀ i j, 0 ≤ g i j)
    (hrow : ∀ i, ∑ j, r i j ≤ 1) (hsq : squares r ≤ 1) :
    score g r ≤ peak g r + cost g / 3 := by
  obtain ⟨hm, hcap⟩ := peak_spec r hg
  have hb := (weighted hg hm hcap hrow).1
  linarith only [hb, mul_le_mul_of_nonneg_left hsq hm]

theorem activation_eq {g r : Grid} (hg : ∀ i j, 0 ≤ g i j)
    (hrow : ∀ i, ∑ j, r i j ≤ 1) (hsq : squares r ≤ 1)
    (hpos : 0 < score g r) (he : score g r = peak g r + cost g / 3) :
    ∀ i j, g i j = peak g r ∧ r i j = 1/3 := by
  obtain ⟨hm, hcap⟩ := peak_spec r hg
  exact rigid hg hm hcap hrow hsq hpos he

section Superlevels

abbrev Slice := Fin 3 → Finset (Fin 3)

def mask (s : Slice) : Grid := fun i j => if j ∈ s i then 1 else 0

def breadth (s : Slice) : ℕ := ∑ i, min 2 (s i).card

theorem size_le (s : Slice) : 2 * (∑ i, (s i).card) ≤ 3 * breadth s := by
  unfold breadth
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  have h := card_le_univ (s i)
  rw [Fintype.card_fin] at h
  omega

theorem mask_cost (s : Slice) : cost (mask s) = breadth s := by
  unfold cost breadth
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  have hsum : (∑ j, mask s i j) = ((s i).card : ℝ) := by
    simp only [mask, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  unfold topTwo
  rw [hsum]
  by_cases hall : s i = univ
  · obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (mask s i)
    have he : smallest (mask s i) = 1 := by
      change smallest (mask s i) = mask s i j at hj
      simpa only [mask, hall, mem_univ, if_true] using hj
    rw [he, hall]
    norm_num
  · have hmiss : ∃ j, j ∉ s i := by
      by_contra hn
      exact hall (eq_univ_iff_forall.mpr fun j => by
        by_contra hj
        exact hn ⟨j, hj⟩)
    obtain ⟨j, hj⟩ := hmiss
    have he : smallest (mask s i) = 0 := by
      apply le_antisymm
      · exact (inf'_le (mask s i) (mem_univ j)).trans (by simp [mask, hj])
      · apply le_inf' univ_nonempty
        intro k _
        simp only [mask]
        split <;> norm_num
    have hcard : (s i).card ≤ 2 := by
      have hle := card_le_univ (s i)
      have hne : (s i).card ≠ Fintype.card (Fin 3) := fun h => hall (eq_univ_of_card _ h)
      rw [Fintype.card_fin] at hle hne
      omega
    rw [he, sub_zero, min_eq_right hcard]

/-- Every choice of three row subsets, in particular any superlevel set.
Taking m = 1 and m = 0 gives both bounds with no exceptional shapes. -/
theorem superlevel (s : Slice) {r : Grid} (hrow : ∀ i, ∑ j, r i j ≤ 1)
    (hsq : squares r ≤ 1) :
    (∑ i, ∑ j ∈ s i, r i j) ≤ 1 + (breadth s : ℝ) / 3 ∧
      ((∀ i, ∀ j ∈ s i, r i j < 2/9) →
        (∑ i, ∑ j ∈ s i, r i j) ≤ (breadth s : ℝ) / 3) := by
  have hscore : score (mask s) r = ∑ i, ∑ j ∈ s i, r i j := by
    simp only [score, mask, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  have hg (i j : Fin 3) : 0 ≤ mask s i j := by unfold mask; split <;> norm_num
  rw [← hscore, ← mask_cost]
  constructor
  · have hc (i j : Fin 3) (_ : 2/9 ≤ r i j) : mask s i j ≤ 1 := by
      unfold mask; split <;> norm_num
    linarith only [(weighted hg zero_le_one hc hrow).1, hsq]
  · intro hsmall
    have hc (i j : Fin 3) (hr : 2/9 ≤ r i j) : mask s i j ≤ 0 := by
      have hn : j ∉ s i := fun hj => not_le_of_gt (hsmall i j hj) hr
      simp [mask, hn]
    simpa using (weighted hg (le_refl 0) hc hrow).1

end Superlevels

section Signed

def magnitude (x : Grid) : Grid := fun i j => |x i j|

/-- Keep precisely the magnitudes with positive product in the score. -/
def useful (A r : Grid) : Grid :=
  fun i j => if 0 < A i j * r i j then |A i j| else 0

theorem cost_mono {g k : Grid} (h : ∀ i j, g i j ≤ k i j) :
    cost g ≤ cost k := by
  apply sum_le_sum
  intro i _
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (g i)
  have hmin : smallest (k i) ≤ k i j := inf'_le (k i) (mem_univ j)
  have hsub : (∑ a ∈ univ.erase j, g i a) ≤ ∑ a ∈ univ.erase j, k i a :=
    sum_le_sum fun a _ => h i a
  change smallest (g i) = g i j at hj
  unfold topTwo
  linarith only [hmin, hj, hsub, sum_erase_add univ (g i) (mem_univ j),
    sum_erase_add univ (k i) (mem_univ j)]

/-- The signed version used with matching coefficients A and correlations r.
A positive score has a favorable entry. Its correlation can be required to
reach 2/9 whenever the score reaches J/3. -/
theorem signed_witness {A r : Grid} {J : ℝ}
    (hwidth : cost (magnitude A) ≤ J) (hrow : ∀ i, ∑ j, |r i j| ≤ 1)
    (hsq : squares r ≤ 1) (hpos : 0 < score A r) :
    ∃ i j, 0 < A i j * r i j ∧ score A r - J/3 ≤ |A i j| ∧
      (J/3 ≤ score A r → 2/9 ≤ |r i j|) ∧
      (score A r - J/3 = |A i j| → ∀ a b, |r a b| = 1/3) := by
  let g := useful A r
  let t := magnitude r
  have hg (i j : Fin 3) : 0 ≤ g i j := by
    dsimp [g, useful]; split
    · exact abs_nonneg _
    · exact le_rfl
  have hcost : cost g ≤ J := by
    apply le_trans _ hwidth
    apply cost_mono
    intro i j
    dsimp [g, useful, magnitude]; split
    · exact le_rfl
    · exact abs_nonneg _
  have hscore : score A r ≤ score g t := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    dsimp [g, t, useful, magnitude]
    split
    · rw [← abs_mul]; exact le_abs_self _
    · rename_i h
      rw [zero_mul]
      exact le_of_not_gt h
  have hsq' : squares t ≤ 1 := by simpa [t, magnitude, squares, sq_abs] using hsq
  have hrow' : ∀ i, ∑ j, t i j ≤ 1 := hrow
  have hb := activation hg hrow' hsq'
  have htight (he : score A r - J/3 = peak g t) :
      ∀ i j, g i j = peak g t ∧ t i j = 1/3 :=
    activation_eq hg hrow' hsq' (hpos.trans_le hscore) (by linarith)
  by_cases hp : 0 < peak g t
  · obtain ⟨i, j, hr, he⟩ := peak_attained hp
    have hgood : 0 < A i j * r i j := by
      by_contra hn
      have hz : g i j = 0 := by simp [g, useful, hn]
      exact hp.ne' (he.trans hz)
    have heq : peak g t = |A i j| := by simpa only [g, useful, if_pos hgood] using he
    refine ⟨i, j, hgood, by linarith, fun _ => hr, ?_⟩
    intro h a b
    exact (htight (h.trans heq.symm) a b).2
  · have hz := le_of_not_gt hp
    have hstrict : score A r < J/3 := by
      by_contra hn
      have he : score A r - J/3 = peak g t := by linarith [le_of_not_gt hn]
      have hzero (i j : Fin 3) : g i j = 0 :=
        le_antisymm ((htight he i j).1.le.trans hz) (hg i j)
      have hgp := hpos.trans_le hscore
      simp [score, hzero] at hgp
    have hex : ∃ i j, 0 < A i j * r i j := by
      by_contra hn
      apply not_le_of_gt hpos
      exact sum_nonpos fun i _ => sum_nonpos fun j _ =>
        le_of_not_gt fun h => hn ⟨i, j, h⟩
    obtain ⟨i, j, hgood⟩ := hex
    have hgap : score A r - J/3 < |A i j| := by linarith [abs_nonneg (A i j)]
    exact ⟨i, j, hgood, hgap.le, fun h => (not_le_of_gt hstrict h).elim,
      fun h => (hgap.ne h).elim⟩

end Signed

/-- Constant coefficients and correlations attain both constraints and
the bound. In particular the coefficient 1/3 on the cost is sharp. -/
theorem constant_tight :
    let g : Grid := fun _ _ => 1
    let r : Grid := fun _ _ => 1/3
    (∀ i, ∑ j, r i j = 1) ∧ squares r = 1 ∧
      peak g r = 1 ∧ cost g = 6 ∧ score g r = peak g r + cost g / 3 := by
  norm_num [score, squares, peak, cost, topTwo, smallest, sum_const, nsmul_eq_mul,
    sup'_const, inf'_const]

/-- For any larger cutoff, constant correlations between 2/9 and the
cutoff give an empty qualifying set and violate the proposed bound. -/
theorem cutoff_sharp {u : ℝ} (hu : 2/9 < u) :
    ∃ g r : Grid, (∀ i j, 0 ≤ g i j) ∧ (∀ i j, 0 ≤ r i j ∧ r i j < u) ∧
      (∀ i, ∑ j, r i j ≤ 1) ∧ squares r ≤ 1 ∧ cost g / 3 < score g r := by
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hu (show (2 : ℝ)/9 < 1/3 by norm_num))
  have htu := lt_of_lt_of_le ht' (min_le_left _ _)
  have hthird := lt_of_lt_of_le ht' (min_le_right _ _)
  have ht0 : 0 ≤ t := by linarith
  refine ⟨fun _ _ => 1, fun _ _ => t, fun _ _ => zero_le_one, fun _ _ => ⟨ht0, htu⟩,
    ?_, ?_, ?_⟩
  · intro i
    norm_num [sum_const, nsmul_eq_mul]
    linarith
  · norm_num [squares, sum_const, nsmul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hthird.le) (show 0 ≤ 1/3+t by linarith)]
  · norm_num [cost, topTwo, smallest, inf'_const, score, sum_const, nsmul_eq_mul]
    linarith

#print axioms cell
#print axioms row_charge
#print axioms entries_equal
#print axioms weighted
#print axioms rigid
#print axioms peak_spec
#print axioms peak_attained
#print axioms activation
#print axioms activation_eq
#print axioms size_le
#print axioms mask_cost
#print axioms superlevel
#print axioms cost_mono
#print axioms signed_witness
#print axioms constant_tight
#print axioms cutoff_sharp

end Activation
