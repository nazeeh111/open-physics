import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two endpoint types and a cap on the imbalance

There are k slots. The two endpoint counts in each slot are natural
numbers and may repeat. Only the imbalance is relaxed to a real number.
The slot score is the maximum of the three normalized peak tests.

We write r and s for the total numbers of left and right copies,
respectively, with r + s = k. A pair of mark sets covers the occupied
slots. Their intersection has size e. The proof supplies a lower
bound for arbitrary counts, including repetitions, and attains it
using one copy of each marked type.

The main results are `exact_minimum`, `best_overlap`, `integer_bounds`
and `small_price`. The extremal calculation up to budget 1/4 uses
`normalized` and `discrete_rate`. The global example at 5/8 uses
`tied_example` and `upper_residue`. For the budget threshold see
`transition`, `lower_witness` and `upper_witness`.

These are statements about the finite cost model. The comparison
with continuous polynomial norms is separate.
-/

noncomputable section
open Finset

namespace Overlap

abbrev Counts (k : ℕ) := Fin k → ℕ
abbrev Shift (k : ℕ) := Fin k → ℝ
abbrev Marks (k : ℕ) := Finset (Fin k)

variable {k r s e : ℕ} {a b d : ℝ} {L R : Counts k} {X : Shift k} {U V : Marks k}

/-- Parameters in the range where the cap still matters. -/
structure Range (r s : ℕ) (a b d : ℝ) : Prop where
  few : r ≤ s
  nonneg : 0 ≤ a
  sorted : a ≤ b
  unit : a + b = 1
  ratio : r * b = s * a
  small : 0 ≤ d
  large : d ≤ b

/-- The assumptions follow from the endpoint counts and a cap in [0,b]. -/
theorem parameters (hk : 0 < k) (h : r + s = k) (hf : r ≤ s)
    (hd : 0 ≤ d) (hu : d ≤ (s : ℝ) / k) :
    Range r s ((r : ℝ) / k) ((s : ℝ) / k) d := by
  have he : (r : ℝ) + s = k := by exact_mod_cast h
  refine ⟨hf, by positivity, div_le_div_of_nonneg_right
    (by exact_mod_cast hf) (by positivity), ?_, ?_, hd, hu⟩
  · rw [← add_div, he, div_self (by positivity)]
  · ring

def peak (a b : ℝ) (l t : ℕ) (x : ℝ) : ℝ :=
  max (max (a - (l : ℝ) + x) 0) (b - (t : ℝ) - x)

def score (a b : ℝ) (L R : Counts k) (X : Shift k) : ℝ :=
  ∑ i, peak a b (L i) (R i) (X i)

structure Feasible (r s : ℕ) (d : ℝ) (L R : Counts k) (X : Shift k) : Prop where
  left : (∑ i, L i) = r
  right : (∑ i, R i) = s
  bound : ∀ i, |X i| ≤ d
  balance : (∑ i, X i) = 0

def A (a d : ℝ) := min a d

def B (b d : ℝ) := min (b - 1/2) d

/-- Sum of the individual minima for a prescribed overlap. -/
def base (r s e : ℕ) (a b d : ℝ) : ℝ :=
  ((r : ℝ) - e) * (b - d) + ((s : ℝ) - e) * (a - A a d) + e * (b - B b d)

/-- Sum of the rightmost individual minimizing shifts. -/
def drift (r s e : ℕ) (a b d : ℝ) : ℝ :=
  r * d - s * A a d + e * (A a d + B b d)

/-- The cost V_e. A negative drift requires extra movement. -/
def value (r s e : ℕ) (a b d : ℝ) : ℝ :=
  base r s e a b d + max (-(drift r s e a b d)) 0

def bit (U : Marks k) : Counts k := fun i => if i ∈ U then 1 else 0

/-- The four values in order are left, right, both and neither. -/
def rows (U V : Marks k) (l t c n : ℝ) : Shift k :=
  fun i => if i ∈ U then (if i ∈ V then c else l) else if i ∈ V then t else n

theorem sum_bit (U : Marks k) : (∑ i, bit U i) = U.card := by
  unfold bit
  rw [← sum_filter]
  simp

/-- Mark all occupied slots and extend the marks to the number of copies. -/
theorem mark_slots (ht : r ≤ k) (hs : (∑ i, L i) = r) :
    ∃ U : Marks k, U.card = r ∧ ∀ i, i ∉ U → L i = 0 := by
  let W := univ.filter (fun i => 0 < L i)
  have hw : W.card ≤ r := by
    rw [← hs, ← sum_bit]
    apply sum_le_sum
    intro i _
    rw [bit]
    split
    · exact (mem_filter.mp (by assumption : i ∈ W)).2
    · exact Nat.zero_le _
  obtain ⟨S, hsub, _, hc⟩ := exists_subsuperset_card_eq (subset_univ W) hw (by simpa using ht)
  refine ⟨S,hc,?_⟩
  intro i hi
  exact Nat.eq_zero_of_not_pos (fun hp => hi (hsub (mem_filter.mpr ⟨mem_univ _,hp⟩)))

/-- Conversely, every prescribed overlap from 0 to r can be realized. -/
theorem realize_marks (h : r + s = k) (hf : r ≤ s) (he : e ≤ r) :
    ∃ U V : Marks k, U.card = r ∧ V.card = s ∧ (U ∩ V).card = e := by
  have ht : r ≤ (univ : Marks k).card := by rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨U, _, hU⟩ := exists_subset_card_eq ht
  obtain ⟨I, hI, ci⟩ := exists_subset_card_eq (show e ≤ U.card by omega)
  have hdiff : (univ \ U).card = s := by
    rw [card_sdiff (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨J, hJ, cj⟩ := exists_subset_card_eq (show s - e ≤ (univ \ U).card by omega)
  have dis : Disjoint I J :=
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp (hJ hj)).2 (hI hi))
  refine ⟨U, I ∪ J, hU, ?_, ?_⟩
  · rw [card_union_of_disjoint dis]
    omega
  · have hu : U ∩ (I ∪ J) = I := by
      ext i
      rw [mem_inter, mem_union]
      exact ⟨fun h => h.2.resolve_right (fun hj => (mem_sdiff.mp (hJ hj)).2 h.1),
        fun hi => ⟨hI hi, Or.inl hi⟩⟩
    rw [hu, ci]

/-- Equal total numbers of slots and marks force e unmarked slots. -/
theorem sum_rows (h : r + s = k) (hU : U.card = r) (hV : V.card = s)
    (he : (U ∩ V).card = e) (l t c n : ℝ) :
    (∑ i, rows U V l t c n i) =
      ((r : ℝ) - e) * l + ((s : ℝ) - e) * t + e * c + e * n := by
  have each (i) : rows U V l t c n i =
      n + (if i ∈ U then l - n else 0) + (if i ∈ V then t - n else 0) +
        (if i ∈ U ∩ V then c - l - t + n else 0) := by
    by_cases u : i ∈ U <;> by_cases v : i ∈ V <;> simp [rows, u, v]
    ring
  simp only [each, sum_add_distrib, ← sum_filter]
  have filt (W : Marks k) : univ.filter (fun i => i ∈ W) = W := by ext; simp
  simp only [filt, sum_const, nsmul_eq_mul, hU, hV, he,
    card_univ, Fintype.card_fin, ← h, Nat.cast_add]
  ring

/-! ## Lower bound with arbitrary endpoint multiplicities -/

def floors (U V : Marks k) (a b d : ℝ) :=
  rows U V (b - d) (a - A a d) 0 (b - B b d)

def preferred (U V : Marks k) (a b d : ℝ) :=
  rows U V d (-(A a d)) d (B b d)

/-- Two affine lower bounds suffice. A doubly marked slot containing
repeated copies is charged only zero and X i minus the cap. -/
theorem slot_lower (hp : Range r s a b d) (i : Fin k)
    (hu : i ∉ U → L i = 0) (hv : i ∉ V → R i = 0) (hx : |X i| ≤ d) :
    floors U V a b d i ≤ peak a b (L i) (R i) (X i) ∧
      floors U V a b d i + X i - preferred U V a b d i ≤ peak a b (L i) (R i) (X i) := by
  have lo : a - (L i : ℝ) + X i ≤ peak a b (L i) (R i) (X i) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hi : b - (R i : ℝ) - X i ≤ peak a b (L i) (R i) (X i) := le_max_right _ _
  have nonneg : 0 ≤ peak a b (L i) (R i) (X i) := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨xmin,xmax⟩ := abs_le.mp hx
  by_cases u : i ∈ U
  · by_cases v : i ∈ V
    · simp only [floors, preferred, rows, if_pos u, if_pos v]
      exact ⟨nonneg, by linarith only [xmax, nonneg]⟩
    · simp only [floors, preferred, rows, if_pos u, if_neg v]
      have hv' : (R i : ℝ) = 0 := by exact_mod_cast hv v
      constructor <;> linarith only [hi, hv', xmax]
  have hu' : (L i : ℝ) = 0 := by exact_mod_cast hu u
  by_cases v : i ∈ V
  · simp only [floors, preferred, rows, if_neg u, if_pos v]
    constructor
    · rcases le_total a d with h | h
      · rw [A, min_eq_left h, sub_self]
        exact nonneg
      · rw [A, min_eq_right h]
        linarith only [lo, hu', xmin]
    · linarith only [lo, hu']
  have hv' : (R i : ℝ) = 0 := by exact_mod_cast hv v
  simp only [floors, preferred, rows, if_neg u, if_neg v, B]
  rcases le_total (b - 1/2) d with h | h
  · rw [min_eq_left h]
    constructor <;> linarith only [lo, hi, hu', hv', hp.unit]
  · rw [min_eq_right h]
    constructor <;> linarith only [hi, hv', xmax]

theorem sum_floors (h : r + s = k) (hU : U.card = r) (hV : V.card = s)
    (he : (U ∩ V).card = e) :
    (∑ i, floors U V a b d i) = base r s e a b d := by
  rw [floors, sum_rows h hU hV he, base, mul_zero, add_zero]

theorem sum_preferred (h : r + s = k) (hU : U.card = r) (hV : V.card = s)
    (he : (U ∩ V).card = e) :
    (∑ i, preferred U V a b d i) = drift r s e a b d := by
  rw [preferred, sum_rows h hU hV he, drift]
  ring

/-- A branch lower bound for every extension of the marks. -/
theorem branch_lower (h : r + s = k) (hp : Range r s a b d)
    (hU : U.card = r) (hV : V.card = s) (he : (U ∩ V).card = e)
    (hu : ∀ i, i ∉ U → L i = 0) (hv : ∀ i, i ∉ V → R i = 0)
    (hx : ∀ i, |X i| ≤ d) (hz : ∑ i, X i = 0) :
    value r s e a b d ≤ score a b L R X := by
  have first := sum_le_sum (s := univ) fun i _ =>
    (slot_lower hp i (hu i) (hv i) (hx i)).1
  have second := sum_le_sum (s := univ) fun i _ =>
    (slot_lower hp i (hu i) (hv i) (hx i)).2
  rw [sum_floors h hU hV he] at first
  rw [sum_sub_distrib, sum_add_distrib, sum_floors h hU hV he, hz,
    sum_preferred h hU hV he] at second
  rw [value, score, ← le_sub_iff_add_le']
  exact max_le (by linarith only [second]) (by linarith only [first])

/-- Every feasible allocation pays at least one branch value. -/
theorem lower (h : r + s = k) (hp : Range r s a b d) (ht : Feasible r s d L R X) :
    ∃ e ≤ r, value r s e a b d ≤ score a b L R X := by
  obtain ⟨U,hU,hu⟩ := mark_slots (by omega : r ≤ k) ht.left
  obtain ⟨V,hV,hv⟩ := mark_slots (by omega : s ≤ k) ht.right
  exact ⟨(U ∩ V).card, (card_le_card inter_subset_left).trans_eq hU,
    branch_lower h hp hU hV rfl hu hv ht.bound ht.balance⟩

/-! ## Balancing shifts and attaining the minimum -/

/-- Bounds on the two truncated levels. -/
theorem levels (hp : Range r s a b d) :
    0 ≤ A a d ∧ A a d ≤ a ∧ A a d ≤ d ∧
    0 ≤ B b d ∧ B b d ≤ b - 1/2 ∧ B b d ≤ d := by
  exact ⟨le_min hp.nonneg hp.small, min_le_left _ _, min_le_right _ _,
    le_min (by linarith only [hp.unit, hp.sorted]) hp.small, min_le_left _ _, min_le_right _ _⟩

theorem left_mass (hp : Range r s a b d) : r * d ≤ s * A a d := by
  rcases le_total a d with h | h
  · rw [A, min_eq_left h, ← hp.ratio]
    exact mul_le_mul_of_nonneg_left hp.large (by positivity)
  · rw [A, min_eq_right h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.few) hp.small

/-- Split a prescribed nonnegative change evenly over a class of slots.
The empty class requires no division. -/
theorem spread {n q t : ℝ} (hn : 0 ≤ n) (hq : 0 ≤ q) (ht : 0 ≤ t) (hc : t ≤ n * q) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ q ∧ n * u = t := by
  rcases eq_or_lt_of_le hn with h | h
  · rw [← h, zero_mul] at hc
    exact ⟨0, le_rfl, hq, by rw [mul_zero]; exact le_antisymm ht hc⟩
  exact ⟨t / n, div_nonneg ht hn, (div_le_iff₀ h).mpr (hc.trans_eq (mul_comm _ _)),
    mul_div_cancel₀ t h.ne'⟩

/-- Raise the right-only shifts by u and lower the doubly marked
shifts by v. At least one of these changes has zero total size. -/
theorem adjustments (hp : Range r s a b d) (he : e ≤ r) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ A a d ∧ 0 ≤ v ∧ v ≤ d + A a d ∧
      ((s : ℝ) - e) * u = max (-(drift r s e a b d)) 0 ∧
      e * v = max (drift r s e a b d) 0 := by
  obtain ⟨ha, _, _, hb, _, hb'⟩ := levels hp
  have hcount : 0 ≤ (s : ℝ) - e := sub_nonneg.mpr (by exact_mod_cast he.trans hp.few)
  have h1 : max (-(drift r s e a b d)) 0 ≤ ((s : ℝ) - e) * A a d := by
    rw [drift]
    apply max_le _ (mul_nonneg hcount ha)
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hp.small,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) e) hb]
  have h2 : max (drift r s e a b d) 0 ≤ e * (d + A a d) := by
    rw [drift]
    apply max_le _ (mul_nonneg (by positivity) (add_nonneg hp.small ha))
    linarith only [left_mass hp,
      mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α := ℝ) e)]
  obtain ⟨u,hu,hu',cu⟩ := spread hcount ha (le_max_right _ _) h1
  obtain ⟨v,hv,hv',cv⟩ := spread (by positivity) (add_nonneg hp.small ha) (le_max_right _ _) h2
  exact ⟨u,v,hu,hu',hv,hv',cu,cv⟩

def chosen (U V : Marks k) (a b d u v : ℝ) : Shift k :=
  rows U V d (u - A a d) (d - v) (B b d)

def charges (U V : Marks k) (a b d u : ℝ) : Shift k :=
  rows U V (b - d) (a - A a d + u) 0 (b - B b d)

/-- The chosen shift stays inside the cap, and each score equals
its individual minimum plus the assigned upward correction. -/
theorem chosen_slot (hp : Range r s a b d) (U V : Marks k) {u v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ A a d) (hv : 0 ≤ v) (hv' : v ≤ d + A a d) (i : Fin k) :
    |chosen U V a b d u v i| ≤ d ∧
    peak a b (bit U i) (bit V i) (chosen U V a b d u v i) = charges U V a b d u i := by
  obtain ⟨_, ha, ha', hb, hb', hb''⟩ := levels hp
  have eq := hp.unit
  have hd := hp.large
  have hn := hp.small
  by_cases l : i ∈ U
  · by_cases t : i ∈ V
    · simp only [chosen, charges, rows, bit, peak, if_pos l, if_pos t,
        Nat.cast_one, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · linarith only [hv', ha']
      · linarith only [hv]
      · rw [max_eq_right (by linarith only [hv, hd, eq] : a - 1 + (d - v) ≤ 0)]
        exact max_eq_left (by linarith only [eq, ha, hv'])
    · simp only [chosen, charges, rows, bit, peak, if_pos l, if_neg t,
        Nat.cast_one, Nat.cast_zero, sub_zero]
      refine ⟨by rw [abs_of_nonneg hn], max_eq_right (max_le ?_ ?_)⟩
      · linarith only [eq, hd]
      · linarith only [hd]
  by_cases t : i ∈ V
  · simp only [chosen, charges, rows, bit, peak, if_neg l, if_pos t,
      Nat.cast_one, Nat.cast_zero, sub_zero, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith only [hu, ha']
    · linarith only [hu', hn]
    · rw [max_eq_left (by linarith only [ha, hu] : 0 ≤ a + (u - A a d)),
        max_eq_left (by linarith only [eq, ha, hu] : b - 1 - (u - A a d) ≤ a + (u - A a d))]
      ring
  · simp only [chosen, charges, rows, bit, peak, if_neg l, if_neg t,
      Nat.cast_zero, sub_zero]
    rw [abs_of_nonneg hb]
    exact ⟨hb'', max_eq_right (max_le (by linarith only [eq,hb']) (by linarith only [hb']))⟩

/-- For every pair of mark sets there is a balanced shift attaining
the branch value, using exactly the indicated endpoint copies. -/
theorem branch_upper (h : r + s = k) (hp : Range r s a b d)
    (hU : U.card = r) (hV : V.card = s) (he : (U ∩ V).card = e) :
    ∃ X : Shift k, Feasible r s d (bit U) (bit V) X ∧
      score a b (bit U) (bit V) X = value r s e a b d := by
  have hcount : e ≤ r := by
    rw [← he, ← hU]
    exact card_le_card inter_subset_left
  obtain ⟨u,v,hu,hu',hv,hv',cu,cv⟩ := adjustments hp hcount
  have ht := chosen_slot hp U V hu hu' hv hv'
  refine ⟨chosen U V a b d u v,
    ⟨(sum_bit _).trans hU, (sum_bit _).trans hV, fun i => (ht i).1, ?_⟩, ?_⟩
  · have id : drift r s e a b d + max (-(drift r s e a b d)) 0 =
        max (drift r s e a b d) 0 := by
      rcases le_total 0 (drift r s e a b d) with h1 | h1
      · rw [max_eq_left h1, max_eq_right (neg_nonpos.mpr h1), add_zero]
      · rw [max_eq_right h1, max_eq_left (neg_nonneg.mpr h1), add_neg_cancel]
    rw [chosen, sum_rows h hU hV he]
    rw [← cu, ← cv, drift] at id
    linarith only [id]
  · rw [score, sum_congr rfl (fun i _ => (ht i).2), charges, sum_rows h hU hV he,
      value, base, ← cu]
    ring

/-- A feasible allocation attaining any requested branch. -/
theorem upper (h : r + s = k) (hp : Range r s a b d) (he : e ≤ r) :
    ∃ U V : Marks k, ∃ X : Shift k, (U ∩ V).card = e ∧
      Feasible r s d (bit U) (bit V) X ∧
      score a b (bit U) (bit V) X = value r s e a b d := by
  obtain ⟨U,V,hU,hV,hI⟩ := realize_marks h hp.few he
  obtain ⟨X,hX,hval⟩ := branch_upper h hp hU hV hI
  exact ⟨U,V,X,hI,hX,hval⟩

/-- The minimum over the r+1 branches equals the minimum over
all constrained count tables. We supply a realizing table with
no repeated endpoint of either type in any slot. -/
theorem exact_minimum (h : r + s = k) (hp : Range r s a b d) :
    ∃ e ≤ r, (∀ t ≤ r, value r s e a b d ≤ value r s t a b d) ∧
      (∃ U V : Marks k, ∃ X : Shift k, (U ∩ V).card = e ∧
        Feasible r s d (bit U) (bit V) X ∧
        score a b (bit U) (bit V) X = value r s e a b d) ∧
      ∀ (L R : Counts k) (X : Shift k), Feasible r s d L R X →
        value r s e a b d ≤ score a b L R X := by
  have hn : (range (r+1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨e,he,ht⟩ := exists_min_image _ (fun j => value r s j a b d) hn
  have hr : e ≤ r := Nat.lt_succ_iff.mp (mem_range.mp he)
  have best (t) (h : t ≤ r) := ht t (mem_range.mpr (Nat.lt_succ_iff.mpr h))
  refine ⟨e,hr,best,upper h hp hr,?_⟩
  intro L R X hfeas
  obtain ⟨t,ht,hbound⟩ := lower h hp hfeas
  exact (best t ht).trans hbound

/-! ## Choosing a single minimizing integer

The two affine functions defining a branch have slopes -z and v-z.
The selector below works directly on the integers. If v ≤ z it uses
the maximum possible overlap. Otherwise a single quotient suffices.
-/

def uLevel (r s : ℕ) (a d : ℝ) := s * A a d - r * d
def vLevel (a b d : ℝ) := A a d + B b d
def zLevel (a b d : ℝ) := a + 2 * B b d - d

def lineCost (u v z : ℝ) (i : ℕ) : ℝ :=
  max (-(i : ℝ) * z) ((i : ℝ) * (v - z) - u)

def selector (r : ℕ) (u v z : ℝ) : ℕ :=
  if v ≤ z then r else min r ⌊(u + z) / v⌋₊

theorem nonnegative_z (hp : Range r s a b d) : 0 ≤ zLevel a b d := by
  unfold zLevel B
  rcases le_total (b - 1/2) d with h | h
  · rw [min_eq_left h]; linarith only [hp.unit,hp.large]
  · rw [min_eq_right h]; linarith only [hp.small,hp.nonneg]

theorem quarter (hp : Range r s a b d) (hd : d ≤ 1/4) :
    vLevel a b d ≤ zLevel a b d := by
  unfold vLevel zLevel B A
  rcases le_total (b - 1/2) d with h | h
  · rw [min_eq_left h]; linarith only [hp.unit,hd,min_le_right a d]
  · rw [min_eq_right h]; linarith only [min_le_left a d]

/-- Remove the common constant from the branch objective. -/
theorem lines (hp : Range r s a b d) (i : ℕ) :
    value r s i a b d = 2 * r * (b - d) +
      lineCost (uLevel r s a d) (vLevel a b d) (zLevel a b d) i := by
  have c1 : base r s i a b d - drift r s i a b d =
      2 * r * (b - d) + (-(i : ℝ) * zLevel a b d) := by
    unfold base drift zLevel
    linarith only [hp.ratio]
  have c2 : base r s i a b d = 2 * r * (b - d) +
      ((i : ℝ) * (vLevel a b d - zLevel a b d) - uLevel r s a d) := by
    unfold base uLevel vLevel zLevel
    linarith only [hp.ratio]
  rw [value, lineCost, ← max_add_add_left, ← max_add_add_left, add_zero,
    ← sub_eq_add_neg, c1, c2]

/-- The floor rule for a pair of affine costs of opposite slopes.
The direct argument includes an empty range and a tie at the bend. -/
theorem floor_rule {u v z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) :
    selector r u v z ≤ r ∧
      ∀ i ≤ r, lineCost u v z (selector r u v z) ≤ lineCost u v z i := by
  by_cases h : v ≤ z
  · rw [selector, if_pos h]
    refine ⟨le_rfl, ?_⟩
    intro i hi
    have hc : (i : ℝ) ≤ r := by exact_mod_cast hi
    apply max_le_max
    · exact mul_le_mul_of_nonneg_right (neg_le_neg hc) hz
    · exact sub_le_sub (mul_le_mul_of_nonpos_right hc (sub_nonpos.mpr h)) le_rfl
  have hv := lt_of_not_ge h
  have hpos := hz.trans_lt hv
  let n := ⌊(u + z) / v⌋₊
  let j := min r n
  have low : (n : ℝ) * v ≤ u + z :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg (add_nonneg hu hz) hpos.le))
  have high : u + z < ((n : ℝ) + 1) * v :=
    (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  rw [selector, if_neg h]
  refine ⟨min_le_left _ _, ?_⟩
  intro i hi
  change lineCost u v z j ≤ _
  rcases lt_trichotomy i j with hl | hl | hl
  · have gap : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
    have hj : (j : ℝ) ≤ n := by exact_mod_cast (min_le_right r n)
    have h1 := mul_le_mul_of_nonneg_right gap hz
    have h2 := (mul_le_mul_of_nonneg_right hj hpos.le).trans low
    apply le_trans _ (le_max_left _ _)
    exact max_le (by linarith only [h1,hz]) (by linarith only [h1,h2])
  · rw [hl]
  · have heq : j = n := by unfold j at hl ⊢; omega
    have gap : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
    rw [← heq] at high
    have h1 := mul_le_mul_of_nonneg_right gap (sub_nonneg.mpr hv.le)
    apply le_trans _ (le_max_right _ _)
    exact max_le (by linarith only [h1,high]) (by linarith only [h1,hv])

/-- Exact integer minimizer of the endpoint overlap problem. -/
theorem best_overlap (hp : Range r s a b d) :
    let j := selector r (uLevel r s a d) (vLevel a b d) (zLevel a b d)
    j ≤ r ∧ ∀ i ≤ r, value r s j a b d ≤ value r s i a b d := by
  have hu : 0 ≤ uLevel r s a d := sub_nonneg.mpr (left_mass hp)
  obtain ⟨hj, best⟩ := floor_rule (r := r) (v := vLevel a b d) hu (nonnegative_z hp)
  refine ⟨hj, ?_⟩
  intro i hi
  rw [lines hp, lines hp i]
  exact add_le_add le_rfl (best i hi)

/-- Up to a quarter of the normalized budget, full overlap is optimal. -/
theorem full_overlap (hp : Range r s a b d) (hd : d ≤ 1/4) (he : e ≤ r) :
    value r s r a b d ≤ value r s e a b d := by
  have best := (best_overlap hp).2 e he
  rwa [selector, if_pos (quarter hp hd)] at best

/-! ## Optimizing the endpoint proportions for a cap up to 1/4 -/

def leftCurve (x d : ℝ) := 2*x - 3*x^2 - 3*x*d
def middleCurve (x d : ℝ) := 2*x - 3*x^2 - (1-x)*d
def rightCurve (x d : ℝ) := 3*x/2 - 2*x^2 - d + 2*x*d

def envelope (x d : ℝ) :=
  max (max (leftCurve x d) (middleCurve x d)) (rightCurve x d)

/-- When the optimum uses full overlap, its two affine descriptions
reduce to a maximum of three quadratics in the endpoint proportion. -/
theorem three_curves (hp : Range r s a b d) (hd : d ≤ 1/4) :
    max (a * (2 * b - a - d - 2 * B b d))
        ((b - a) * (a - A a d) + a * (b - B b d)) = envelope a d := by
  have hb : b = 1 - a := by linarith only [hp.unit]
  unfold envelope
  rcases le_total d (b - 1/2) with h | h
  · rw [B, min_eq_right h]
    have more : rightCurve a d ≤ middleCurve a d := by
      unfold rightCurve middleCurve
      rw [hb] at h
      linarith only [mul_le_mul_of_nonneg_left h hp.nonneg]
    rw [max_eq_left (more.trans (le_max_right _ _))]
    have first : a * (2 * b - a - d - 2 * d) = leftCurve a d := by
      rw [hb, leftCurve]
      ring
    rw [first]
    rcases le_total d a with lo | lo
    · rw [A, min_eq_right lo, hb, middleCurve]
      congr 1
      ring
    · have last : middleCurve a d ≤ leftCurve a d := by
        unfold middleCurve leftCurve
        linarith only [mul_le_mul_of_nonneg_right (lo.trans hd) hp.small]
      rw [A, min_eq_left lo, sub_self, mul_zero, zero_add, max_eq_left last]
      apply max_eq_left
      rw [hb, leftCurve]
      rw [hb] at h
      linarith only [mul_le_mul_of_nonneg_left h hp.nonneg]
  · have ha : 1/4 ≤ a := by linarith only [hb,h,hd]
    have less : leftCurve a d ≤ middleCurve a d := by
      unfold leftCurve middleCurve
      linarith only [mul_le_mul_of_nonneg_right ha hp.small]
    have more : middleCurve a d ≤ rightCurve a d := by
      unfold middleCurve rightCurve
      rw [hb] at h
      linarith only [mul_le_mul_of_nonneg_left h hp.nonneg]
    rw [max_eq_right less, max_eq_right more, A, min_eq_right (hd.trans ha),
      B, min_eq_left h]
    have rhs : (b - a) * (a - d) + a * (b - (b - 1/2)) = rightCurve a d := by
      rw [hb,rightCurve]; ring
    rw [rhs]
    apply max_eq_right
    have hy : 0 ≤ b - 1/2 := by linarith only [hp.sorted,hp.unit]
    have h1 := mul_le_mul_of_nonneg_right (h.trans (hd.trans ha)) hp.small
    have h2 := mul_le_mul_of_nonneg_right (hd.trans ha) hy
    rw [hb] at h1 h2 ⊢
    rw [rightCurve]
    linarith only [h1,h2]

theorem normalized (h : r + s = k) (hp : Range r s a b d) (hd : d ≤ 1/4) :
    value r s r a b d = k * envelope a d := by
  have hc : (k : ℝ) = r + (s : ℝ) := by exact_mod_cast h.symm
  have ratio := hp.ratio
  have hr : (k : ℝ) * a = r := by
    rw [hc]
    linarith only [ratio, congrArg (fun z : ℝ => (r : ℝ) * z) hp.unit]
  have hs : (k : ℝ) * b = s := by
    rw [hc]
    linarith only [ratio, congrArg (fun z : ℝ => (s : ℝ) * z) hp.unit]
  rw [value, ← max_add_add_left, add_zero, ← sub_eq_add_neg, ← three_curves hp hd,
    mul_max_of_nonneg _ _ (by positivity)]
  congr 1
  · rw [base, drift, ← mul_assoc, hr]
    linarith only [ratio]
  · rw [base, mul_add, ← mul_assoc (k : ℝ) (b - a), mul_sub (k : ℝ) b a,
      hs, hr, ← mul_assoc (k : ℝ) a, hr]
    ring

def middleTop (d : ℝ) := (2+d)^2 / 12 - d
def rightTop (d : ℝ) := 9/32 - d/4 + d^2/2
def rate (d : ℝ) := max (middleTop d) (rightTop d)

def location (d : ℝ) :=
  if rightTop d ≤ middleTop d then (2+d)/6 else 3/8 + d/2

theorem rate_upper {x : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 1/4) :
    envelope x d ≤ rate d := by
  unfold envelope rate
  refine max_le (max_le ?_ ?_) ?_
  · apply le_trans _ (le_max_left _ _)
    unfold leftCurve middleTop
    linarith only [sq_nonneg (x - (2 - 3*d)/6), mul_nonneg h0
      (by linarith only [hd] : 0 ≤ 1 - 2*d)]
  · apply le_trans _ (le_max_left _ _)
    unfold middleCurve middleTop
    linarith only [sq_nonneg (x - (2+d)/6)]
  · apply le_trans _ (le_max_right _ _)
    unfold rightCurve rightTop
    linarith only [sq_nonneg (x - (3/8 + d/2))]

/-- Moving the proportion by δ loses at most 3δ² from the optimal
continuous rate, even where the two candidate maxima are tied. -/
theorem rate_near (x d : ℝ) :
    rate d - 3 * (x - location d)^2 ≤ envelope x d := by
  unfold rate location envelope
  split_ifs with h
  · rw [max_eq_left h]
    apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
    rw [middleCurve, middleTop]
    exact le_of_eq (by ring)
  · rw [max_eq_right (le_of_not_ge h)]
    apply le_trans _ (le_max_right _ _)
    rw [rightCurve, rightTop]
    linarith only [sq_nonneg (x - (3/8 + d/2))]

theorem location_bounds (h0 : 0 ≤ d) (hd : d ≤ 1/4) :
    1/3 ≤ location d ∧ location d ≤ 1/2 := by
  unfold location
  split <;> constructor <;> linarith only [h0,hd]

/-- Round ties down to respect the half-width restriction at odd k. -/
theorem nearest (hk : 2 ≤ k) {x : ℝ} (hlo : 1/3 ≤ x) (hhi : x ≤ 1/2) :
    ∃ r : ℕ, 1 ≤ r ∧ r + r ≤ k ∧ |(r : ℝ) - k*x| ≤ 1/2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < k*x - (1/2 : ℝ) := by
    linarith only [hk',mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) k)]
  let r := ⌈k*x - (1/2 : ℝ)⌉₊
  have low : k*x - (1/2 : ℝ) ≤ r := Nat.le_ceil _
  have high : (r : ℝ) < k*x - (1/2 : ℝ) + 1 := Nat.ceil_lt_add_one hpos.le
  have h1 : 0 < r := by exact_mod_cast (hpos.trans_le low)
  have h2 : (r : ℝ) + r < k + 1 := by
    linarith only [high, mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) k)]
  have hh : r + r < k + 1 := by exact_mod_cast h2
  exact ⟨r,h1,by omega,abs_le.mpr ⟨by linarith only [low],by linarith only [high]⟩⟩

/-- The continuous optimum is attained to within 3/(4k²) per slot
by an admissible endpoint count. The conclusion multiplies through
by k² to keep the rounding constant explicit. -/
theorem discrete_rate (hk : 2 ≤ k) (h0 : 0 ≤ d) (hd : d ≤ 1/4) :
    ∃ r s : ℕ, 1 ≤ r ∧ r ≤ s ∧ r + s = k ∧
      let a := (r : ℝ) / k
      let b := (s : ℝ) / k
      (∀ e ≤ r, value r s r a b d ≤ value r s e a b d) ∧
      (k : ℝ)^2 * rate d - 3/4 ≤ k * value r s r a b d ∧
      k * value r s r a b d ≤ (k : ℝ)^2 * rate d := by
  obtain ⟨l,h⟩ := location_bounds h0 hd
  obtain ⟨r,hr,hcount,hclose⟩ := nearest hk l h
  let s := k - r
  have hs : r ≤ s := by unfold s; omega
  have hsum : r + s = k := by unfold s; omega
  have hp : 0 < k := by omega
  have hp' : (0 : ℝ) < k := by positivity
  have hd' : d ≤ (s : ℝ) / k := by
    rw [le_div_iff₀ hp']
    have hcount' : (k : ℝ) ≤ s + (s : ℝ) := by
      exact_mod_cast (show k ≤ s + s by omega)
    linarith only [mul_le_mul_of_nonneg_right hd hp'.le,hcount',hp']
  have assumptions := parameters hp hsum hs h0 hd'
  refine ⟨r,s,hr,hs,hsum,fun _ he => full_overlap assumptions hd he,?_⟩
  dsimp only
  rw [normalized hsum assumptions hd]
  let x := (r : ℝ) / k
  have heq : (k : ℝ)^2 * (x - location d)^2 = ((r : ℝ) - k*location d)^2 := by
    rw [← mul_pow, mul_sub, show (k : ℝ)*x = r from mul_div_cancel₀ _ hp'.ne']
  have bound : ((r : ℝ) - k*location d)^2 ≤ 1/4 := by
    obtain ⟨h1,h2⟩ := abs_le.mp hclose
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  constructor
  · have hnear := mul_le_mul_of_nonneg_left (rate_near x d) (sq_nonneg (k : ℝ))
    unfold x at hnear heq
    linarith only [hnear, heq, bound]
  · rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (rate_upper h0 hd) (sq_nonneg _)

/-! ## Integer loss at an interior bend -/

/-- The two neighboring integers pay these respective premiums. -/
def premium (z v f : ℝ) : ℝ := min (z*f) ((v-z)*(1-f))

theorem premium_bounds {z v x : ℝ} (hz : 0 ≤ z) (hv : z ≤ v)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ premium z v x ∧ premium z v x ≤ v / 4 := by
  have low : 0 ≤ premium z v x :=
    le_min (mul_nonneg hz hx) (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hx'))
  have h1 : premium z v x ≤ z * x := min_le_left _ _
  have h2 : premium z v x ≤ (v-z) * (1-x) := min_le_right _ _
  refine ⟨low, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left h2 hx, mul_nonneg (hz.trans hv) (sq_nonneg (x - 1/2))]

/-- Exact loss for a real bend j+x between two allowed integers. -/
theorem premium_exact {j : ℕ} (hj : j + 1 ≤ r) {z v x : ℝ} (hz : 0 ≤ z) (hv : z ≤ v)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    IsLeast {w : ℝ | ∃ i ≤ r, lineCost (((j:ℝ) + x)*v) v z i = w}
      (-((j:ℝ) + x)*z + premium z v x) := by
  have first : lineCost (((j:ℝ) + x)*v) v z j = -((j:ℝ) + x)*z + z*x := by
    rw [lineCost, max_eq_left (by linarith only [mul_nonneg hx (hz.trans hv)] :
      (j:ℝ)*(v-z) - (j+x)*v ≤ -(j:ℝ)*z)]
    ring
  have next : lineCost (((j:ℝ) + x)*v) v z (j+1) = -((j:ℝ) + x)*z + (v-z)*(1-x) := by
    rw [lineCost, Nat.cast_add, Nat.cast_one]
    rw [max_eq_right (by linarith only [mul_nonneg (sub_nonneg.mpr hx') (hz.trans hv)] :
      -((j:ℝ)+1)*z ≤ ((j:ℝ)+1)*(v-z) - (j+x)*v)]
    ring
  constructor
  · unfold premium
    rcases le_total (z*x) ((v-z)*(1-x)) with h | h
    · exact ⟨j,by omega, by rw [min_eq_left h, first]⟩
    · exact ⟨j+1,hj,by rw [min_eq_right h,next]⟩
  · rintro w ⟨i,_,rfl⟩
    by_cases hi : i ≤ j
    · have h : (i : ℝ) ≤ j := by exact_mod_cast hi
      apply le_trans _ (le_max_left _ _)
      linarith only [mul_le_mul_of_nonneg_right h hz,
        show premium z v x ≤ z*x from min_le_left _ _]
    · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      apply le_trans _ (le_max_right _ _)
      linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hv),
        show premium z v x ≤ (v-z)*(1-x) from min_le_right _ _]

/-- A family with both nearest integers tied and a constant gap
of 1/9 above the relaxed price. Here k = 24 + 72m and d = 5/8. -/
theorem tied_example (m : ℕ) :
    let r := 5 + 15*m
    let s := 19 + 57*m
    let target := ((24 + 72*m : ℕ) : ℝ) * (25/432) + 1/9
    (∀ i ≤ r, target ≤ value r s i (5/24) (19/24) (5/8)) ∧
      value r s (1+5*m) (5/24) (19/24) (5/8) = target ∧
      value r s (2+5*m) (5/24) (19/24) (5/8) = target := by
  have hA : A (5/24) (5/8) = 5/24 := by unfold A; norm_num
  have hB : B (19/24) (5/8) = 7/24 := by unfold B; norm_num
  dsimp only
  simp only [value, base, drift, hA, hB, Nat.cast_add, Nat.cast_mul]
  push_cast
  refine ⟨?_,?_,?_⟩
  · intro i _
    by_cases h : i ≤ 1 + 5*m
    · have he : (i : ℝ) ≤ 1 + 5*m := by exact_mod_cast h
      rw [← sub_le_iff_le_add']
      exact le_trans (by linarith only [he]) (le_max_left _ _)
    · have he : 2 + 5*(m : ℝ) ≤ i := by exact_mod_cast (show 2 + 5*m ≤ i by omega)
      rw [← sub_le_iff_le_add']
      exact le_trans (by linarith only [he]) (le_max_right _ _)
  · rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    ring

/-! ## Returning to the half-integer grid

Write t for the scale of one imbalance step in the real problem.
Starting with |X| ≤ tD, we first contract all shifts by a common
factor. Each changes by at most t. We can then round them without
exceeding D or changing their total. No continuity estimate on the
optimized value as a function of D is needed.
-/

/-- Round real numbers of sum zero to integers of sum zero. -/
theorem round_zero (x : Shift k) (hx : ∑ i, x i = 0) :
    ∃ z : Fin k → ℤ, (∑ i, z i) = 0 ∧ ∀ i, |(z i : ℝ) - x i| < 1 := by
  let a : Fin k → ℤ := fun i => ⌊x i⌋
  let S := univ.filter (fun i => (a i : ℝ) < x i)
  let n : ℤ := -(∑ i, a i)
  have sum : (n : ℝ) = ∑ i, (x i - (a i : ℝ)) := by
    rw [sum_sub_distrib, hx, zero_sub]
    simp [n]
  have hn : 0 ≤ n := by
    have h : (0:ℝ) ≤ n := by
      rw [sum]
      exact sum_nonneg fun i _ => sub_nonneg.mpr (Int.floor_le _)
    exact_mod_cast h
  have hS : (n : ℝ) ≤ S.card := by
    rw [sum]
    calc
      _ ≤ ∑ i, if i ∈ S then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        split_ifs with hi
        · exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
        · exact sub_nonpos.mpr (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
      _ = _ := by rw [← sum_filter]; simp
  have hc : n ≤ (S.card : ℤ) := by exact_mod_cast hS
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (by omega : n.toNat ≤ S.card)
  refine ⟨fun i => a i + if i ∈ T then 1 else 0, ?_, ?_⟩
  · rw [sum_add_distrib, ← sum_filter]
    have card : (T.card : ℤ) = -(∑ i, a i) := by
      change (T.card : ℤ) = n
      omega
    simp [card]
  · intro i
    have he : (a i : ℝ) ≤ x i := Int.floor_le _
    have hf : x i < (a i : ℝ) + 1 := Int.lt_floor_add_one _
    change |((a i + if i ∈ T then 1 else 0 : ℤ) : ℝ) - x i| < 1
    split_ifs with hi
    · have h : (a i : ℝ) < x i := (mem_filter.mp (hT hi)).2
      rw [Int.cast_add, Int.cast_one, abs_lt]
      constructor <;> linarith only [h, hf]
    · rw [add_zero, abs_lt]
      constructor <;> linarith only [he, hf]

variable {t D : ℝ}

/-- Contract a vector inside a cap D by one unit in normalized coordinates. -/
theorem contract (ht : 0 < t) (hD : 1 ≤ D) (hx : ∀ i, |X i| ≤ t * D)
    (hs : ∑ i, X i = 0) :
    ∃ Y : Shift k, (∑ i, Y i = 0) ∧ ∀ i, |Y i| ≤ D - 1 ∧ |t * Y i - X i| ≤ t := by
  have h0 : 0 < D := by linarith only [hD]
  let z := fun i => X i / (t * D)
  have sum : ∑ i, z i = 0 := by
    simp only [z, div_eq_mul_inv, ← sum_mul, hs, zero_mul]
  refine ⟨fun i => (D - 1) * z i, by rw [← mul_sum, sum, mul_zero], ?_⟩
  intro i
  have hz : |z i| ≤ 1 := by
    rw [show z i = X i / (t * D) from rfl, abs_div, abs_of_pos (mul_pos ht h0),
      div_le_iff₀ (mul_pos ht h0), one_mul]
    exact hx i
  have he : t * D * z i = X i := mul_div_cancel₀ _ (mul_pos ht h0).ne'
  constructor
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hD)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hD)
  · rw [show t * ((D - 1) * z i) - X i = -(t * z i) by linarith only [he],
      abs_neg, abs_mul, abs_of_pos ht]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz ht.le

/-- A grid offset of zero or half a unit is allowed in each row.
It suffices that the offsets sum to zero. -/
theorem round_shift (ht : 0 < t) (hD : 1/2 ≤ D) (hx : ∀ i, |X i| ≤ t * D)
    (hs : ∑ i, X i = 0) {δ : Shift k} (hb : ∀ i, |δ i| ≤ 1/2) (hz : ∑ i, δ i = 0) :
    ∃ z : Fin k → ℤ, (∑ i, z i) = 0 ∧
      ∀ i, |(z i : ℝ) - δ i| ≤ D ∧ |t * ((z i : ℝ) - δ i) - X i| ≤ 2 * t := by
  by_cases h : 1 ≤ D
  · obtain ⟨Y,hy,bound⟩ := contract ht h hx hs
    have htotal : (∑ i, (Y i + δ i)) = 0 := by rw [sum_add_distrib, hy, hz, add_zero]
    obtain ⟨z,sz,err⟩ := round_zero _ htotal
    refine ⟨z,sz,?_⟩
    intro i
    obtain ⟨h1,h2⟩ := bound i
    have e := abs_lt.mp (err i)
    have y := abs_le.mp h1
    have r := abs_le.mp h2
    constructor
    · rw [abs_le]
      constructor <;> linarith only [e, y]
    · have lo := mul_le_mul_of_nonneg_left e.1.le ht.le
      have hi := mul_le_mul_of_nonneg_left e.2.le ht.le
      rw [abs_le]
      constructor <;> linarith only [lo, hi, r]
  · refine ⟨fun _ => 0, by simp, ?_⟩
    intro i
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hb i)).1 ht.le
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hb i)).2 ht.le
    have h3 := mul_le_mul_of_nonneg_left (le_of_not_ge h) ht.le
    rw [Int.cast_zero, zero_sub, abs_neg]
    refine ⟨(hb i).trans hD, ?_⟩
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, abs_le.mp (hx i), ht]

/-- Imbalance in actual copies before multiplication by t. -/
def theta (M P : Counts k) : Shift k := fun i => ((P i : ℝ) - M i) / 2

def scaled (M P : Counts k) (t : ℝ) : Shift k := fun i => t * theta M P i

/-- A complete integer table. M and P refer to the two frequent sites. -/
structure Table (r s p : ℕ) (D : ℝ) (L R M P : Counts k) : Prop where
  left : (∑ i, L i) = r
  right : (∑ i, R i) = s
  minus : (∑ i, M i) = k * p
  plus : (∑ i, P i) = k * p
  degree : ∀ i, L i + R i + M i + P i = 2*p + 1
  cap : ∀ i, |theta M P i| ≤ D

variable {M P : Counts k} {p : ℕ}

theorem scaled_valid (ht : 0 < t) (tab : Table r s p D L R M P) :
    Feasible r s (t * D) L R (scaled M P t) := by
  refine ⟨tab.left, tab.right, ?_, ?_⟩
  · intro i
    rw [scaled, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (tab.cap i) ht.le
  · simp only [scaled, theta, div_eq_mul_inv, ← mul_sum, ← sum_mul,
      sum_sub_distrib, ← Nat.cast_sum, tab.plus, tab.minus, sub_self, zero_mul, mul_zero]

def offset (L R : Counts k) : Shift k := fun i => (1 - (L i : ℝ) - R i) / 2

theorem offset_sum (h : r + s = k) (hl : ∑ i, L i = r) (hr : ∑ i, R i = s) :
    ∑ i, offset L R i = 0 := by
  have hc : (r : ℝ) + s = k := by exact_mod_cast h
  simp only [offset, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum,
    hl, hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [show (k : ℝ) - r - s = 0 by linarith only [hc], zero_mul]

theorem offset_bound (U V : Marks k) (i : Fin k) :
    |offset (bit U) (bit V) i| ≤ 1/2 := by
  by_cases u : i ∈ U <;> by_cases v : i ∈ V <;> norm_num [offset, bit, u, v]
  all_goals rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]

/-- A sufficiently large frequent multiplicity permits the rounded
shift on both sides. The assumption involves b, independent of D. -/
theorem room {δ z : ℝ} (ht : 0 < t) (hp : b + 3 * t ≤ p * t)
    (ho : |δ| ≤ 1/2) (hx : |t * (z - δ)| ≤ b + 2 * t) :
    0 ≤ (p : ℝ) + z ∧ 0 ≤ (p : ℝ) + 2 * δ - z := by
  have hδ := mul_le_mul_of_nonneg_left (abs_le.mp ho).1 ht.le
  constructor
  · apply nonneg_of_mul_nonneg_left _ ht
    linarith only [hp, hδ, (abs_le.mp hx).1, ht]
  · apply nonneg_of_mul_nonneg_left _ ht
    linarith only [hp, hδ, (abs_le.mp hx).2, ht]

/-- Recover counts with the required degrees, column sums and cap.
Their scaled imbalances lie within two grid steps of the starting plan. -/
theorem restore (h : r + s = k) (ht : 0 < t) (hD : 1/2 ≤ D)
    (hp : b + 3 * t ≤ p * t) (hb : d ≤ b) (hd : d ≤ t * D)
    (hf : Feasible r s d (bit U) (bit V) X) :
    ∃ M P : Counts k, Table r s p D (bit U) (bit V) M P ∧
      ∀ i, |scaled M P t i - X i| ≤ 2 * t := by
  let δ := offset (bit U) (bit V)
  have hx (i) := (hf.bound i).trans hd
  obtain ⟨z, hz, hgrid⟩ := round_shift ht hD hx hf.balance
    (offset_bound U V) (offset_sum h hf.left hf.right)
  let v : Fin k → ℤ := fun i => (p : ℤ) + z i
  let w : Fin k → ℤ := fun i => (p : ℤ) + 1 - bit U i - bit V i - z i
  have good (i) : 0 ≤ v i ∧ 0 ≤ w i := by
    have shift : |t * ((z i : ℝ) - δ i)| ≤ b + 2 * t := by
      have h1 := (hgrid i).2
      change |t * ((z i : ℝ) - δ i) - X i| ≤ 2 * t at h1
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp h1, abs_le.mp (hf.bound i), hb]
    obtain ⟨h1,h2⟩ := room ht hp (offset_bound U V i) shift
    have h3 : (0 : ℝ) ≤ (p : ℝ) + 1 - bit U i - bit V i - z i := by
      unfold offset at h2
      linarith only [h2]
    unfold v w
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h3⟩
  let M : Counts k := fun i => (w i).toNat
  let P : Counts k := fun i => (v i).toNat
  have cm (i) : (M i : ℤ) = w i := Int.toNat_of_nonneg (good i).2
  have cp (i) : (P i : ℤ) = v i := Int.toNat_of_nonneg (good i).1
  have eq (i) : theta M P i = (z i : ℝ) - δ i := by
    have hm : (M i : ℝ) = (w i : ℝ) := by exact_mod_cast cm i
    have hv : (P i : ℝ) = (v i : ℝ) := by exact_mod_cast cp i
    rw [theta, hm, hv]
    simp only [w, v, δ, offset, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring
  have plus : ∑ i, P i = k * p := by
    have hv : (∑ i, (P i : ℤ)) = (k : ℤ) * p := by
      simp only [cp, v, sum_add_distrib, hz, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, add_zero]
    rw [← Nat.cast_sum] at hv
    exact_mod_cast hv
  have degree (i) : bit U i + bit V i + M i + P i = 2*p + 1 := by
    have h1 := cm i
    have h2 := cp i
    unfold w at h1
    unfold v at h2
    omega
  have minus : ∑ i, M i = k * p := by
    have hsum := sum_congr (s₁ := univ) rfl (fun i _ => degree i)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hf.left, hf.right, plus,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [show k * (2*p + 1) = k*p + k*p + k by ring] at hsum
    omega
  refine ⟨M,P,⟨hf.left,hf.right,minus,plus,degree,?_⟩,?_⟩
  · intro i
    rw [eq]
    exact (hgrid i).1
  · intro i
    rw [scaled,eq]
    exact (hgrid i).2

/-- One step of error in the shift costs at most one step in the score. -/
theorem peak_error {x y : ℝ} (l r : ℕ) (h : |x - y| ≤ 2 * t) :
    peak a b l r x ≤ peak a b l r y + 2 * t := by
  have left : a - (l : ℝ) + y ≤ peak a b l r y :=
    (le_max_left _ _).trans (le_max_left _ _)
  have right : b - (r : ℝ) - y ≤ peak a b l r y := le_max_right _ _
  have middle : 0 ≤ peak a b l r y := (le_max_right _ _).trans (le_max_left _ _)
  exact max_le (max_le (by linarith only [left, abs_le.mp h])
    (by linarith only [middle, abs_le.mp h])) (by linarith only [right, abs_le.mp h])

theorem score_error {Y : Shift k} (L R : Counts k) (h : ∀ i, |Y i - X i| ≤ 2 * t) :
    score a b L R Y ≤ score a b L R X + 2 * k * t := by
  have hs := sum_le_sum (s := univ) fun i _ =>
    peak_error (a := a) (b := b) (L i) (R i) (h i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold score
  linarith only [hs]

theorem zero_price (hp : Range r s a b b) : value r s 0 a b b = 0 := by
  have hc := hp.ratio
  simp only [value, base, drift, A, min_eq_left hp.sorted, Nat.cast_zero, sub_self,
    mul_zero, zero_mul, add_zero, hc, neg_zero, max_self]

/-- If the scaled cap exceeds b, the disjoint branch has value zero.
Thus the same branch minimum is a lower bound for every integer table. -/
theorem grid_lower (h : r + s = k) (ht : 0 < t) (hp : Range r s a b (min b (t * D)))
    (best : ∀ i ≤ r, value r s e a b (min b (t * D)) ≤ value r s i a b (min b (t * D)))
    (tab : Table r s p D L R M P) :
    value r s e a b (min b (t * D)) ≤ score a b L R (scaled M P t) := by
  rcases le_total b (t * D) with hcap | hcap
  · have hbest := best 0 (Nat.zero_le _)
    rw [min_eq_left hcap] at hp hbest ⊢
    rw [zero_price hp] at hbest
    exact hbest.trans (sum_nonneg fun _ _ => (le_max_right _ _).trans (le_max_left _ _))
  · have hf := scaled_valid ht tab
    rw [min_eq_right hcap] at hp best ⊢
    obtain ⟨i,hi,hl⟩ := lower h hp hf
    exact (best i hi).trans hl

/-- Each branch has a rounded integer table within 2kt of its relaxed
price, using each endpoint at most once in each slot. -/
theorem grid_upper (h : r + s = k) (ht : 0 < t) (hD : 1/2 ≤ D)
    (hp : Range r s a b (min b (t * D))) (hroom : b + 3 * t ≤ p * t) (he : e ≤ r) :
    ∃ U V : Marks k, ∃ M P : Counts k,
      (U ∩ V).card = e ∧ Table r s p D (bit U) (bit V) M P ∧
      score a b (bit U) (bit V) (scaled M P t) ≤
        value r s e a b (min b (t * D)) + 2 * k * t := by
  obtain ⟨U,V,X,hi,hf,hev⟩ := upper h hp he
  obtain ⟨M,P,tab,hclose⟩ := restore h ht hD hroom (min_le_left _ _) (min_le_right _ _) hf
  refine ⟨U,V,M,P,hi,tab,?_⟩
  rw [← hev]
  exact score_error _ _ hclose

/-- A single finite statement for every width. For t = g / log p the
gap in the unscaled sum of log tests is at most 2kg. -/
theorem integer_bounds (h : r + s = k) (ht : 0 < t) (hD : 1/2 ≤ D)
    (hp : Range r s a b (min b (t * D))) (hroom : b + 3 * t ≤ p * t) :
    ∃ e ≤ r, (∀ i ≤ r, value r s e a b (min b (t * D)) ≤ value r s i a b (min b (t * D))) ∧
      (∀ L R M P : Counts k, Table r s p D L R M P →
        value r s e a b (min b (t * D)) ≤ score a b L R (scaled M P t)) ∧
      ∃ U V : Marks k, ∃ M P : Counts k,
        (U ∩ V).card = e ∧ Table r s p D (bit U) (bit V) M P ∧
        score a b (bit U) (bit V) (scaled M P t) ≤
          value r s e a b (min b (t * D)) + 2 * k * t := by
  obtain ⟨e,he,best,_,_⟩ := exact_minimum h hp
  exact ⟨e,he,best,fun _ _ _ _ tab => grid_lower h ht hp best tab,
    grid_upper h ht hD hp hroom he⟩

/-! ## Caps below half a copy -/

/-- A cap below 1/2 forces equal frequent counts and exactly one
endpoint in every slot. -/
theorem parity (h : r + s = k) (hD : D < 1/2) (tab : Table r s p D L R M P)
    (i : Fin k) : L i + R i = 1 ∧ M i = p ∧ P i = p := by
  have eq (j) : M j = P j := by
    have hc := (tab.cap j).trans_lt hD
    rw [theta, abs_lt] at hc
    have h1 : (M j : ℝ) < P j + 1 := by linarith only [hc.1]
    have h2 : (P j : ℝ) < M j + 1 := by linarith only [hc.2]
    have hu : M j < P j + 1 := by exact_mod_cast h1
    have hv : P j < M j + 1 := by exact_mod_cast h2
    omega
  have atLeast (j) : 1 ≤ L j + R j := by
    have hm := eq j
    have ht := tab.degree j
    omega
  have atMost : L i + R i ≤ 1 := by
    by_contra hgt
    have sum : (∑ _ : Fin k, 1) < ∑ j, (L j + R j) :=
      sum_lt_sum (fun j _ => atLeast j) ⟨i, mem_univ i, lt_of_not_ge hgt⟩
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      sum_add_distrib, tab.left, tab.right, h] at sum
    exact lt_irrefl _ sum
  have hpair := eq i
  have hrow := tab.degree i
  have hlow := atLeast i
  omega

theorem small_price (h : r + s = k) (hp : Range r s a b d)
    (hD : D < 1/2) (tab : Table r s p D L R M P) :
    score a b L R (scaled M P t) = 2 * r * b := by
  have h0 : 0 ≤ b := hp.nonneg.trans hp.sorted
  have each (i) : peak a b (L i) (R i) (scaled M P t i) = b * L i + a * R i := by
    obtain ⟨hcount, hM, hP⟩ := parity h hD tab i
    have zero : scaled M P t i = 0 := by simp [scaled, theta, hM, hP]
    rcases show (L i = 1 ∧ R i = 0) ∨ (L i = 0 ∧ R i = 1) by omega with h1 | h1
    · simp only [peak, zero, h1.1, h1.2, Nat.cast_zero, Nat.cast_one, sub_zero,
        mul_one, mul_zero, add_zero]
      rw [max_eq_right (by linarith only [h0, hp.unit] : a - 1 ≤ 0), max_eq_right h0]
    · simp only [peak, zero, h1.1, h1.2, Nat.cast_zero, Nat.cast_one, sub_zero,
        mul_one, mul_zero, add_zero, zero_add]
      rw [max_eq_left hp.nonneg, max_eq_left (by linarith only [hp.nonneg, hp.unit] : b - 1 ≤ a)]
  rw [score, sum_congr rfl (fun i _ => each i), sum_add_distrib, ← mul_sum, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum, tab.left, tab.right]
  linarith only [hp.ratio]

/-- A disjoint endpoint placement works even at zero cap. -/
theorem disjoint_table (h : r + s = k) (hD : 0 ≤ D) (p : ℕ) :
    ∃ L R M P : Counts k, Table r s p D L R M P := by
  have hr : r ≤ (univ : Marks k).card := by rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hr
  have hv : (univ \ U).card = s := by
    rw [card_sdiff hu, card_univ, Fintype.card_fin]
    omega
  have ht : (∑ _ : Fin k, p) = k * p := by simp
  refine ⟨bit U,bit (univ \ U),fun _ => p,fun _ => p,
    (sum_bit _).trans hc, (sum_bit _).trans hv, ht, ht, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ U <;> simp [bit, hi] <;> omega
  · intro i
    simpa [theta] using hD

/-! ## The global extremal example for widths congruent to 24 modulo 72 -/

/-- At d = 5/8 the high-budget formula has a bend at 2 r z,
where z = 3/8 - a. This explicit integer is always allowed. -/
theorem high_budget (hp : Range r s a b (5/8)) :
    ∃ i ≤ r, value r s i a b (5/8) ≤
      2 * r * (3/8-a) * (5/8+a) + (3/8-a) - 2 * (3/8-a)^2 := by
  let z := (3:ℝ)/8 - a
  have hz : 0 ≤ z := by unfold z; linarith only [hp.unit, hp.large]
  have hu : z < 1/2 := by unfold z; linarith only [hp.nonneg]
  have hA : A a (5/8) = a := min_eq_left (by linarith only [hp.unit, hp.large])
  have hB : B b (5/8) = b - 1/2 := min_eq_left (by linarith only [hp.unit,hp.nonneg])
  have hu' : uLevel r s a (5/8) = r*z := by
    rw [uLevel, hA, ← hp.ratio, ← mul_sub]
    congr 1
    unfold z
    linarith only [hp.unit]
  have hv' : vLevel a b (5/8) = 1/2 := by
    rw [vLevel,hA,hB]
    linarith only [hp.unit]
  have hz' : zLevel a b (5/8) = z := by
    rw [zLevel,hB]
    unfold z
    linarith only [hp.unit]
  let i := ⌊2 * ((r : ℝ) + 1) * z⌋₊
  have hlow : (i : ℝ) ≤ 2 * ((r : ℝ) + 1) * z := Nat.floor_le (by positivity)
  have hhigh : 2 * ((r : ℝ) + 1) * z < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hir : i ≤ r := by
    have hmul := mul_lt_mul_of_pos_left hu (by positivity : 0 < 2*((r : ℝ)+1))
    rw [show 2*((r : ℝ)+1) * (1/2) = (r : ℝ) + 1 by ring] at hmul
    exact Nat.lt_succ_iff.mp (by exact_mod_cast (hlow.trans_lt hmul))
  refine ⟨i,hir,?_⟩
  have h1 : b - 5/8 = z := by unfold z; linarith only [hp.unit]
  have h2 : 5/8 + a = 1 - z := by unfold z; ring
  rw [lines hp,hu',hv',hz',h1,h2,lineCost, ← max_add_add_left]
  change _ ≤ 2 * r * z * (1 - z) + z - 2 * z^2
  exact max_le (by linarith only [mul_le_mul_of_nonneg_right hhigh.le hz])
    (by linarith only [mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr hu.le)])

/-- Completing the cubic about its stationary point, using the fact
that any distinct point to its left differs by at least one grid step. -/
theorem cubic_bound {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x)
    (hg : 5/24 ≤ x ∨ n * (x - 5/24) ≤ -1) :
    2 * (n*x) * (3/8-x) * (5/8+x) + (3/8-x) - 2 * (3/8-x)^2 ≤ n * (25/432) + 1/9 := by
  let y := x - 5/24
  have hpos : 0 ≤ n*y^2 := mul_nonneg hn (sq_nonneg _)
  have h1 : 0 ≤ n*y^2 + y := by
    rcases hg with h | h
    · exact add_nonneg hpos (sub_nonneg.mpr h)
    · have h2 : n*y + 1 ≤ 0 := by unfold y; linarith only [h]
      have h3 : y ≤ 0 := by
        by_contra! bad
        linarith only [h2, mul_nonneg hn bad.le]
      linarith only [mul_nonneg_of_nonpos_of_nonpos h2 h3]
  have h2 := mul_nonneg hpos hx
  unfold y at h1 h2 hpos
  linarith only [h1,h2,hpos,sq_nonneg (x-5/24)]

/-- For widths 24 modulo 72, no choice of endpoint multiplicities
has a larger minimum than the example. The cap is clipped at b. -/
theorem upper_residue {m : ℕ} (h : r + s = 24 + 72*m)
    (hp : Range r s a b (min b (5/8))) :
    ∃ i ≤ r, value r s i a b (min b (5/8)) ≤
      ((24 + 72*m : ℕ) : ℝ) * (25/432) + 1/9 := by
  rcases le_total b (5/8) with hb | hb
  · rw [min_eq_left hb] at hp ⊢
    exact ⟨0,Nat.zero_le _,by rw [zero_price hp]; positivity⟩
  rw [min_eq_right hb] at hp ⊢
  obtain ⟨i,hi,hu⟩ := high_budget hp
  let n := ((24 + 72*m : ℕ) : ℝ)
  have hn : 0 ≤ n := by unfold n; positivity
  have he : n = r + (s : ℝ) := by unfold n; exact_mod_cast h.symm
  have hr : n * a = r := by
    rw [he]
    linarith only [hp.ratio, congrArg (fun z : ℝ => (r : ℝ) * z) hp.unit]
  have basepoint : n * (5/24) = 5 + 15 * (m : ℝ) := by unfold n; push_cast; ring
  have gap : 5/24 ≤ a ∨ n * (a - 5/24) ≤ -1 := by
    rcases le_or_gt (5/24) a with h1 | h1
    · exact Or.inl h1
    have hpos : 0 < n := by unfold n; positivity
    have h2 : (r : ℝ) < 5 + 15 * (m : ℝ) := by
      rw [← hr, ← basepoint]
      exact mul_lt_mul_of_pos_left h1 hpos
    have less : r < 5 + 15*m := by exact_mod_cast h2
    have step : (r : ℝ) + 1 ≤ 5 + 15 * (m : ℝ) := by
      exact_mod_cast (show r + 1 ≤ 5 + 15*m by omega)
    exact Or.inr (by rw [mul_sub,hr,basepoint]; linarith only [step])
  have hc := cubic_bound hn hp.nonneg gap
  rw [hr] at hc
  exact ⟨i,hi,hu.trans hc⟩

/-! ## Uniform transition near the quarter budget

The statements below use the largest value of the three quadratics
over the allowed grid. We first treat widths k ≥ 9 and the nontrivial
side of the threshold. The smaller widths use rational endpoint tests.
-/

section Transition

def excessScale (u δ : ℝ) : ℝ := δ^2 + u*δ

/-- The first two quadratics are controlled by the same parabola. -/
theorem first_pair (x : ℝ) (h0 : 0 ≤ d) (hd : d ≤ 1/4) :
    max (leftCurve x d) (middleCurve x d) ≤ middleTop d := by
  apply max_le
  · unfold leftCurve middleTop
    linarith only [sq_nonneg (x - (2 - 3*d)/6), mul_nonneg h0
      (by linarith only [hd] : 0 ≤ 1 - 2*d)]
  · unfold middleCurve middleTop
    linarith only [sq_nonneg (x - (2+d)/6)]

theorem deficit_square (x d : ℝ) :
    rightCurve x d = 1/4 + (1/4-d)^2 / 2 - 2 * (x - (3/8 + d/2))^2 := by
  rw [rightCurve]; ring

/-- The estimate applies to any proportion whose third quadratic lies
below the critical level at q. Here u is the grid spacing, and η is
the correction to the critical level at odd widths. -/
theorem window_upper {u η q x : ℝ} (hu : 0 ≤ u) (hn : u ≤ 1/9)
    (he : η ≤ u^2 / 4) (hq : 1/4-u ≤ q) (hq' : q ≤ 1/4)
    (h0 : 0 ≤ d) (hd : d ≤ q) (hc : rightCurve x q ≤ 1/4 - η) :
    envelope x d - (1/4 - η) ≤ 5 * excessScale u (q - d) := by
  have gap : middleTop q - (1/4-η) + (2/3-5*u)^2/20 ≤ 0 := by
    have bound : middleTop q ≤ middleTop (1/4-u) := by
      unfold middleTop
      have h1 : 0 ≤ q - (1/4-u) := sub_nonneg.mpr hq
      have h2 : 0 ≤ 8 - (q + (1/4-u)) := by linarith only [hq',hu]
      linarith only [mul_nonneg h1 h2]
    unfold middleTop at bound ⊢
    linarith only [bound, he, hn, mul_le_mul_of_nonneg_right hn hu]
  have upper : max (leftCurve x d) (middleCurve x d) ≤
      5 * excessScale u (q - d) + (1/4 - η) := by
    have hstep : middleTop d ≤ middleTop q + 2*(q-d)/3 := by
      unfold middleTop
      linarith only [mul_le_mul_of_nonneg_left hd h0, mul_le_mul_of_nonneg_right hd (h0.trans hd)]
    apply (first_pair x h0 (hd.trans hq')).trans
    unfold excessScale
    linarith only [gap,hstep,sq_nonneg (10*(q-d)-(2/3-5*u))]
  rw [sub_le_iff_le_add]
  refine max_le upper ?_
  let y := 1/2-x
  have right (w : ℝ) : rightCurve x w = 1/4 - 2*y^2 + 2*(1/4-w)*y := by
    unfold rightCurve y
    ring
  have hn' := sub_nonneg.mpr hd
  rw [right] at hc ⊢
  clear_value y
  unfold excessScale
  by_cases h : y ≤ 2*u
  · linarith only [hc, mul_le_mul_of_nonneg_left h hn', sq_nonneg (q-d), mul_nonneg hu hn']
  have hy : 2*u ≤ y := le_of_not_ge h
  have hpos : 0 ≤ y := by linarith only [hu,hy]
  have h1 := mul_le_mul_of_nonneg_right hy hpos
  have h2 := mul_le_mul_of_nonneg_right hq hpos
  have h3 := mul_le_mul_of_nonneg_left hy hu
  linarith only [he,h1,h2,h3,sq_nonneg y,sq_nonneg (y-2*(q-d)),sq_nonneg (q-d),
    mul_nonneg hu hn']

/-- The linear witness and a nearest point to the continuous vertex
together give the sharp lower constant. -/
theorem window_lower {u η q W x y : ℝ} (hu : 0 ≤ u) (hd : d ≤ q)
    (hur : u ≤ 2*(1/2-x)) (hc : rightCurve x q = 1/4-η)
    (hshape : (q = 1/4 - u ∧ η = 0) ∨ (q = 1/4 - u/4 ∧ η = u^2/4))
    (hy : |y - (3/8+d/2)| ≤ u/2) (hx : rightCurve x d ≤ W) (hw : rightCurve y d ≤ W) :
    4/11 * excessScale u (q-d) ≤ W - (1/4-η) := by
  have hstep := sub_nonneg.mpr hd
  have linear : u * (q-d) ≤ W - (1/4-η) := by
    unfold rightCurve at hc hx
    linarith only [hc,hx,mul_le_mul_of_nonneg_right hur hstep]
  unfold excessScale
  by_cases ht : q-d ≤ 7*u/4
  · linarith only [linear,mul_le_mul_of_nonneg_right ht hstep]
  have square : (y - (3/8+d/2))^2 ≤ u^2/4 := by
    obtain ⟨lo,hi⟩ := abs_le.mp hy
    linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  rw [deficit_square] at hw
  have quad : (q-d+u/4)^2 / 2 - u^2/4 ≤ W - (1/4-η) := by
    rcases hshape with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1] at hd ⊢
      rw [h2]
      linarith only [square,hw,sq_nonneg u,mul_nonneg hu (sub_nonneg.mpr hd)]
    · rw [h1,h2]
      linarith only [square,hw]
  have h1 : 0 ≤ 4*(q-d) - 7*u := by linarith only [lt_of_not_ge ht]
  have h2 : 0 ≤ 12*(q-d) + 11*u := by positivity
  linarith only [quad,mul_nonneg h1 h2]

/-- Upper and lower bounds on the grid maximum. The witness x is the
largest allowed proportion strictly below 1/2. -/
theorem width_window {q η W : ℝ} (hk : 9 ≤ k)
    (h0 : 0 ≤ d) (hd : d ≤ q)
    (hmax : ∀ i : ℕ, 1 ≤ i → i+i ≤ k → envelope ((i : ℝ) / k) d ≤ W)
    (hw : ∃ i : ℕ, 1 ≤ i ∧ i+i ≤ k ∧ W = envelope ((i : ℝ) / k) d)
    (hshape : (k % 2 = 0 ∧ q = 1/4 - 1/(k:ℝ) ∧ η = 0) ∨
      (k % 2 = 1 ∧ q = 1/4 - (1/(k:ℝ))/4 ∧ η = (1/(k:ℝ))^2/4)) :
    4/11 * excessScale (1/k) (q-d) ≤ W - (1/4-η) ∧
      W - (1/4-η) ≤ 5 * excessScale (1/k) (q-d) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let u := 1/(k:ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have small : u ≤ 1/9 := by
    unfold u
    rw [div_le_iff₀ hk']
    linarith only [show (9:ℝ) ≤ k by exact_mod_cast hk]
  have hq : 1/4-u ≤ q ∧ q ≤ 1/4 ∧ η ≤ u^2/4 := by
    unfold u at *
    rcases hshape with ⟨_,hq,he⟩ | ⟨_,hq,he⟩
    · rw [hq,he]
      exact ⟨le_rfl, sub_le_self _ hu, by positivity⟩
    · rw [hq,he]
      exact ⟨by linarith only [hu], by linarith only [hu], le_rfl⟩
  have grid (i : ℕ) : ((k : ℝ) - 2*i)*u = 2*(1/2 - (i:ℝ)/(k:ℝ)) := by
    unfold u
    rw [div_eq_mul_inv 1 (k:ℝ), div_eq_mul_inv (i:ℝ) (k:ℝ)]
    have h := mul_inv_cancel₀ hk'.ne'
    linarith only [h]
  have ygrid (i : ℕ) (hi : i+i ≤ k) : rightCurve ((i : ℝ) / k) q ≤ 1/4 - η := by
    let y := 1/2 - (i:ℝ)/(k:ℝ)
    have g : ((k : ℝ) - 2*i)*u = 2*y := grid i
    have row : rightCurve ((i : ℝ) / k) q = 1/4 - 2*y^2 + 2*(1/4-q)*y := by
      unfold rightCurve y
      ring
    rw [row]
    clear_value y
    rcases hshape with ⟨hev,hq',he⟩ | ⟨hodd,hq',he⟩
    · change q = 1/4-u at hq'
      rw [hq',he]
      by_cases h : k = i+i
      · have zero : (k:ℝ) - 2*i = 0 := sub_eq_zero.mpr
          (by exact_mod_cast (show k = 2*i by omega))
        rw [zero,zero_mul] at g
        rw [show y = 0 by linarith only [g]]
        norm_num
      have h2 : 2 ≤ (k:ℝ) - 2*i := by
        rw [le_sub_iff_add_le]; exact_mod_cast (show 2 + 2*i ≤ k by omega)
      have hy : u ≤ y := by linarith only [g,mul_le_mul_of_nonneg_right h2 hu]
      linarith only [mul_le_mul_of_nonneg_right hy (hu.trans hy)]
    · change q = 1/4-u/4 at hq'
      change η = u^2/4 at he
      rw [hq',he]
      have h1 : 1 ≤ (k:ℝ) - 2*i := by
        rw [le_sub_iff_add_le]; exact_mod_cast (show 1 + 2*i ≤ k by omega)
      have hy : u/2 ≤ y := by linarith only [g,mul_le_mul_of_nonneg_right h1 hu]
      have nz : 0 ≤ 2*y + u/2 := by linarith only [hy,hu]
      linarith only [mul_nonneg (sub_nonneg.mpr hy) nz]
  constructor
  · let j := (k-1)/2
    have hpos : 1 ≤ j := by unfold j; omega
    have hj : j+j ≤ k := by unfold j; omega
    have point : u ≤ 2*(1/2-(j:ℝ)/(k:ℝ)) ∧ rightCurve ((j : ℝ) / k) q = 1/4-η := by
      have g := grid j
      rcases hshape with ⟨hev,hq',he⟩ | ⟨hodd,hq',he⟩
      · have h2 : (k:ℝ) - 2*j = 2 := by
          rw [sub_eq_iff_eq_add]; exact_mod_cast (show k = 2 + 2*j by unfold j; omega)
        rw [h2] at g
        have p : (j:ℝ)/(k:ℝ) = 1/2-u := by linarith only [g]
        change q = 1/4-u at hq'
        exact ⟨by linarith only [g,hu], by rw [rightCurve,hq',he,p]; ring⟩
      · have h1 : (k:ℝ) - 2*j = 1 := by
          rw [sub_eq_iff_eq_add]; exact_mod_cast (show k = 1 + 2*j by unfold j; omega)
        rw [h1] at g
        have p : (j:ℝ)/(k:ℝ) = 1/2-u/2 := by linarith only [g]
        change q = 1/4-u/4 at hq'
        change η = u^2/4 at he
        exact ⟨by linarith only [g], by rw [rightCurve,hq',he,p]; ring⟩
    obtain ⟨i,hi,hi',close⟩ := nearest (by omega : 2 ≤ k) (x := 3/8 + d/2)
      (by linarith only [h0]) (by linarith only [hd,hq.2.1])
    have near : |((i : ℝ) / k) - (3/8+d/2)| ≤ u/2 := by
      have scale : (k : ℝ) * (((i : ℝ) / k) - (3/8+d/2)) =
          (i : ℝ) - k*(3/8+d/2) := by rw [mul_sub, mul_div_cancel₀ _ hk'.ne']
      apply (mul_le_mul_left hk').mp
      have trans : (k : ℝ) * |((i : ℝ) / k) - (3/8+d/2)| =
          |(i : ℝ) - k*(3/8+d/2)| := by rw [← scale, abs_mul, abs_of_pos hk']
      rw [trans]
      have one : (k : ℝ) * u = 1 := mul_div_cancel₀ _ hk'.ne'
      linarith only [close, one]
    have hr (n : ℕ) (hn : 1 ≤ n) (hn' : n+n ≤ k) : rightCurve ((n : ℝ) / k) d ≤ W :=
      (le_max_right _ _).trans (hmax n hn hn')
    refine window_lower hu hd point.1 point.2 ?_ near (hr j hpos hj) (hr i hi hi')
    rcases hshape with ⟨_,h1,h2⟩ | ⟨_,h1,h2⟩
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h1,h2⟩
  · obtain ⟨i,_,hi,hW⟩ := hw
    rw [hW]
    exact window_upper hu small hq.2.2 hq.1 hq.2.1 h0 hd (ygrid i hi)

end Transition

def threshold (k : ℕ) : ℝ :=
  if k = 2 then 0 else if k = 4 then 1/12 else if k = 6 then 1/8
  else if k % 2 = 0 then 1/4 - 1/(k:ℝ) else 1/4 - (1/(k:ℝ))/4

def correction (k : ℕ) : ℝ :=
  if k % 2 = 0 then 0 else (1/(k:ℝ))^2/4

def goal (k : ℕ) : ℝ := 1/4 - correction k

theorem goal_eq (hk : 0 < k) : goal k = ((k*k/4 : ℕ) : ℝ) / (k : ℝ)^2 := by
  have hk' : (0 : ℝ) < k := by positivity
  have h : 4 * (k*k/4) + k%2 = k*k := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have ha : k*k = 4 * (k/2 * (k/2)) := by
        calc
          _ = (2*(k/2)) * (2*(k/2)) := by congr 1 <;> omega
          _ = _ := by ring
      rw [ha,h,Nat.mul_div_cancel_left _ (by decide : 0 < 4),add_zero]
    · have ha : k*k = 4 * (k/2 * (k/2 + 1)) + 1 := by
        calc
          _ = (2*(k/2)+1)*(2*(k/2)+1) := by congr 1 <;> omega
          _ = _ := by ring
      omega
  have hc : 4 * ((k*k/4 : ℕ) : ℝ) + ((k%2 : ℕ) : ℝ) = (k:ℝ)*k := by
    exact_mod_cast h
  rw [goal, correction, eq_div_iff (by positivity)]
  rcases Nat.mod_two_eq_zero_or_one k with he | he
  · rw [if_pos he]
    rw [he, Nat.cast_zero] at hc
    linarith only [hc]
  · rw [if_neg (by omega : k%2 ≠ 0)]
    rw [he, Nat.cast_one] at hc
    have id : (1/(k:ℝ))^2 * (k:ℝ)^2 = 1 := by
      rw [← mul_pow, div_mul_cancel₀ _ hk'.ne', one_pow]
    linarith only [hc,id]

/-- An affine upper bound on the envelope need only be tested at
the two ends of the normalized budget interval. -/
theorem chord {q x H C : ℝ} (h0 : 0 ≤ d) (hd : d ≤ q)
    (hl : envelope x 0 ≤ H + C*q) (hr : envelope x q ≤ H) :
    envelope x d ≤ H + C*(q-d) := by
  by_cases h : q = 0
  · rw [show d = 0 by linarith, h, sub_self, mul_zero, add_zero]
    rwa [h] at hr
  have hp := lt_of_le_of_ne (h0.trans hd) (Ne.symm h)
  simp only [envelope, max_le_iff] at hl hr
  have col (f : ℝ → ℝ) (h1 : f 0 ≤ H + C*q) (h2 : f q ≤ H)
      (he : q * f d = (q-d)*f 0 + d*f q) :
      f d ≤ H + C*(q-d) := by
    apply (mul_le_mul_left hp).mp
    linarith only [he,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hd),
      mul_le_mul_of_nonneg_left h2 h0]
  exact max_le (max_le (col (leftCurve x) hl.1.1 hr.1.1 (by unfold leftCurve; ring))
    (col (middleCurve x) hl.1.2 hr.1.2 (by unfold middleCurve; ring)))
    (col (rightCurve x) hl.2 hr.2 (by unfold rightCurve; ring))

/-- Direct checks of the seven smaller widths require only rational
endpoint values. In the lower test i is a witnessing count. -/
theorem small_data (hk : 2 ≤ k) (hs : k ≤ 8) :
    threshold k ≤ 7*(1/(k:ℝ))/4 ∧
    (∀ i : ℕ, 1 ≤ i → i+i ≤ k →
      envelope ((i:ℝ)/k) 0 ≤ goal k + 5*(1/(k:ℝ))*threshold k ∧
      envelope ((i:ℝ)/k) (threshold k) ≤ goal k) ∧
    ∃ i : ℕ, 1 ≤ i ∧ i+i ≤ k ∧
      ((middleCurve ((i:ℝ)/k) (threshold k) = goal k ∧ 1/(k:ℝ) ≤ 1-(i:ℝ)/k) ∨
       (rightCurve ((i:ℝ)/k) (threshold k) = goal k ∧ 1/(k:ℝ) ≤ 1-2*((i:ℝ)/k))) := by
  refine ⟨?_,?_,?_⟩
  · interval_cases k <;> norm_num [threshold]
  · intro i hi hi'
    have h : i ≤ k/2 := by omega
    interval_cases k <;> norm_num at h <;> interval_cases i <;>
      norm_num [envelope, leftCurve, middleCurve, rightCurve, goal,
        correction, threshold, max_le_iff]
  · interval_cases k
    · use 1; norm_num [middleCurve, rightCurve, threshold, goal, correction]
    · use 1; norm_num [middleCurve, rightCurve, threshold, goal, correction]
    · use 1; norm_num [middleCurve, rightCurve, threshold, goal, correction]
    · use 2; norm_num [middleCurve, rightCurve, threshold, goal, correction]
    · use 2; norm_num [middleCurve, rightCurve, threshold, goal, correction]
    · use 3; norm_num [middleCurve, rightCurve, threshold, goal, correction]
    · use 3; norm_num [middleCurve, rightCurve, threshold, goal, correction]

/-- Sharp uniform constants on the side where the reduced budget
causes an excess. W is the largest of the quadratic values on the grid. -/
theorem transition {W : ℝ} (hk : 2 ≤ k) (h0 : 0 ≤ d) (hd : d ≤ threshold k)
    (hmax : ∀ i : ℕ, 1 ≤ i → i+i ≤ k → envelope ((i:ℝ)/k) d ≤ W)
    (hw : ∃ i : ℕ, 1 ≤ i ∧ i+i ≤ k ∧ W = envelope ((i:ℝ)/k) d) :
    4/11 * excessScale (1/k) (threshold k-d) ≤ W - goal k ∧
      W - goal k ≤ 5 * excessScale (1/k) (threshold k-d) := by
  by_cases hs : k ≤ 8
  · obtain ⟨ht,upper,⟨i,hi,hi',test⟩⟩ := small_data hk hs
    have hstep := sub_nonneg.mpr hd
    have hlinear : (1/(k:ℝ))*(threshold k-d) ≤ W - goal k := by
      have h := hmax i hi hi'
      simp only [envelope,max_le_iff] at h
      rcases test with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · unfold middleCurve at h1 h
        linarith only [h1,h.1.2,mul_le_mul_of_nonneg_right h2 hstep]
      · unfold rightCurve at h1 h
        linarith only [h1,h.2,mul_le_mul_of_nonneg_right h2 hstep]
    unfold excessScale
    constructor
    · linarith only [hlinear,mul_le_mul_of_nonneg_right
        (show threshold k-d ≤ 7*(1/(k:ℝ))/4 by linarith only [ht,h0]) hstep]
    · obtain ⟨j,hj,hj',he⟩ := hw
      obtain ⟨l,r⟩ := upper j hj hj'
      linarith only [he,chord h0 hd l r,sq_nonneg (threshold k-d)]
  apply width_window (k := k) (η := correction k) (by omega) h0 hd hmax hw
  simp only [threshold, correction, if_neg (by omega : k ≠ 2), if_neg (by omega : k ≠ 4),
    if_neg (by omega : k ≠ 6)]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-- At width 17 the lower constant 4/11 is attained strictly below
the threshold. -/
theorem lower_witness :
    let d := (9:ℝ)/68
    let W := goal 17 + 4/11 * excessScale (1/17) (threshold 17-d)
    d < threshold 17 ∧ W = envelope (8/17) d ∧
      ∀ i : ℕ, 1 ≤ i → i+i ≤ 17 → envelope ((i:ℝ)/17) d ≤ W := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · norm_num [threshold]
  · norm_num [goal, correction, threshold, excessScale, envelope, leftCurve,
      middleCurve, rightCurve, max_def]
  · intro i hi hi'
    have h : i ≤ 8 := by omega
    interval_cases i <;>
      norm_num [goal, correction, threshold, excessScale, envelope, leftCurve,
        middleCurve, rightCurve, max_le_iff]

/-- For every C below 5 there is a budget at width 8 where even
a single allowed proportion violates the upper bound with C. -/
theorem upper_witness (C : ℝ) (hc : C < 5) :
    ∃ d : ℝ, 0 ≤ d ∧ d < threshold 8 ∧
      C * excessScale (1/8) (threshold 8-d) < envelope (3/8) d - goal 8 := by
  have hq : threshold 8 = 1/8 := by norm_num [threshold]
  have hg : goal 8 = 1/4 := by norm_num [goal, correction]
  rw [hq,hg]
  by_cases h : C ≤ 0
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    have hl : C * excessScale (1/8) (1/8-0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (by unfold excessScale; norm_num)
    apply lt_of_le_of_lt hl
    norm_num [envelope, leftCurve, middleCurve, rightCurve, max_def]
  let δ := (5-C)/80
  have hδ : 0 < δ := by unfold δ; linarith only [hc]
  have hq' : 0 ≤ 1/8-δ := by unfold δ; linarith only [lt_of_not_ge h]
  refine ⟨1/8-δ,hq',sub_lt_self _ hδ,?_⟩
  have step : C*δ < 5*δ := mul_lt_mul_of_pos_right hc hδ
  have low : middleCurve (3/8) (1/8-δ) ≤ envelope (3/8) (1/8-δ) :=
    (le_max_right _ _).trans (le_max_left _ _)
  unfold middleCurve at low
  rw [excessScale, sub_sub_cancel]
  have eq : C = 5 - 80*δ := by unfold δ; ring
  linarith only [low, mul_lt_mul_of_pos_right step hδ,
    mul_pos hδ hδ, congrArg (fun z : ℝ => z*δ) eq]

#print axioms parameters
#print axioms sum_bit
#print axioms mark_slots
#print axioms realize_marks
#print axioms sum_rows
#print axioms slot_lower
#print axioms sum_floors
#print axioms sum_preferred
#print axioms branch_lower
#print axioms lower
#print axioms levels
#print axioms left_mass
#print axioms spread
#print axioms adjustments
#print axioms chosen_slot
#print axioms branch_upper
#print axioms upper
#print axioms exact_minimum
#print axioms nonnegative_z
#print axioms quarter
#print axioms lines
#print axioms floor_rule
#print axioms best_overlap
#print axioms full_overlap
#print axioms three_curves
#print axioms normalized
#print axioms rate_upper
#print axioms rate_near
#print axioms location_bounds
#print axioms nearest
#print axioms discrete_rate
#print axioms premium_bounds
#print axioms premium_exact
#print axioms tied_example
#print axioms round_zero
#print axioms contract
#print axioms round_shift
#print axioms scaled_valid
#print axioms offset_sum
#print axioms offset_bound
#print axioms room
#print axioms restore
#print axioms peak_error
#print axioms score_error
#print axioms zero_price
#print axioms grid_lower
#print axioms grid_upper
#print axioms integer_bounds
#print axioms parity
#print axioms small_price
#print axioms disjoint_table
#print axioms high_budget
#print axioms cubic_bound
#print axioms upper_residue
#print axioms first_pair
#print axioms deficit_square
#print axioms window_upper
#print axioms window_lower
#print axioms width_window
#print axioms goal_eq
#print axioms chord
#print axioms small_data
#print axioms transition
#print axioms lower_witness
#print axioms upper_witness

end Overlap
