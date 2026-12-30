import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certifying a polynomial factorization by integer cuts

Start with two slots. One takes x copies from a list of
multiplicities m and the other takes m - x. Later we prove the
corresponding statements for any number of slots. The cost F
is the sum of the log norms, in units chosen by the checker.
An upper bound U for the incumbent is an integer in those units.
Affine lower tests can use a finer integer scale.

The central results are tree_sound, exact_choice and bit_guarantee.
The final section gives table_optimal and table_bits for any number
of slots. They apply to completed trees with valid mathematical
evidence. The result mirror_optimum gives a direct solution for two
reflected sites under an explicit endpoint condition. Reading a file
and finding valid pointwise logarithm bounds are separate tasks.
-/

noncomputable section
open Finset

namespace Prices

abbrev Vec (r : ℕ) := Fin r → ℤ
abbrev Region (r : ℕ) := Vec r → Prop
abbrev Cost (r : ℕ) := Vec r → ℝ

variable {r n : ℕ} {m x y u v a : Vec r} {q U : ℤ} {j : Fin r}
variable {D P : Region r} {F : Cost r}

def dot (a x : Vec r) : ℤ := ∑ i, a i * x i

def step (u v : Vec r) (t : ℤ) : Vec r := fun i => u i + t * v i

def other (m x : Vec r) : Vec r := fun i => m i - x i

def card (x : Vec r) : ℤ := ∑ i, x i

def pairCost (f : Cost r) (m x : Vec r) := f x + f (other m x)

structure Row (r : ℕ) where
  a : Vec r
  b : ℤ

def Holds (A : Row r) (x : Vec r) := dot A.a x ≤ A.b

theorem dot_step (a u v : Vec r) (t : ℤ) :
    dot a (step u v t) = dot a u + t * dot a v := by
  simp only [dot, step, mul_add, sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem dot_other (a m x : Vec r) :
    dot a (other m x) = dot a m - dot a x := by
  simp only [dot, other, mul_sub, sum_sub_distrib]

theorem dot_sub (a b x : Vec r) : dot (a - b) x = dot a x - dot b x := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem dot_neg (a x : Vec r) : dot (-a) x = -(dot a x) := by
  simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]

theorem dot_flip (a x : Vec r) : dot a (-x) = -dot a x := by
  simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib]

theorem step_zero (u v : Vec r) : step u v 0 = u := by
  funext i
  simp [step]

theorem step_negative (u v : Vec r) (t : ℤ) :
    step u v (-t) = step u (-v) t := by
  funext i
  simp [step]

theorem other_other (m x : Vec r) : other m (other m x) = x := by
  funext i
  simp [other]

theorem pair_symmetry (f : Cost r) (m x : Vec r) :
    pairCost f m (other m x) = pairCost f m x := by
  rw [pairCost, pairCost, other_other, add_comm]

/-! ## The cap and the symmetry between the two slots -/

structure Allowed (m : Vec r) (q : ℤ) (x : Vec r) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  upper : ∀ i, x i ≤ m i
  first : card x ≤ q
  second : card (other m x) ≤ q

def Domain (m : Vec r) (q : ℤ) (j : Fin r) (x : Vec r) :=
  Allowed m q x ∧ x j ≤ m j / 2

theorem count_other (m x : Vec r) : card (other m x) = card m - card x := by
  simp only [card, other, sum_sub_distrib]

theorem second_row : card (other m x) ≤ q ↔ -card x ≤ q - card m := by
  rw [count_other]
  omega

theorem swap_slots (hx : Allowed m q x) : Allowed m q (other m x) := by
  refine ⟨fun i => sub_nonneg.mpr (hx.upper i), fun i => sub_le_self _ (hx.nonneg i),
    hx.second, ?_⟩
  rw [other_other]
  exact hx.first

/-- It is safe to search only the half selected by one coordinate,
even if the degree caps leave slack. -/
theorem orient (hx : Allowed m q x) (j : Fin r) :
    Domain m q j x ∨ Domain m q j (other m x) := by
  by_cases h : x j ≤ m j / 2
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨swap_slots hx, by unfold other; omega⟩

theorem anchor_zero (hx : Domain m q j x) (hj : m j = 1) : x j = 0 := by
  have low := hx.1.nonneg j
  have high := hx.2
  omega

theorem saturated (hx : Allowed m q x) (hm : card m = 2*q) : card x = q := by
  have h := hx.second
  rw [count_other] at h
  have := hx.first
  omega

/-- A lower bound on the half domain holds on the original domain. -/
theorem unrestrict {f : Cost r} {B : ℝ}
    (h : ∀ z, Domain m q j z → B ≤ pairCost f m z) (hx : Allowed m q x) :
    B ≤ pairCost f m x := by
  rcases orient hx j with h1 | h2
  · exact h x h1
  · rw [← pair_symmetry]
    exact h _ h2

/-- Fill any number of places between zero and their total capacity. -/
theorem fill (hm : ∀ i, 0 ≤ m i) (I : Finset (Fin r)) {d : ℤ}
    (hd : 0 ≤ d) (hs : d ≤ ∑ i ∈ I, m i) :
    ∃ x : Vec r, (∑ i ∈ I, x i) = d ∧ ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ m i := by
  induction I using Finset.induction_on generalizing d with
  | empty =>
    rw [sum_empty] at hs
    exact ⟨0, by simp [show d = 0 by omega]⟩
  | @insert i I hi ih =>
    rw [sum_insert hi] at hs
    have h1 := hm i
    have h2 : 0 ≤ ∑ j ∈ I, m j := sum_nonneg fun _ _ => hm _
    let t := min d (m i)
    have h3 : 0 ≤ t ∧ t ≤ d ∧ t ≤ m i := ⟨le_min hd h1, min_le_left _ _, min_le_right _ _⟩
    obtain ⟨v,hv,hbound⟩ := ih (d := d - t) (by omega) (by unfold t; omega)
    let w : Vec r := fun j => if j = i then t else v j
    have keep (j) (hj : j ∈ I) : w j = v j :=
      if_neg (by rintro rfl; exact hi hj)
    refine ⟨w, ?_, ?_⟩
    · rw [sum_insert hi, sum_congr rfl keep, hv, show w i = t from if_pos rfl]
      omega
    · intro j hj
      rcases mem_insert.mp hj with h | h
      · rw [h, show w i = t from if_pos rfl]
        exact ⟨h3.1,h3.2.2⟩
      · rw [keep j h]
        exact hbound j h

theorem capacity (hm : ∀ i, 0 ≤ m i) (hq : 0 ≤ q) (j : Fin r) :
    (∃ x, Domain m q j x) ↔ card m ≤ 2*q := by
  constructor
  · rintro ⟨x,hx⟩
    have h1 := hx.1.first
    have h2 := hx.1.second
    rw [count_other] at h2
    omega
  · intro h
    have h0 : 0 ≤ card m := sum_nonneg fun _ _ => hm _
    obtain ⟨x,hx,hbound⟩ := fill hm univ (le_min hq h0) (min_le_right q (card m))
    have ht : card x = min q (card m) := hx
    have ha : Allowed m q x := by
      refine ⟨fun i => (hbound i (mem_univ _)).1,fun i => (hbound i (mem_univ _)).2,
        by omega,?_⟩
      rw [count_other]
      omega
    rcases orient ha j with hu | hv
    · exact ⟨x,hu⟩
    · exact ⟨_,hv⟩

/-- A valid plan also proves nonemptiness of the finite optimization
problem, so a numerical lower bound always applies to a minimizer. -/
theorem minimum_exists (F : Cost r) (hu : Allowed m q u) :
    ∃ x, Allowed m q x ∧ ∀ y, Allowed m q y → F x ≤ F y := by
  classical
  let Labels := ∀ i, Fin ((m i).toNat + 1)
  let decode : Labels → Vec r := fun z i => ((z i).val : ℤ)
  have code (x : Vec r) (hx : Allowed m q x) : ∃ z, decode z = x := by
    let label (i) : Fin ((m i).toNat + 1) :=
      ⟨(x i).toNat, by have := hx.upper i; omega⟩
    exact ⟨label,funext fun i => Int.toNat_of_nonneg (hx.nonneg i)⟩
  let choices := univ.filter fun t : Labels => Allowed m q (decode t)
  obtain ⟨z,hz⟩ := code _ hu
  have nonempty : choices.Nonempty :=
    ⟨z,mem_filter.mpr ⟨mem_univ _,by rwa [hz]⟩⟩
  obtain ⟨t,ht,best⟩ := exists_min_image choices (fun v => F (decode v)) nonempty
  refine ⟨decode t,(mem_filter.mp ht).2,?_⟩
  intro y hy
  obtain ⟨w,rfl⟩ := code _ hy
  exact best w (mem_filter.mpr ⟨mem_univ _,hy⟩)

/-! ## Cost cuts and the contradiction test -/

variable {s : ℤ}

/-- A lower test holds for every row where the price has been
certified, including zero multiplicities. -/
def Test (m : Vec r) (f : Cost r) (s : ℤ) (a : Vec r) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ m i) → (dot a x : ℝ) ≤ (s : ℝ) * f x

def price (m a b : Vec r) (s U : ℤ) : Row r :=
  ⟨a - b, s * U - 1 - dot b m⟩

/-- The right side drops by one even if the objective itself is a
real number. Only the scaled test and the comparison value must be integral. -/
theorem strict_integer {l : ℤ} {w : ℝ} (hs : 0 < s)
    (ht : (l : ℝ) ≤ (s : ℝ) * w) (hw : w < U) : l ≤ s * U - 1 := by
  have hlt : (l : ℝ) < (s : ℝ) * U :=
    ht.trans_lt (mul_lt_mul_of_pos_left hw (by exact_mod_cast hs))
  have h : l < s * U := by exact_mod_cast hlt
  omega

/-- Combine the two lower tests with opposite coefficients. The
constant term comes entirely from the second point. -/
theorem price_valid {f : Cost r} {b : Vec r} (hx : Allowed m q x)
    (ha : Test m f s a) (hb : Test m f s b) (hs : 0 < s)
    (improve : pairCost f m x < U) : Holds (price m a b s U) x := by
  have h1 := ha x hx.nonneg hx.upper
  have h2 := hb (other m x) (swap_slots hx).nonneg (swap_slots hx).upper
  have ht : ((dot a x + dot b (other m x) : ℤ) : ℝ) ≤ (s : ℝ) * pairCost f m x := by
    rw [Int.cast_add, pairCost, mul_add]
    exact add_le_add h1 h2
  have hu := strict_integer hs ht improve
  rw [dot_other] at hu
  change dot (a-b) x ≤ s * U - 1 - dot b m
  rw [dot_sub]
  omega

/-- Rows may be repeated. Zero multipliers can represent omitted rows. -/
structure Refutes (A : Fin n → Row r) (w : Vec n) : Prop where
  weights : ∀ i, 0 ≤ w i
  columns : ∀ j, 0 ≤ ∑ i, w i * (A i).a j
  right : (∑ i, w i * (A i).b) < 0

theorem weighted_sum (A : Fin n → Row r) (w : Vec n) (x : Vec r) :
    (∑ i, w i * dot (A i).a x) = ∑ j, (∑ i, w i * (A i).a j) * x j := by
  simp only [dot, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- The nonnegative weighted sum of left sides cannot be bounded by
a negative integer. No rational simplex algorithm is assumed. -/
theorem farkas {A : Fin n → Row r} {w : Vec n} (ref : Refutes A w)
    (hx : ∀ i, 0 ≤ x i) : ¬ ∀ i, Holds (A i) x := by
  intro rows
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (show dot (A i).a x ≤ (A i).b from rows i) (ref.weights i)
  rw [weighted_sum] at h
  have lower := sum_nonneg (s := univ) fun j _ => mul_nonneg (ref.columns j) (hx j)
  exact (not_lt_of_ge lower) (h.trans_lt ref.right)

/-- An input row is either already known on this part of the domain
or is implied by the strict target inequality. -/
def Implied (D P : Region r) (F : Cost r) (U : ℤ) (A : Row r) : Prop :=
  ∀ x, D x → P x → F x < U → Holds A x

theorem rule_out {A : Fin n → Row r} {w : Vec n} (ref : Refutes A w)
    (rows : ∀ i, Implied D P F U (A i)) (hx : D x) (hp : P x) (hn : ∀ i, 0 ≤ x i) :
    (U : ℝ) ≤ F x := by
  exact le_of_not_gt fun h => farkas ref hn (fun i => rows i x hx hp h)

/-- A split at t includes equality in the first child. -/
theorem binary (a x : Vec r) (t : ℤ) :
    Holds ⟨a,t⟩ x ∨ Holds ⟨-a,-t-1⟩ x := by
  change dot a x ≤ t ∨ dot (-a) x ≤ -t-1
  rw [dot_neg]
  omega

/-- A fixing split sends equality to its own child. -/
theorem ternary (a x : Vec r) (t : ℤ) :
    Holds ⟨a,t-1⟩ x ∨ (Holds ⟨a,t⟩ x ∧ Holds ⟨-a,-t⟩ x ∧ dot a x = t) ∨
      Holds ⟨-a,-t-1⟩ x := by
  change dot a x ≤ t-1 ∨ (dot a x ≤ t ∧ dot (-a) x ≤ -t ∧ dot a x = t) ∨
    dot (-a) x ≤ -t-1
  rw [dot_neg]
  omega

/-- Tightening right sides preserves a refutation already stored
in a search checkpoint. New rows can be ignored. -/
theorem reuse {A C : Fin n → Row r} {w : Vec n} (ref : Refutes A w)
    (same : ∀ i, (C i).a = (A i).a) (lower : ∀ i, (C i).b ≤ (A i).b) :
    Refutes C w := by
  refine ⟨ref.weights,?_,?_⟩
  · intro j
    simpa only [same] using ref.columns j
  · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lower i) (ref.weights i)).trans_lt
      ref.right

theorem tighter_price {s V : ℤ} (hs : 0 ≤ s) (h : V ≤ U) (m a b : Vec r) :
    (price m a b s V).a = (price m a b s U).a ∧
      (price m a b s V).b ≤ (price m a b s U).b := by
  refine ⟨rfl, ?_⟩
  simp only [price]
  linarith only [mul_le_mul_of_nonneg_left h hs]

/-- An interval certificate may reduce the comparison threshold by
a nonnegative integer margin. Apply the reduction only to the source
rows which came from cost tests. -/
def reducePrice (R : Row r) (d : ℤ) := Row.mk R.a (R.b - d)

theorem price_allowance (m a b : Vec r) (s U h : ℤ) :
    reducePrice (price m a b s U) (s*h) = price m a b s (U-h) := by
  simp only [reducePrice,price]
  congr 1
  ring

/-- Only the total weight on the discounted rows enters the
separation test. The other multipliers do not buy any margin. -/
theorem discounted_refutation {A : Fin n → Row r} {w flag : Vec n} {d : ℤ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ j, 0 ≤ ∑ i, w i * (A i).a j)
    (h : (∑ i, w i * (A i).b) < d * ∑ i, w i * flag i) :
    Refutes (fun i => reducePrice (A i) (d * flag i)) w := by
  refine ⟨hw,hc,?_⟩
  change (∑ i, w i * ((A i).b - d * flag i)) < 0
  simp only [mul_sub,sum_sub_distrib]
  rw [sub_neg]
  have he : (∑ i, w i * (d * flag i)) = d * ∑ i, w i * flag i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  exact h.trans_eq he.symm

/-! ## The integer points on an equality path

A pivot row at column j vanishes before j and has a nonzero entry at
j. Rows can be indexed by their pivot columns. Unused indices carry
no conditions. To check coverage we need only the pivot count and
the implication from the original equalities to the pivot rows.
-/

section Equalities

variable {I : Finset (Fin r)} {A : Fin r → Vec r}

/-- The direction passes the greatest common divisor test. Every
integer which divides all entries divides one. -/
def Primitive (v : Vec r) : Prop := ∀ d : ℤ, (∀ i, d ∣ v i) → d ∣ 1

def unit (i : Fin r) : Vec r := fun j => if j = i then 1 else 0

theorem dot_unit (x : Vec r) (i : Fin r) : dot (unit i) x = x i := by
  simp [dot, unit, ite_mul]

def combine (c d : ℤ) (a b : Vec r) : Vec r := fun i => c * a i + d * b i

theorem dot_combine (c d : ℤ) (a b x : Vec r) :
    dot (combine c d a b) x = c * dot a x + d * dot b x := by
  simp only [dot, combine, add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem combine_right (c d : ℤ) (a b x : Vec r) :
    dot x (combine c d a b) = c * dot x a + d * dot x b := by
  simp only [dot, combine, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

/-- Bézout coefficients exist with no assumption that any one
entry is a unit. -/
theorem bezout (hp : Primitive v) : ∃ w : Vec r, dot w v = 1 := by
  have partialGcd (S : Finset (Fin r)) : ∃ w : Vec r, ∀ i ∈ S, dot w v ∣ v i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert j S _ ih =>
      obtain ⟨w,hw⟩ := ih
      let t := dot w v
      let w' := combine (Int.gcdA t (v j)) (Int.gcdB t (v j)) w (unit j)
      have val : dot w' v = (Int.gcd t (v j) : ℤ) := by
        unfold w'
        rw [dot_combine, dot_unit, Int.gcd_eq_gcd_ab]
        unfold t
        ring
      refine ⟨w',?_⟩
      intro i hi
      rw [val]
      rcases mem_insert.mp hi with h | h
      · rw [h]
        exact Int.gcd_dvd_right
      · exact dvd_trans Int.gcd_dvd_left (hw i h)
  obtain ⟨w,hw⟩ := partialGcd univ
  obtain ⟨k,hk⟩ := hp (dot w v) (fun i => hw i (mem_univ i))
  refine ⟨combine k 0 w w, ?_⟩
  rw [dot_combine, zero_mul, add_zero, mul_comm, ← hk]

/-- One fraction-free elimination step, including exact division by
a nonzero common factor, preserves every homogeneous constraint. -/
theorem eliminate {a b c : Vec r} {d : ℤ} (hd : d ≠ 0) (i : Fin r)
    (rule : ∀ j, d * c j = b i * a j - a i * b j)
    (ha : dot a x = 0) (hb : dot b x = 0) :
    c i = 0 ∧ dot c x = 0 := by
  have rel : combine d 0 c c = combine (b i) (-a i) a b := by
    funext j
    simp only [combine,zero_mul,add_zero,rule,neg_mul,sub_eq_add_neg]
  constructor
  · apply (mul_eq_zero.mp _).resolve_left hd
    rw [rule, mul_comm (b i), sub_self]
  · have h := congrArg (fun l => dot l x) rel
    simp only [dot_combine, ha, hb, mul_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hd

structure Echelon (I : Finset (Fin r)) (A : Fin r → Vec r) : Prop where
  pivot : ∀ i ∈ I, A i i ≠ 0
  earlier : ∀ i ∈ I, ∀ j < i, A i j = 0

def NullRows (I : Finset (Fin r)) (A : Fin r → Vec r) (x : Vec r) : Prop :=
  ∀ i ∈ I, dot (A i) x = 0

/-- If all free coordinates vanish, the last nonzero coordinate
would contradict its pivot equation. -/
theorem null_zero (hA : Echelon I A) (hx : NullRows I A x)
    (free : ∀ i, i ∉ I → x i = 0) : ∀ i, x i = 0 := by
  intro i
  by_contra bad
  let S := univ.filter (fun j => x j ≠ 0)
  have hS : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  obtain ⟨j,hj,top⟩ := exists_max_image S (fun k => k) hS
  have hne := (mem_filter.mp hj).2
  have hmem : j ∈ I := by
    by_contra h
    exact hne (free j h)
  have single : dot (A j) x = A j j * x j := by
    unfold dot
    apply sum_eq_single j
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with h | h
      · rw [hA.earlier j hmem k h, zero_mul]
      · have zero : x k = 0 := by
          by_contra no
          exact not_le_of_gt h (top k (mem_filter.mpr ⟨mem_univ _,no⟩))
        rw [zero,mul_zero]
    · intro hj'
      exact (hj' (mem_univ _)).elim
  exact (mul_ne_zero (hA.pivot j hmem) hne) (single.symm.trans (hx j hmem))

/-- Homogeneous equations for the displacement imply uniqueness
when every column has a pivot. -/
theorem isolated (hA : Echelon I A) (hcard : I.card = r)
    (hx : NullRows I A (other x u)) : x = u := by
  have hI : I = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hcard])
  have zero := null_zero hA hx (fun i hi => (hi (by rw [hI]; exact mem_univ _)).elim)
  funext i
  exact sub_eq_zero.mp (zero i)

/-- The unused coordinate need not equal one. A primitive direction
together with one fewer pivot than coordinates covers every integer solution. -/
theorem primitive_line (hA : Echelon I A) (hcard : I.card + 1 = r)
    (hp : Primitive v) (hv : NullRows I A v) (hx : NullRows I A (other x u)) :
    ∃ t : ℤ, x = step u v t := by
  have hsize : (univ \ I).card = 1 := by
    rw [card_sdiff (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hsize
  have only (i) (hi : i ∉ I) : i = j := by
    have hm : i ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _,hi⟩
    rwa [hj,mem_singleton] at hm
  obtain ⟨w,hw⟩ := bezout hp
  have nz : v j ≠ 0 := by
    intro h
    have zero := null_zero hA hv (fun i hi => (congrArg v (only i hi)).trans h)
    simp only [dot,zero,mul_zero,sum_const_zero] at hw
    exact zero_ne_one hw
  let y := other x u
  let z := combine (v j) (-(y j)) y v
  have null : NullRows I A z := by
    intro i hi
    have hy : dot (A i) y = 0 := hx i hi
    simp only [z, combine_right, hv i hi, hy, mul_zero, add_zero]
  have vanish : ∀ i, z i = 0 := by
    apply null_zero hA null
    intro i hi
    rw [only i hi]
    dsimp only [z,combine]
    ring
  have test : dot w z = 0 := by simp only [dot,vanish,mul_zero,sum_const_zero]
  have free : v j * dot w y = y j := by
    unfold z at test
    rw [combine_right, hw, mul_one] at test
    linarith only [test]
  refine ⟨dot w y,?_⟩
  funext i
  have h : v j * y i + -(y j) * v i = 0 := vanish i
  have key : y i = dot w y * v i := by
    apply mul_left_cancel₀ nz
    rw [← mul_assoc, free]
    linarith only [h]
  change x i = u i + dot w y * v i
  rw [← key]
  dsimp only [y,other]
  ring

end Equalities

/-- The abstract divisibility test is exactly the ordinary gcd test
on absolute values. This includes directions with no entry of size one. -/
theorem primitive_iff (v : Vec r) :
    Primitive v ↔ univ.gcd (fun i => (v i).natAbs) = 1 := by
  constructor
  · intro h
    let g := univ.gcd (fun i => (v i).natAbs)
    have h0 (i) : g ∣ (v i).natAbs := Finset.gcd_dvd (mem_univ i)
    have h1 : (g : ℤ) ∣ 1 := h _ (fun i => Int.natAbs_dvd_natAbs.mp (by simpa using h0 i))
    have hn : g ∣ 1 := by exact_mod_cast h1
    exact Nat.eq_one_of_dvd_one hn
  · intro h d hd
    have h0 : d.natAbs ∣ univ.gcd (fun i => (v i).natAbs) :=
      Finset.dvd_gcd (fun i _ => Int.natAbs_dvd_natAbs.mpr (hd i))
    rw [h] at h0
    exact Int.natAbs_dvd_natAbs.mp (by simpa using h0)

/-! ## Checking the length of a line segment in the count domain -/

inductive Constraint (r : ℕ) where
  | lower (i : Fin r)
  | upper (i : Fin r)
  | first
  | second
  | anchor

def capRow (m : Vec r) (q : ℤ) (j : Fin r) : Constraint r → Row r
  | .lower i => ⟨-unit i, 0⟩
  | .upper i => ⟨unit i, m i⟩
  | .first => ⟨1, q⟩
  | .second => ⟨-1, q - card m⟩
  | .anchor => ⟨unit j, m j / 2⟩

def System {ι : Type} (A : ι → Row r) (x : Vec r) : Prop := ∀ i, Holds (A i) x

/-- Implicit nonnegativity and the displayed domain inequalities
together describe exactly the chosen half of the two-slot problem. -/
theorem cap_system (m : Vec r) (q : ℤ) (j : Fin r) :
    System (capRow m q j) = Domain m q j := by
  have ones (z : Vec r) : dot 1 z = card z := by simp [dot,card]
  funext z
  apply propext
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_,?_⟩, ?_⟩
    · intro i
      simpa only [Holds, capRow, dot_neg, dot_unit, neg_nonpos] using h (.lower i)
    · intro i
      simpa only [Holds, capRow, dot_unit] using h (.upper i)
    · simpa only [Holds, capRow, ones] using h .first
    · rw [second_row]
      simpa only [Holds, capRow, dot_neg, ones] using h .second
    · simpa only [Holds, capRow, dot_unit] using h .anchor
  · intro h i
    cases i with
    | lower i => simpa only [Holds, capRow, dot_neg, dot_unit, neg_nonpos] using h.1.nonneg i
    | upper i => simpa only [Holds, capRow, dot_unit] using h.1.upper i
    | first => simpa only [Holds, capRow, ones] using h.1.first
    | second => simpa only [Holds, capRow, dot_neg, ones] using second_row.mp h.1.second
    | anchor => simpa only [Holds, capRow, dot_unit] using h.2

def quotient (A : Row r) (u v : Vec r) : ℤ :=
  (A.b - dot A.a u) / dot A.a v

/-- An integer length equal to the minimum quotient over rows with
strictly positive slope. A single attaining row is sufficient. -/
structure SpanProof {ι : Type} (A : ι → Row r) (u v : Vec r) (d : ℕ) : Prop where
  start : System A u
  below : ∀ i, 0 < dot (A i).a v → (d : ℤ) ≤ quotient (A i) u v
  tight : ∃ i, 0 < dot (A i).a v ∧ (d : ℤ) = quotient (A i) u v

def Extent (D : Region r) (u v : Vec r) (d : ℕ) : Prop :=
  ∀ t : ℕ, D (step u v t) ↔ t ≤ d

theorem positive_slope (A : Row r) (h : 0 < dot A.a v) (t : ℕ) :
    Holds A (step u v t) ↔ (t : ℤ) ≤ quotient A u v := by
  rw [Holds, dot_step, quotient, Int.le_ediv_iff_mul_le h]
  omega

theorem span_correct {ι : Type} {A : ι → Row r} {d : ℕ} (hs : SpanProof A u v d) :
    Extent (System A) u v d := by
  intro t
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := hs.tight
    have h1 := (positive_slope (u := u) (A i) hi t).mp (h i)
    omega
  · intro ht i
    by_cases hi : 0 < dot (A i).a v
    · exact (positive_slope _ hi _).mpr
        ((show (t:ℤ) ≤ d by exact_mod_cast ht).trans (hs.below i hi))
    have h : dot (A i).a u ≤ (A i).b := hs.start i
    have down := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg t) (le_of_not_gt hi)
    rw [Holds, dot_step]
    omega

theorem domain_extent {d : ℕ} (hs : SpanProof (capRow m q j) u v d) :
    Extent (Domain m q j) u v d := by
  rw [← cap_system]
  exact span_correct hs

/-! ## Adjacent row values certify an entire integer line -/

/-- Only the secant through steps zero and one is required. The
inequality is applied along one feasible direction at a time. -/
def ConvexRays (D : Region r) (F : Cost r) : Prop :=
  ∀ u v, ∀ t : ℕ, 0 < t → D u → D (step u v 1) → D (step u v t) →
    (t : ℝ) * F (step u v 1) ≤ ((t : ℝ) - 1) * F u + F (step u v t)

def Local (d : ℕ) (hi near : ℝ) : Prop := d = 0 ∨ hi ≤ near

/-- Smaller of the known center lower bound and the extrapolated
bound on this side, omitting the latter if it cannot help. -/
def sideValue (d : ℕ) (lo hi near : ℝ) : ℝ :=
  if d = 0 then lo else if hi ≤ near then lo
  else min lo (near + ((d : ℝ) - 1) * (near - hi))

/-- Check both the numerical estimate and the exact local test.
At length zero, no neighboring value is required. -/
structure Ray (D : Region r) (F : Cost r) (u v : Vec r)
    (d : ℕ) (lo hi near : ℝ) : Prop where
  extent : Extent D u v d
  lower : lo ≤ F u
  upper : F u ≤ hi
  neighbor : 0 < d → near ≤ F (step u v 1)

section Direction

variable {d t : ℕ} {lo hi near B : ℝ}

theorem extrapolate (hc : ConvexRays D F) (h : Ray D F u v d lo hi near)
    (hx : D (step u v t)) (ht : 0 < t) :
    near + ((t : ℝ) - 1) * (near - hi) ≤ F (step u v t) := by
  have ht' : t ≤ d := (h.extent t).mp hx
  have h1 : 0 < d := ht.trans_le ht'
  have hnear : D (step u v 1) := by
    simpa only [Int.natCast_one] using (h.extent 1).mpr h1
  have hu : D u := by
    simpa only [Int.natCast_zero,step_zero] using (h.extent 0).mpr (Nat.zero_le _)
  have h2 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from ht)
  have low := mul_le_mul_of_nonneg_left (h.neighbor h1) (Nat.cast_nonneg (α := ℝ) t)
  have high := mul_le_mul_of_nonneg_left h.upper (sub_nonneg.mpr h2)
  linarith only [hc u v t ht hu hnear hx, low, high]

theorem local_exact (hc : ConvexRays D F) (h : Ray D F u v d lo hi near)
    (ok : Local d hi near) (hx : D (step u v t)) : F u ≤ F (step u v t) := by
  by_cases ht : t = 0
  · rw [ht, Int.natCast_zero, step_zero]
  have hn := Nat.pos_of_ne_zero ht
  have hd : d ≠ 0 := (hn.trans_le ((h.extent t).mp hx)).ne'
  have hnear := ok.resolve_left hd
  have h2 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from hn)
  linarith only [h.upper, hnear, extrapolate hc h hx hn,
    mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hnear)]

theorem ray_bound (hc : ConvexRays D F) (h : Ray D F u v d lo hi near)
    (hx : D (step u v t)) : sideValue d lo hi near ≤ F (step u v t) := by
  rw [sideValue]
  split_ifs with zero flat
  · exact h.lower.trans (local_exact hc h (Or.inl zero) hx)
  · exact h.lower.trans (local_exact hc h (Or.inr flat) hx)
  by_cases ht : t = 0
  · rw [ht, Int.natCast_zero, step_zero]
    exact (min_le_left _ _).trans h.lower
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ((h.extent t).mp hx)
  have hneg : near - hi ≤ 0 := sub_nonpos.mpr (le_of_not_ge flat)
  have hstep := mul_le_mul_of_nonpos_right (sub_le_sub ht' (le_refl 1)) hneg
  exact (min_le_right _ _).trans ((add_le_add le_rfl hstep).trans
    (extrapolate hc h hx (Nat.pos_of_ne_zero ht)))

/-- A proof of equal neighboring prices can replace interval separation.
For example, a neighbor may permute the slots of the center. This
remains decisive even if all numerical enclosures overlap. -/
theorem tied_neighbor (h : Ray D F u v d lo hi near)
    (tie : 0 < d → F u = F (step u v 1)) :
    Ray D F u v d lo (F u) (F u) ∧ Local d (F u) (F u) := by
  exact ⟨⟨h.extent,h.lower,le_rfl,fun hd => (tie hd).le⟩,Or.inr le_rfl⟩

/-- The lower target may be obtained either from the numerical
bound or by identifying an optimal center with the incumbent. -/
def RayEvidence (D : Region r) (F : Cost r) (u v : Vec r) (B : ℝ) : Prop :=
  ∃ d lo hi near, Ray D F u v d lo hi near ∧
    (B ≤ sideValue d lo hi near ∨ (B ≤ F u ∧ Local d hi near))

theorem ray_floor (hc : ConvexRays D F) (h : RayEvidence D F u v B)
    (hx : D (step u v t)) : B ≤ F (step u v t) := by
  obtain ⟨_,_,_,_,hr,low | ⟨hu,ok⟩⟩ := h
  · exact low.trans (ray_bound hc hr hx)
  · exact hu.trans (local_exact hc hr ok hx)

theorem whole_line (hc : ConvexRays D F) (forward : RayEvidence D F u v B)
    (back : RayEvidence D F u (-v) B) (hx : D x) (line : ∃ t : ℤ, x = step u v t) :
    B ≤ F x := by
  obtain ⟨t, rfl⟩ := line
  by_cases h : 0 ≤ t
  · have hcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg h
    have h1 : D (step u v (t.toNat : ℤ)) := by rw [hcast]; exact hx
    have h2 := ray_floor (t := t.toNat) hc forward h1
    rwa [hcast] at h2
  · have hcast : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    have eq : step u (-v) ((-t).toNat : ℤ) = step u v t := by
      rw [hcast, ← step_negative, neg_neg]
    have h1 : D (step u (-v) ((-t).toNat : ℤ)) := by rw [eq]; exact hx
    have h2 := ray_floor (t := (-t).toNat) hc back h1
    rwa [eq] at h2

end Direction

/-! ## Overlapping neighboring enclosures

During bisection, two neighboring value intervals may overlap.
At least one of those centers then certifies a sufficiently tight
bound in both directions. W bounds the width of a whole allocation.
-/

section Neighbors

variable {W lo hi near : ℝ} {d : ℕ}

structure Measured (D : Region r) (F : Cost r) (u v : Vec r)
    (d : ℕ) (lo hi near W : ℝ) : Prop extends Ray D F u v d lo hi near where
  width : hi - lo ≤ W
  next_width : 0 < d → F (step u v 1) ≤ near + W

def Accurate (W : ℝ) (d : ℕ) (lo hi near : ℝ) : Prop :=
  hi - sideValue d lo hi near ≤ max W (2 * W * (d : ℝ))

theorem small_drop (h : Measured D F u v d lo hi near W)
    (hdiff : 0 < d → hi - near ≤ 2 * W) : Accurate W d lo hi near := by
  rw [Accurate,sideValue]
  split_ifs with hd flat
  · exact h.width.trans (le_max_left _ _)
  · exact h.width.trans (le_max_left _ _)
  rcases le_total lo (near + ((d : ℝ) - 1) * (near - hi)) with hl | hr
  · rw [min_eq_left hl]
    exact h.width.trans (le_max_left _ _)
  · rw [min_eq_right hr]
    apply le_trans _ (le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_left (hdiff (Nat.pos_of_ne_zero hd))
      (Nat.cast_nonneg (α := ℝ) d)]

theorem outward_step (x u : Vec r) (v : Vec r) (h : x = step u v 1) :
    step x v 1 = step u v 2 := by
  rw [h]
  funext j
  simp only [step]
  ring

theorem neighbor_back (u v : Vec r) : step (step u v 1) (-v) 1 = u := by
  funext j
  simp [step]

/-- Moving away from a neighbor of no greater true cost gives
a nondecreasing first difference by the three-point inequality. -/
theorem outward_accurate (hc : ConvexRays D F) (hu : D u)
    (ha : x = step u v 1) (h : Measured D F x v d lo hi near W) (hcst : F u ≤ F x) :
    Accurate W d lo hi near := by
  apply small_drop h
  intro hd
  have hx : D x := by
    simpa only [Int.natCast_zero,step_zero] using (h.extent 0).mpr (Nat.zero_le _)
  have hnext : D (step x v 1) := by
    simpa only [Int.natCast_one] using (h.extent 1).mpr hd
  have h2 : D (step u v ((2 : ℕ) : ℤ)) := by
    norm_num
    rw [← outward_step x u v ha]
    exact hnext
  have h3 := hc u v 2 (by decide) hu (ha ▸ hx) h2
  norm_num only [Nat.cast_ofNat] at h3
  rw [← ha, ← outward_step x u v ha] at h3
  linarith only [h3,hcst,h.width,h.lower,h.next_width hd]

/-- The line search may test the two centers in either order. One
will give the claimed numerical precision even if the sign of the
first difference is undecidable from the supplied intervals. -/
theorem overlap_choice {a b c d : ℕ} {lo' hi' left right : ℝ}
    (hc : ConvexRays D F) (hu : D u) (hx : D x) (ha : x = step u v 1)
    (hA : Measured D F u (-v) a lo hi left W)
    (hB : Measured D F u v b lo hi lo' W)
    (hC : Measured D F x (-v) c lo' hi' lo W)
    (hD : Measured D F x v d lo' hi' right W)
    (h1 : lo ≤ hi') (h2 : lo' ≤ hi) :
    (Accurate W a lo hi left ∧ Accurate W b lo hi lo') ∨
    (Accurate W c lo' hi' lo ∧ Accurate W d lo' hi' right) := by
  rcases le_total (F x) (F u) with h | h
  · left
    have hb : u = step x (-v) 1 := by rw [ha,neighbor_back]
    exact ⟨outward_accurate hc hx hb hA h,
      small_drop hB (fun _ => by linarith only [hB.width,hC.width,h1])⟩
  · right
    exact ⟨small_drop hC (fun _ => by linarith only [hB.width,hC.width,h2]),
      outward_accurate hc hu ha hD h⟩

/-- The smaller certified floor over both directions loses at
most 2 W N if both rays have length at most N. This bound still
holds after improving the incumbent. -/
theorem accurate_gap {N a b : ℕ} {left right U : ℝ}
    (hA : Accurate W a lo hi left) (hB : Accurate W b lo hi right)
    (hW : 0 ≤ W) (hN : 1 ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hu : U ≤ hi) :
    U - min (sideValue a lo hi left) (sideValue b lo hi right) ≤ 2 * W * (N : ℝ) := by
  have bound (d) (hd : d ≤ N) : max W (2 * W * (d : ℝ)) ≤ 2 * W * (N : ℝ) := by
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (d : ℝ) ≤ N := by exact_mod_cast hd
    apply max_le
    · linarith only [hW,mul_le_mul_of_nonneg_left hn hW]
    · exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h1 : hi - sideValue a lo hi left ≤ 2 * W * (N : ℝ) :=
    le_trans hA (bound _ ha)
  have h2 : hi - sideValue b lo hi right ≤ 2 * W * (N : ℝ) :=
    le_trans hB (bound _ hb)
  rcases le_total (sideValue a lo hi left) (sideValue b lo hi right) with h | h
  · rw [min_eq_left h]
    exact (sub_le_sub hu le_rfl).trans h1
  · rw [min_eq_right h]
    exact (sub_le_sub hu le_rfl).trans h2

/-- If W = 2 min(k,n), an accepted bound within 8 n W of the
incumbent fits in the dyadic precision used by the checker. -/
theorem table_guard {N L β δ p : ℕ} {U B l h : ℝ}
    (nBits : N < 2^β) (kBits : L < 2^(δ+2))
    (gap : U - B ≤ (16 : ℝ) * N * L) (full : h - l ≤ 2) :
    U - l - max 0 (B - h) ≤ (2 : ℝ)^(p + 20 + β + δ - p) := by
  have hn : (N : ℝ) < 2^β := by exact_mod_cast nBits
  have hl : (L : ℝ) < 2^(δ+2) := by exact_mod_cast kBits
  have prod := mul_le_mul hn.le hl.le (Nat.cast_nonneg (α := ℝ) L) (by positivity)
  have h1 : (1 : ℝ) ≤ 2^β * 2^δ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  rw [pow_add] at prod
  rw [show p + 20 + β + δ - p = 20 + β + δ by omega,pow_add,pow_add]
  linarith only [gap,full,le_max_right 0 (B-h),prod,h1]

end Neighbors

/-! ## Error in the line certificate

Here the input to each slot has an enclosure of width at most two
in the checker units, so a two-slot value has width at most four.
These estimates explain why a number of guard bits logarithmic in
the total multiplicity suffices even on long integer lines.
-/

theorem nonzero_coordinate (hp : Primitive v) : ∃ i, v i ≠ 0 := by
  obtain ⟨w,hw⟩ := bezout hp
  by_contra! hz
  simp only [dot, hz, mul_zero, sum_const_zero] at hw
  exact zero_ne_one hw

/-- A primitive step changes some coordinate by at least one.
Its length cannot exceed a uniform bound on the stored counts. -/
theorem bounded_extent {d : ℕ} {N : ℤ} (hp : Primitive v) (h : Extent D u v d)
    (low : ∀ x, D x → ∀ i, 0 ≤ x i) (high : ∀ x, D x → ∀ i, x i ≤ N) : (d : ℤ) ≤ N := by
  obtain ⟨i,hi⟩ := nonzero_coordinate hp
  have hu : D u := by
    simpa only [Int.natCast_zero,step_zero] using (h 0).mpr (Nat.zero_le _)
  have hx := (h d).mpr le_rfl
  have h1 := low _ hx i
  have h2 := high _ hx i
  rw [step] at h1 h2
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · have hn : v i ≤ -1 := by omega
    linarith only [high _ hu i,h1,mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg d)]
  · have hn : 1 ≤ v i := by omega
    linarith only [low _ hu i,h2,mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg d)]

theorem extent_size {d : ℕ} (hp : Primitive v) (h : Extent (Domain m q j) u v d) :
    (d : ℤ) ≤ card m := by
  apply bounded_extent hp h (fun _ hx => hx.1.nonneg)
  intro x hx i
  have nonneg (a) : 0 ≤ m a := (hx.1.nonneg a).trans (hx.1.upper a)
  exact (hx.1.upper i).trans (single_le_sum (f := m) (fun a _ => nonneg a) (mem_univ i))

/-- At a genuinely optimal center, uncertainty can be amplified
at most linearly in the length of the feasible segment. -/
theorem side_accuracy {d : ℕ} {lo hi near : ℝ} (h : Ray D F u v d lo hi near)
    (width : hi - lo ≤ 4) (valid : 0 < d → F (step u v 1) ≤ near + 4)
    (best : 0 < d → F u ≤ F (step u v 1)) :
    hi - sideValue d lo hi near ≤ max 4 (8 * (d:ℝ)) := by
  have h1 : Measured D F u v d lo hi near 4 := ⟨h,width,valid⟩
  have h2 := small_drop h1 fun hd => by linarith only [width,h.lower,valid hd,best hd]
  simpa only [Accurate, show (2 : ℝ) * 4 = 8 by norm_num] using h2

/-- If the incumbent and the tree floor differ by at most 32n,
the extra 20 bits and the bit length β of n cover the full log norm's
two units of uncertainty as well. -/
theorem guard_bits {N β p : ℕ} {U B l h : ℝ}
    (bits : N < 2^β) (gap : U - B ≤ (32 : ℝ) * N) (full : h - l ≤ 2) :
    U - l - max 0 (B - h) ≤ (2 : ℝ)^(p + 20 + β - p) := by
  have hn : (N : ℝ) < 2^β := by exact_mod_cast bits
  rw [show p + 20 + β - p = 20 + β by omega, pow_add]
  have h1 : (1 : ℝ) ≤ 2^β := by
    exact_mod_cast (show 1 ≤ 2^β by omega)
  linarith only [gap,full,le_max_right 0 (B-h),hn,h1]

/-! ## From elimination hints to a checked tree -/

section Path

/-- Each starting equation holds on the path and at the proposed center.
In a line proof its homogeneous part kills the proposed direction.
Subsequent rows can be obtained by fraction-free elimination. -/
inductive Derived (D P : Region r) (u v : Vec r) : Vec r → Prop
  | input (a : Vec r) (eq : ∀ x, D x → P x → dot a x = dot a u)
      (dir : dot a v = 0) : Derived D P u v a
  | reduce {a b c : Vec r} {d : ℤ} (left : Derived D P u v a)
      (right : Derived D P u v b) (i : Fin r) (hd : d ≠ 0)
      (eq : ∀ j, d * c j = b i * a j - a i * b j) : Derived D P u v c

theorem derived_null (h : Derived D P u v a) :
    (∀ x, D x → P x → dot a (other x u) = 0) ∧ dot a v = 0 := by
  induction h with
  | input a fixed dir =>
    exact ⟨fun x hx hp => by rw [dot_other, fixed x hx hp, sub_self], dir⟩
  | reduce _ _ i hd rule h1 h2 =>
    exact ⟨fun x hx hp => (eliminate hd i rule (h1.1 x hx hp) (h2.1 x hx hp)).2,
      (eliminate hd i rule h1.2 h2.2).2⟩

structure Basis (D P : Region r) (u v : Vec r) (I : Finset (Fin r)) (A : Fin r → Vec r) : Prop where
  pattern : Echelon I A
  proof : ∀ i ∈ I, Derived D P u v (A i)

variable {I : Finset (Fin r)} {A : Fin r → Vec r}

theorem point_coverage (h : Basis D P u 0 I A) (hc : I.card = r)
    (hx : D x) (hp : P x) : x = u :=
  isolated h.pattern hc fun i hi => (derived_null (h.proof i hi)).1 _ hx hp

theorem line_coverage (h : Basis D P u v I A) (hc : I.card + 1 = r)
    (prim : Primitive v) (hx : D x) (hp : P x) : ∃ t : ℤ, x = step u v t :=
  primitive_line h.pattern hc prim
    (fun i hi => (derived_null (h.proof i hi)).2)
    (fun i hi => (derived_null (h.proof i hi)).1 _ hx hp)

/-- A trial center may be replaced by another integer point on
the same line. Every original equation is still satisfied. -/
theorem relocate (t : ℤ) (h : Derived D P u v a) : Derived D P (step u v t) v a := by
  induction h with
  | input a fixed dir =>
    apply Derived.input a _ dir
    intro x hx hp
    rw [dot_step,dir,mul_zero,add_zero]
    exact fixed x hx hp
  | reduce _ _ i hd rule h1 h2 => exact Derived.reduce h1 h2 i hd rule

theorem move_center (t : ℤ) (h : Basis D P u v I A) : Basis D P (step u v t) v I A :=
  ⟨h.pattern,fun i hi => relocate t (h.proof i hi)⟩

end Path

/-- A completed proof has no pending nodes. The same constructors
can bound a numerical floor or certify the exact chosen value.
The domain D is fixed. Only the path predicate changes at a split. -/
inductive Certified (D : Region r) (F : Cost r) (U : ℤ) (B : ℝ) : Region r → Prop
  | no {P : Region r} {l : ℕ} {A : Fin l → Row r} {w : Vec l}
      (bad : Refutes A w) (rows : ∀ i, Implied D P F U (A i)) :
      Certified D F U B P
  | reduced {P : Region r} {l : ℕ} {A : Fin l → Row r} {w : Vec l} (T : ℤ)
      (floor : B ≤ T) (bad : Refutes A w) (rows : ∀ i, Implied D P F T (A i)) :
      Certified D F U B P
  | one {P : Region r} {u : Vec r} {I : Finset (Fin r)} {A : Fin r → Vec r}
      (path : Basis D P u 0 I A) (rank : I.card = r) (lb : B ≤ F u) :
      Certified D F U B P
  | line {P : Region r} {u v : Vec r} {I : Finset (Fin r)} {A : Fin r → Vec r}
      (path : Basis D P u v I A) (rank : I.card + 1 = r) (prim : Primitive v)
      (forward : RayEvidence D F u v B) (back : RayEvidence D F u (-v) B) :
      Certified D F U B P
  | cut {P : Region r} (a : Vec r) (t : ℤ)
      (left : Certified D F U B (fun x => P x ∧ Holds ⟨a,t⟩ x))
      (right : Certified D F U B (fun x => P x ∧ Holds ⟨-a,-t-1⟩ x)) :
      Certified D F U B P
  | fix {P : Region r} (a : Vec r) (t : ℤ)
      (left : Certified D F U B (fun x => P x ∧ Holds ⟨a,t-1⟩ x))
      (equal : Certified D F U B (fun x => P x ∧ dot a x = t))
      (right : Certified D F U B (fun x => P x ∧ Holds ⟨-a,-t-1⟩ x)) :
      Certified D F U B P

/-- Every completed tree certifies its target on the covered region.
The nonnegativity assumption is used only in the contradiction leaf. -/
theorem tree_sound {B : ℝ} (proof : Certified D F U B P)
    (hn : ∀ x, D x → ∀ i, 0 ≤ x i) (hc : ConvexRays D F) (hb : B ≤ U) :
    ∀ x, D x → P x → B ≤ F x := by
  induction proof with
  | no bad rows =>
    exact fun x hx hp => hb.trans (rule_out bad rows hx hp (hn _ hx))
  | reduced _ floor bad rows =>
    exact fun x hx hp => floor.trans (rule_out bad rows hx hp (hn _ hx))
  | one path rank lb =>
    intro x hx hp
    rw [point_coverage path rank hx hp]
    exact lb
  | line path rank prim forward back =>
    exact fun _ hx hp => whole_line hc forward back hx (line_coverage path rank prim hx hp)
  | cut a t _ _ low high =>
    intro x hx hp
    rcases binary a x t with hl | hr
    · exact low x hx ⟨hp,hl⟩
    · exact high x hx ⟨hp,hr⟩
  | fix a t _ _ _ low eq high =>
    intro x hx hp
    rcases ternary a x t with hl | ⟨_,_,he⟩ | hr
    · exact low x hx ⟨hp,hl⟩
    · exact eq x hx ⟨hp,he⟩
    · exact high x hx ⟨hp,hr⟩

section Report

variable {f : Cost r} {B : ℝ}

/-- The same tree handles every path after swapping slots if needed. -/
theorem tree_floor (proof : Certified (Domain m q j) (pairCost f m) U B (fun _ => True))
    (hc : ConvexRays (Domain m q j) (pairCost f m)) (hb : B ≤ U)
    (hx : Allowed m q x) : B ≤ pairCost f m x :=
  unrestrict (j := j) (fun z hz => tree_sound proof (fun _ h => h.1.nonneg) hc hb z hz trivial) hx

theorem optimal (proof : Certified (Domain m q j) (pairCost f m) U
      (pairCost f m u) (fun _ => True))
    (hc : ConvexRays (Domain m q j) (pairCost f m)) (hu : Allowed m q u)
    (hU : pairCost f m u ≤ U) :
    IsLeast {z : ℝ | ∃ x, Allowed m q x ∧ pairCost f m x = z} (pairCost f m u) := by
  refine ⟨⟨u,hu,rfl⟩, ?_⟩
  rintro z ⟨x,hx,rfl⟩
  exact tree_floor proof hc hU hx

/-- Subtracting the full log norm once gives a nonnegative cost.
The lower bound holds for all feasible allocations, and the chosen
allocation attains or improves the upper bound. -/
theorem report {lo hi : ℝ}
    (proof : Certified (Domain m q j) (pairCost f m) U B (fun _ => True))
    (hc : ConvexRays (Domain m q j) (pairCost f m))
    (hbase : ∀ x, Allowed m q x → f m ≤ pairCost f m x)
    (hu : Allowed m q u) (hU : pairCost f m u ≤ U)
    (hlo : lo ≤ f m) (hhi : f m ≤ hi) (hb : B ≤ U) :
    (∀ x, Allowed m q x → max 0 (B - hi) ≤ pairCost f m x - f m) ∧
    pairCost f m u - f m ≤ U - lo ∧
    max 0 (B - hi) ≤ U - lo := by
  have low (x) (hx : Allowed m q x) : max 0 (B - hi) ≤ pairCost f m x - f m :=
    max_le (sub_nonneg.mpr (hbase x hx)) (sub_le_sub (tree_floor proof hc hb hx) hhi)
  have high := sub_le_sub hU hlo
  exact ⟨low, high, (low u hu).trans high⟩

end Report

/-! ## Continuous norm of a row of complex factors

For a valid assignment the integer counts are nonnegative. Converting
them to natural numbers here lets us treat zero exponents directly.
The real logarithm is taken after the maximum. This avoids any need
to take logarithms at zeros of a factor.
-/

abbrev Sites (r : ℕ) := Fin r → ℂ

def interval : Set ℝ := Set.Icc (-1) 1

def amplitude (z : Sites r) (x : Vec r) (t : ℝ) : ℂ :=
  ∏ i, ((t : ℂ) - z i) ^ (x i).toNat

def mass (z : Sites r) (x : Vec r) (t : ℝ) : ℝ :=
  ∏ i, ‖(t : ℂ) - z i‖ ^ (x i).toNat

def peak (z : Sites r) (x : Vec r) : ℝ :=
  sSup (mass z x '' interval)

def priceLog (z : Sites r) (scale : ℝ) (x : Vec r) : ℝ :=
  scale * Real.log (peak z x)

def ratio (z : Sites r) (m x : Vec r) : ℝ :=
  peak z x * peak z (other m x) / peak z m

variable {z : Sites r} {scale : ℝ}

theorem amplitude_norm (z : Sites r) (x : Vec r) (t : ℝ) :
    ‖amplitude z x t‖ = mass z x t := by
  simp only [amplitude,mass,norm_prod,norm_pow]

theorem mass_nonneg (z : Sites r) (x : Vec r) (t : ℝ) : 0 ≤ mass z x t :=
  prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

theorem mass_attained (z : Sites r) (x : Vec r) :
    ∃ t ∈ interval, peak z x = mass z x t ∧ ∀ y ∈ interval, mass z x y ≤ peak z x := by
  have h0 : interval.Nonempty := ⟨0, by constructor <;> norm_num⟩
  have hc : Continuous (mass z x) := by
    unfold mass
    exact continuous_finset_prod univ fun i _ =>
      (Complex.continuous_ofReal.sub (continuous_const (y := z i))).norm.pow _
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn h0 hc.continuousOn
  have hg : IsGreatest (mass z x '' interval) (mass z x t) := by
    refine ⟨⟨t,ht,rfl⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy
  have he : peak z x = mass z x t := hg.csSup_eq
  exact ⟨t, ht, he, fun _ hy => (hmax hy).trans_eq he.symm⟩

theorem below_peak (z : Sites r) (x : Vec r) {t : ℝ} (ht : t ∈ interval) :
    mass z x t ≤ peak z x := by
  obtain ⟨_,_,_,upper⟩ := mass_attained z x
  exact upper t ht

/-- A single real point can avoid all sites, even those absent
from this particular row. -/
theorem away (z : Sites r) : ∃ t ∈ interval, ∀ i, (t : ℂ) ≠ z i := by
  have hinf : interval.Infinite := Set.Icc_infinite (by norm_num : (-1:ℝ) < 1)
  obtain ⟨t, ht, h⟩ := hinf.exists_not_mem_finset (univ.image (fun i => (z i).re))
  refine ⟨t,ht,?_⟩
  intro i he
  exact h (mem_image.mpr ⟨i,mem_univ i,by simp [← he]⟩)

theorem mass_pos (x : Vec r) {t : ℝ} (h : ∀ i, (t : ℂ) ≠ z i) : 0 < mass z x t :=
  prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (h i))) _

theorem peak_pos (z : Sites r) (x : Vec r) : 0 < peak z x := by
  obtain ⟨t,ht,h⟩ := away z
  exact (mass_pos x h).trans_le (below_peak z x ht)

/-- Reconstruct the amplitude exactly from complementary counts. -/
theorem product_identity (z : Sites r) (hx : Allowed m q x) (t : ℝ) :
    amplitude z x t * amplitude z (other m x) t = amplitude z m t := by
  rw [amplitude, amplitude, ← prod_mul_distrib, amplitude]
  apply prod_congr rfl
  intro i _
  have h1 := hx.nonneg i
  have h2 := hx.upper i
  rw [← pow_add, show (x i).toNat + (other m x i).toNat = (m i).toNat by
        unfold other; omega]

theorem product_mass (z : Sites r) (hx : Allowed m q x) (t : ℝ) :
    mass z x t * mass z (other m x) t = mass z m t := by
  rw [← amplitude_norm, ← amplitude_norm, ← norm_mul, product_identity z hx, amplitude_norm]

theorem peak_product (z : Sites r) (hx : Allowed m q x) :
    peak z m ≤ peak z x * peak z (other m x) := by
  obtain ⟨t,ht,he,_⟩ := mass_attained z m
  rw [he, ← product_mass z hx]
  exact mul_le_mul (below_peak _ _ ht) (below_peak _ _ ht) (mass_nonneg _ _ _) (peak_pos _ _).le

theorem ratio_one_le (z : Sites r) (hx : Allowed m q x) : 1 ≤ ratio z m x := by
  rw [ratio, le_div_iff₀ (peak_pos _ _), one_mul]
  exact peak_product z hx

theorem ratio_identity (z : Sites r) (m x : Vec r) (scale : ℝ) :
    pairCost (priceLog z scale) m x - priceLog z scale m =
      scale * Real.log (ratio z m x) := by
  rw [ratio, Real.log_div (mul_pos (peak_pos _ _) (peak_pos _ _)).ne' (peak_pos _ _).ne',
    Real.log_mul (peak_pos _ _).ne' (peak_pos _ _).ne', pairCost, priceLog, priceLog, priceLog]
  ring

theorem base_price (z : Sites r) (hscale : 0 ≤ scale) (hx : Allowed m q x) :
    priceLog z scale m ≤ pairCost (priceLog z scale) m x := by
  rw [← sub_nonneg, ratio_identity]
  exact mul_nonneg hscale (Real.log_nonneg (ratio_one_le z hx))

/-! ## From individual logarithm bounds to valid integer tests -/

/-- Integer coordinates certified at one common real test point.
Only the lower endpoints are needed. -/
def Probe (z : Sites r) (scale : ℝ) (s : ℤ) (a : Vec r) : Prop :=
  ∃ t ∈ interval, (∀ i, (t:ℂ) ≠ z i) ∧
    ∀ i, (a i : ℝ) ≤ (s : ℝ) * scale * Real.log ‖(t:ℂ) - z i‖

theorem log_mass {t : ℝ} (hx : ∀ i, 0 ≤ x i) (avoid : ∀ i, (t : ℂ) ≠ z i) :
    Real.log (mass z x t) =
    ∑ i, (x i : ℝ) * Real.log ‖(t : ℂ) - z i‖ := by
  rw [mass, Real.log_prod]
  · apply sum_congr rfl
    intro i _
    have hcast : ((x i).toNat : ℝ) = (x i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hx i)
    rw [Real.log_pow,hcast]
  · intro i _
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (avoid i)))

theorem probe_valid {s : ℤ} (hp : Probe z scale s a) (hs : 0 < s)
    (hscale : 0 ≤ scale) (m : Vec r) : Test m (priceLog z scale) s a := by
  obtain ⟨t, ht, avoid, coords⟩ := hp
  intro x hx _
  have logsum := log_mass hx avoid
  have one (i) : ((a i * x i : ℤ) : ℝ) ≤ (s : ℝ) * scale *
      ((x i : ℝ) * Real.log ‖(t:ℂ) - z i‖) := by
    have hnonneg : (0:ℝ) ≤ x i := Int.cast_nonneg.mpr (hx i)
    rw [Int.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right (coords i) hnonneg]
  have hsum := sum_le_sum (s := univ) fun i _ => one i
  rw [← Int.cast_sum, ← mul_sum, ← logsum] at hsum
  rw [dot, priceLog, ← mul_assoc]
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (mass_pos x avoid) (below_peak z x ht)) (by positivity))

/-- The integer row with right side sU - 1 minus the second
constant term is implied by a strict improvement. -/
theorem probe_pair {s : ℤ} {b : Vec r} (ha : Probe z scale s a) (hb : Probe z scale s b)
    (hs : 0 < s) (hscale : 0 ≤ scale) (m : Vec r) (q : ℤ) (j : Fin r)
    (P : Region r) (U : ℤ) :
    Implied (Domain m q j) P (pairCost (priceLog z scale) m) U (price m a b s U) := by
  intro x hx _ improve
  exact price_valid hx.1 (probe_valid ha hs hscale m) (probe_valid hb hs hscale m) hs improve

/-- The two extra-precision probes use b+e fractional bits while
the objective uses b. Scaling the incumbent by 2^e bridges them. -/
theorem dyadic_probe {t : ℝ} {b e : ℕ} (ht : t ∈ interval)
    (h : ∀ i, (t : ℂ) ≠ z i)
    (low : ∀ i, (a i : ℝ) ≤ 2^(b+e) * Real.log ‖(t : ℂ) - z i‖) :
    Probe z (2^b) ((2 : ℤ)^e) a := by
  refine ⟨t,ht,h,?_⟩
  intro i
  rw [Int.cast_pow, Int.cast_ofNat, ← pow_add, Nat.add_comm e b]
  exact low i

/-! ## The arithmetic at the norm oracle boundary

The logarithm enclosures and the existence of a sufficiently good
probe are explicit hypotheses. The rounding from these hypotheses to
an integer interval and the width bound are proved here.
-/

section Enclosures

def lowerRound (score s : ℤ) : ℤ := score / s

def upperRound (score s error : ℤ) : ℤ := - (-(score + error) / s)

theorem enclose {score s error : ℤ} {value : ℝ} (hs : 0 < s)
    (he : error ≤ s) (low : (score : ℝ) ≤ value * s)
    (high : value * s ≤ ((score + error : ℤ) : ℝ)) :
    (lowerRound score s : ℝ) ≤ value ∧ value ≤ (upperRound score s error : ℝ) ∧
      upperRound score s error - lowerRound score s ≤ 2 := by
  have h1 := Int.ediv_mul_le score hs.ne'
  have h2 := Int.ediv_mul_le (-(score + error)) hs.ne'
  have hr : 0 < (s : ℝ) := by exact_mod_cast hs
  refine ⟨(mul_le_mul_right hr).mp ?_, (mul_le_mul_right hr).mp ?_, ?_⟩
  · exact le_trans (by unfold lowerRound; exact_mod_cast h1) low
  · have h3 : score + error ≤ upperRound score s error * s := by
      unfold upperRound
      rw [neg_mul]
      omega
    exact le_trans high (by exact_mod_cast h3)
  · have h3 : score < (score / s + 1) * s := by
      by_contra! h
      have : score / s + 1 ≤ score / s := (Int.le_ediv_iff_mul_le hs).mpr h
      omega
    have h4 : -(score / s + 2) ≤ -(score + error) / s :=
      (Int.le_ediv_iff_mul_le hs).mpr (by linarith only [he,h3])
    unfold lowerRound upperRound
    omega

/-- A point that avoids all sites has no undefined logarithm.
The upper bound on its individual coordinates loses at most twice
the row degree in units of the finer scale. -/
theorem point_upper {t : ℝ} {c : Vec r} (hx : ∀ i, 0 ≤ x i)
    (avoid : ∀ i, (t : ℂ) ≠ z i)
    (upper : ∀ i, (s : ℝ) * scale * Real.log ‖(t : ℂ) - z i‖ ≤ c i + 2) :
    (s : ℝ) * scale * Real.log (mass z x t) ≤ ((dot c x + 2 * card x : ℤ) : ℝ) := by
  have logsum := log_mass hx avoid
  rw [logsum,dot,card,mul_sum,mul_sum,← sum_add_distrib,Int.cast_sum]
  apply sum_le_sum
  intro i _
  have hn : (0:ℝ) ≤ x i := Int.cast_nonneg.mpr (hx i)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (upper i) hn]

/-- The best reported integer score need not come from the point
which approximates the continuous maximum. It only needs to be no
smaller than that point's integer score. -/
theorem row_enclosure {t : ℝ} {c : Vec r} (hx : ∀ i, 0 ≤ x i)
    (hs : 0 < s) (hscale : 0 ≤ scale) (enough : 4 * card x ≤ s)
    (witness : Probe z scale s a)
    (avoid : ∀ i, (t : ℂ) ≠ z i)
    (upper : ∀ i, (s : ℝ) * scale * Real.log ‖(t : ℂ) - z i‖ ≤ c i + 2)
    (gap : (s : ℝ) * priceLog z scale x ≤
      (s : ℝ) * scale * Real.log (mass z x t) + ((s / 8 : ℤ) : ℝ))
    (best : dot c x ≤ dot a x) :
    (lowerRound (dot a x) s : ℝ) ≤ priceLog z scale x ∧
    priceLog z scale x ≤ (upperRound (dot a x) s (2 * card x + s / 8) : ℝ) ∧
    upperRound (dot a x) s (2 * card x + s / 8) - lowerRound (dot a x) s ≤ 2 := by
  apply enclose hs (by omega)
  · rw [mul_comm]
    exact probe_valid witness hs hscale x x hx (fun _ => le_rfl)
  · rw [mul_comm]
    have he := point_upper hx avoid upper
    have eq : ((dot c x + 2 * card x : ℤ) : ℝ) + ((s / 8 : ℤ) : ℝ) ≤
        ((dot a x + (2 * card x + s / 8) : ℤ) : ℝ) := by
      exact_mod_cast (show dot c x + 2 * card x + s / 8 ≤
        dot a x + (2 * card x + s / 8) by omega)
    exact gap.trans ((add_le_add he le_rfl).trans eq)

end Enclosures

/-! ## Why the adjacent secant is valid for actual polynomial norms -/

/-- Equality of exponents along one line. Counts at the start,
neighbor and far point may be zero. -/
theorem count_identity {u v : ℤ} (hn : 0 < n)
    (hu : 0 ≤ u) (h1 : 0 ≤ u + v) (h2 : 0 ≤ u + (n : ℤ) * v) :
    (u + v).toNat * n = u.toNat * (n-1) + (u + (n : ℤ) * v).toNat := by
  have h : (((u + v).toNat * n : ℕ) : ℤ) =
      ((u.toNat * (n-1) + (u + (n : ℤ) * v).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one,
      Int.toNat_of_nonneg h1, Int.toNat_of_nonneg hu, Int.toNat_of_nonneg h2]
    ring
  exact_mod_cast h

theorem mass_line (z : Sites r) (hn : 0 < n)
    (hu : ∀ i, 0 ≤ u i) (h1 : ∀ i, 0 ≤ step u v 1 i)
    (h2 : ∀ i, 0 ≤ step u v n i) (t : ℝ) :
    mass z (step u v 1) t ^ n = mass z u t ^ (n-1) * mass z (step u v n) t := by
  simp only [mass, ← prod_pow, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have one := h1 i
  rw [step, one_mul] at one
  rw [← pow_mul, ← pow_mul, ← pow_add, step, one_mul,
    count_identity hn (hu i) one (h2 i)]
  rfl

/-- Take the maximum at the middle point of the count line.
The two endpoint polynomials need not peak at the same argument. -/
theorem peak_line (z : Sites r) (hn : 0 < n)
    (hu : ∀ i, 0 ≤ u i) (h1 : ∀ i, 0 ≤ step u v 1 i)
    (h2 : ∀ i, 0 ≤ step u v n i) :
    peak z (step u v 1) ^ n ≤ peak z u ^ (n-1) * peak z (step u v n) := by
  obtain ⟨t,ht,he,_⟩ := mass_attained z (step u v 1)
  rw [he, mass_line z hn hu h1 h2]
  exact mul_le_mul (pow_le_pow_left₀ (mass_nonneg _ _ _) (below_peak _ _ ht) _)
    (below_peak _ _ ht) (mass_nonneg _ _ _) (pow_nonneg (peak_pos _ _).le _)

theorem cost_line (z : Sites r) (hscale : 0 ≤ scale) (hn : 0 < n)
    (hu : ∀ i, 0 ≤ u i) (h1 : ∀ i, 0 ≤ step u v 1 i)
    (h2 : ∀ i, 0 ≤ step u v n i) :
    (n : ℝ) * priceLog z scale (step u v 1) ≤
      ((n : ℝ)-1) * priceLog z scale u + priceLog z scale (step u v n) := by
  have h := Real.log_le_log (pow_pos (peak_pos _ _) _) (peak_line z hn hu h1 h2)
  rw [Real.log_mul (pow_pos (peak_pos _ _) _).ne' (peak_pos _ _).ne',
    Real.log_pow, Real.log_pow, Nat.cast_sub hn, Nat.cast_one] at h
  unfold priceLog
  linarith only [mul_le_mul_of_nonneg_left h hscale]

theorem complement_step (m u v : Vec r) (k : ℤ) :
    other m (step u v k) = step (other m u) (-v) k := by
  funext i
  simp only [other, step, Pi.neg_apply]
  ring

/-- The two-slot objective is convex on each integer line.
The second slot runs in the opposite direction. -/
theorem pair_convex (z : Sites r) (hscale : 0 ≤ scale) (m : Vec r) (q : ℤ) (j : Fin r) :
    ConvexRays (Domain m q j) (pairCost (priceLog z scale) m) := by
  intro u v n hn hu h1 h2
  have first := cost_line z hscale hn hu.1.nonneg h1.1.nonneg h2.1.nonneg
  have n1 := (swap_slots h1.1).nonneg
  have n2 := (swap_slots h2.1).nonneg
  rw [complement_step] at n1 n2
  have second := cost_line z hscale hn (swap_slots hu.1).nonneg n1 n2
  simp only [pairCost, complement_step]
  linarith only [first, second]

/-! ## When the exact answer is one -/

def Common (z : Sites r) (m x : Vec r) : Prop :=
  ∃ t ∈ interval, peak z x = mass z x t ∧ peak z (other m x) = mass z (other m x) t

/-- The exact minimum possible ratio is witnessed by a shared maximum. -/
theorem common_unit (hx : Allowed m q x) (h : Common z m x) : ratio z m x = 1 := by
  obtain ⟨t,ht,h1,h2⟩ := h
  apply le_antisymm _ (ratio_one_le z hx)
  rw [ratio, div_le_iff₀ (peak_pos _ _), one_mul, h1, h2, product_mass z hx]
  exact below_peak _ _ ht

theorem empty_common (z : Sites r) (m : Vec r) : Common z m 0 := by
  obtain ⟨t,ht,he,_⟩ := mass_attained z (other m 0)
  obtain ⟨_,_,hv,_⟩ := mass_attained z 0
  exact ⟨t,ht,by rw [hv]; simp [mass],he⟩

theorem equal_common (z : Sites r) (hx : x = other m x) : Common z m x := by
  obtain ⟨t,ht,he,_⟩ := mass_attained z x
  exact ⟨t,ht,he,by rw [← hx]; exact he⟩

theorem one_site (z : Sites 1) (m x : Vec 1) : Common z m x := by
  obtain ⟨t,ht,he,hmax⟩ := mass_attained z (fun _ => 1)
  have all (w : Vec 1) : peak z w = mass z w t := by
    obtain ⟨v,hv0,hv,_⟩ := mass_attained z w
    apply le_antisymm _ (below_peak z w ht)
    have le : ‖(v : ℂ) - z 0‖ ≤ ‖(t : ℂ) - z 0‖ := by
      have h := (hmax v hv0).trans_eq he
      simpa [mass, Fin.prod_univ_one] using h
    rw [hv]
    simp only [mass, Fin.prod_univ_one]
    exact pow_le_pow_left₀ (norm_nonneg _) le _
  exact ⟨t,ht,all _,all _⟩

/-- A shared maximum makes further subdivision unnecessary. -/
theorem unit_optimal (hx : Allowed m q x) (h : Common z m x) :
    ratio z m x = 1 ∧ ∀ y, Allowed m q y → ratio z m x ≤ ratio z m y := by
  rw [common_unit hx h]
  exact ⟨rfl,fun _ hy => ratio_one_le _ hy⟩

/-! ## Equivalence under reflection and exchange -/

section Reflection

open scoped ComplexConjugate

variable {σ : Equiv.Perm (Fin r)}

def permute (σ : Equiv.Perm (Fin r)) (x : Vec r) : Vec r := fun i => x (σ i)

/-- For sites stored in the upper half-plane, the coordinate
reflection acts by negative complex conjugation. -/
theorem reflect_mass (hz : ∀ i, z i = -conj (z (σ i))) (x : Vec r) (t : ℝ) :
    mass z (permute σ x) t = mass z x (-t) := by
  have h (i) : ‖(t : ℂ) - z i‖ = ‖((-t : ℝ) : ℂ) - z (σ i)‖ := by
    have e : (t : ℂ) - z i = -conj (((-t : ℝ) : ℂ) - z (σ i)) := by
      rw [hz i,map_sub,Complex.conj_ofReal,Complex.ofReal_neg]
      ring
    rw [e,norm_neg,Complex.norm_conj]
  simp only [mass,permute,h]
  exact Equiv.prod_comp σ (fun i => ‖((-t : ℝ) : ℂ) - z i‖ ^ (x i).toNat)

theorem reflect_peak (hz : ∀ i, z i = -conj (z (σ i))) (x : Vec r) :
    peak z (permute σ x) = peak z x := by
  have inside (t : ℝ) (ht : t ∈ interval) : -t ∈ interval := by
    obtain ⟨lo,hi⟩ := ht
    exact ⟨by linarith,by linarith⟩
  obtain ⟨t,ht,he,_⟩ := mass_attained z (permute σ x)
  obtain ⟨v,hv,ve,_⟩ := mass_attained z x
  apply le_antisymm
  · rw [he, reflect_mass hz]
    exact below_peak _ _ (inside t ht)
  · have h := below_peak z (permute σ x) (inside v hv)
    rwa [reflect_mass hz, neg_neg, ← ve] at h

theorem reflect_price (hz : ∀ i, z i = -conj (z (σ i)))
    (hm : ∀ i, m (σ i) = m i) (x : Vec r) (scale : ℝ) :
    pairCost (priceLog z scale) m (permute σ x) = pairCost (priceLog z scale) m x := by
  have h : other m (permute σ x) = permute σ (other m x) := by
    funext i
    simp only [other,permute,hm]
  simp only [pairCost,h,priceLog,reflect_peak hz]

end Reflection

/-! ## What an accepted lower or exact target implies -/

theorem price_order (z : Sites r) (hscale : 0 < scale) (hx : Allowed m q x)
    (hy : Allowed m q y) :
    pairCost (priceLog z scale) m x ≤ pairCost (priceLog z scale) m y ↔
      ratio z m x ≤ ratio z m y := by
  have h1 : 0 < ratio z m x := zero_lt_one.trans_le (ratio_one_le z hx)
  have h2 : 0 < ratio z m y := zero_lt_one.trans_le (ratio_one_le z hy)
  constructor
  · intro h
    apply (Real.log_le_log_iff h1 h2).mp
    apply (mul_le_mul_left hscale).mp
    rw [← ratio_identity, ← ratio_identity]
    exact sub_le_sub h le_rfl
  · intro h
    have ht := mul_le_mul_of_nonneg_left ((Real.log_le_log_iff h1 h2).mpr h) hscale.le
    rw [← ratio_identity, ← ratio_identity] at ht
    linarith only [ht]

/-- A tree whose target is the actual price of the chosen allocation
certifies an exact minimizer of the multiplicative norm ratio. -/
theorem exact_choice (hscale : 0 < scale) (hu : Allowed m q u)
    (hU : pairCost (priceLog z scale) m u ≤ U)
    (cert : Certified (Domain m q j) (pairCost (priceLog z scale) m) U
      (pairCost (priceLog z scale) m u) (fun _ => True)) :
    IsLeast {w : ℝ | ∃ x, Allowed m q x ∧ ratio z m x = w} (ratio z m u) := by
  refine ⟨⟨u,hu,rfl⟩,?_⟩
  rintro w ⟨x,hx,rfl⟩
  exact (price_order z hscale hu hx).mp
    (tree_floor cert (pair_convex _ hscale.le _ _ _) hU hx)

/-- The reported scale is 2^b units per natural logarithm. The output
contains the true optimum, and the incumbent differs from it in log
cost by no more than the certified width. -/
theorem minimum_bounds {lo hi B : ℝ} (hu : Allowed m q u) (hscale : 0 < scale)
    (hU : pairCost (priceLog z scale) m u ≤ U)
    (hlo : lo ≤ priceLog z scale m) (hhi : priceLog z scale m ≤ hi) (hb : B ≤ U)
    (cert : Certified (Domain m q j) (pairCost (priceLog z scale) m) U B (fun _ => True)) :
    ∃ x, Allowed m q x ∧ (∀ y, Allowed m q y → ratio z m x ≤ ratio z m y) ∧
      max 0 (B - hi) ≤ scale * Real.log (ratio z m x) ∧
      scale * Real.log (ratio z m x) ≤ scale * Real.log (ratio z m u) ∧
      scale * Real.log (ratio z m u) ≤ U - lo := by
  obtain ⟨x,hx,opt⟩ := minimum_exists (pairCost (priceLog z scale) m) hu
  obtain ⟨low,high,_⟩ := report cert (pair_convex z hscale.le _ _ _)
    (fun _ hv => base_price z hscale.le hv) hu hU hlo hhi hb
  refine ⟨x, hx, fun y hy => (price_order z hscale hx hy).mp (opt y hy), ?_⟩
  rw [← ratio_identity, ← ratio_identity]
  exact ⟨low x hx,sub_le_sub (opt _ hu) le_rfl,high⟩

theorem dyadic_scale {b p : ℕ} (h : p ≤ b) :
    (2 : ℝ)^b * ((2 : ℝ)^p)⁻¹ = (2 : ℝ)^(b-p) := by
  calc
    _ = ((2 : ℝ)^(b-p) * 2^p) * (2^p)⁻¹ := by
      rw [← pow_add, Nat.sub_add_cancel h]
    _ = _ := by rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- The width check ensures an additive error at most 2^(-p) on
the logarithm of the ratio for every feasible competing row. -/
theorem bit_guarantee {b p : ℕ} {lo hi B : ℝ} (hp : p ≤ b) (hu : Allowed m q u)
    (hU : pairCost (priceLog z (2^b)) m u ≤ U)
    (hlo : lo ≤ priceLog z (2^b) m) (hhi : priceLog z (2^b) m ≤ hi) (hb : B ≤ U)
    (cert : Certified (Domain m q j) (pairCost (priceLog z (2^b)) m) U B (fun _ => True))
    (width : (U : ℝ) - lo - max 0 (B - hi) ≤ 2^(b-p)) (hx : Allowed m q x) :
    Real.log (ratio z m u) - Real.log (ratio z m x) ≤ ((2 : ℝ)^p)⁻¹ := by
  have pos : 0 < (2:ℝ)^b := by positivity
  obtain ⟨low,high,_⟩ := report cert (pair_convex z pos.le _ _ _)
    (fun _ hv => base_price z pos.le hv) hu hU hlo hhi hb
  apply (mul_le_mul_left pos).mp
  rw [mul_sub, ← ratio_identity, ← ratio_identity, dyadic_scale hp]
  exact (sub_le_sub high (low _ hx)).trans width

/-! ## Endpoint tests independent of numerical precision -/

section Endpoints

theorem distance_square (z : ℂ) (t : ℝ) :
    ‖(t : ℂ) - z‖ ^ 2 = (t - z.re)^2 + z.im^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem interval_square {t : ℝ} (ht : t ∈ interval) : t^2 ≤ 1 := by
  have h : 0 ≤ (1 - t) * (t - -1) :=
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)
  linarith only [h]

theorem far_endpoint {w : ℂ} {t a : ℝ} (ht : t ∈ interval) (ha : a = -1 ∨ a = 1)
    (hs : a * w.re ≤ 0) : ‖(t : ℂ) - w‖ ≤ ‖(a : ℂ) - w‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [distance_square,distance_square]
  rcases ha with rfl | rfl
  · have h : 0 ≤ w.re := by linarith only [hs]
    linarith only [interval_square ht,mul_nonneg (sub_nonneg.mpr ht.1) h]
  · have h : w.re ≤ 0 := by linarith only [hs]
    linarith only [interval_square ht,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h]

/-- All sites on the same side of the imaginary axis share an
opposite maximizing endpoint. Sites on the axis allow either. -/
theorem one_sided {a : ℝ} (ha : a = -1 ∨ a = 1) (hs : ∀ j, a * (z j).re ≤ 0) (x : Vec r) :
    peak z x = mass z x a := by
  have hin : a ∈ interval := by rcases ha with rfl | rfl <;> constructor <;> norm_num
  obtain ⟨t,ht,hmax,_⟩ := mass_attained z x
  apply le_antisymm _ (below_peak _ _ hin)
  rw [hmax]
  exact prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (far_endpoint ht ha (hs i)) _)

/-- A reflected pair contributes a convex quadratic in t squared.
The stated threshold makes its value at either endpoint maximal. -/
theorem reflected_bound {w y : ℂ} {t a : ℝ} (ht : t ∈ interval) (ha : a = -1 ∨ a = 1)
    (hr : y.re = -w.re) (hi : y.im = w.im) (small : 2 * (w.re^2 - w.im^2) ≤ 1) :
    ‖(t : ℂ) - w‖ * ‖(t : ℂ) - y‖ ≤ ‖(a : ℂ) - w‖ * ‖(a : ℂ) - y‖ := by
  have formula (v : ℝ) : (‖(v:ℂ) - w‖ * ‖(v:ℂ) - y‖)^2 =
      (v^2)^2 - 2 * (w.re^2 - w.im^2) * v^2 + (w.re^2 + w.im^2)^2 := by
    rw [mul_pow,distance_square,distance_square,hr,hi]
    ring
  have h2 : a^2 = 1 := by rcases ha with rfl | rfl <;> norm_num
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [formula,formula,h2]
  have hn : 0 ≤ 1 + t^2 - 2 * (w.re^2 - w.im^2) := by linarith only [small,sq_nonneg t]
  linarith only [mul_nonneg (sub_nonneg.mpr (interval_square ht)) hn]

/-- Match opposite factors before estimating the remaining powers.
The majority site chooses the endpoint. -/
theorem reflected_powers {w y : ℂ} {t a : ℝ} {i j : ℕ}
    (ht : t ∈ interval) (ha : a = -1 ∨ a = 1) (hs : a * w.re ≤ 0)
    (hr : y.re = -w.re) (hi : y.im = w.im) (small : 2 * (w.re^2 - w.im^2) ≤ 1)
    (count : j ≤ i) :
    ‖(t : ℂ) - w‖^i * ‖(t : ℂ) - y‖^j ≤ ‖(a : ℂ) - w‖^i * ‖(a : ℂ) - y‖^j := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (far_endpoint ht ha hs) (i-j)
  have h2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (reflected_bound ht ha hr hi small) j
  have p := mul_le_mul h1 h2 (by positivity) (by positivity)
  rwa [mul_pow,mul_pow,← mul_assoc,← mul_assoc,← pow_add,← pow_add,
    Nat.sub_add_cancel count] at p

theorem flip_endpoint {w y : ℂ} (hr : y.re = -w.re) (hi : y.im = w.im) :
    ‖((-1 : ℝ) : ℂ) - y‖ = ‖((1 : ℝ) : ℂ) - w‖ := by
  have e : ‖((-1 : ℝ) : ℂ) - y‖ ^ 2 = ‖((1 : ℝ) : ℂ) - w‖ ^ 2 := by
    rw [distance_square,distance_square,hr,hi]
    ring
  exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) e.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) e.ge)

structure Mirror (z : Sites 2) : Prop where
  left : (z 0).re ≤ 0
  real : (z 1).re = -(z 0).re
  imag : (z 1).im = (z 0).im
  threshold : 2 * ((z 0).re^2 - (z 0).im^2) ≤ 1

theorem mirror_peak {z : Sites 2} (hz : Mirror z) (x : Vec 2) :
    peak z x = ‖((1 : ℝ) : ℂ) - z 0‖ ^ (max (x 0) (x 1)).toNat *
      ‖((1 : ℝ) : ℂ) - z 1‖ ^ (min (x 0) (x 1)).toNat := by
  obtain ⟨t,ht,att,_⟩ := mass_attained z x
  have hr : (z 0).re = -(z 1).re := by rw [hz.real,neg_neg]
  have hi : (z 0).im = (z 1).im := hz.imag.symm
  have he : 2 * ((z 1).re^2 - (z 1).im^2) ≤ 1 := by
    rw [hz.real,hz.imag,neg_sq]
    exact hz.threshold
  rcases le_total (x 1) (x 0) with h | h
  · rw [max_eq_left h,min_eq_right h]
    apply le_antisymm
    · rw [att,mass,Fin.prod_univ_two]
      exact reflected_powers ht (Or.inr rfl) (by simpa using hz.left)
        hz.real hz.imag hz.threshold (by omega)
    · simpa only [mass,Fin.prod_univ_two] using below_peak z x
        (show (1:ℝ) ∈ interval by constructor <;> norm_num)
  · rw [max_eq_right h,min_eq_left h,← flip_endpoint hz.real hz.imag,← flip_endpoint hr hi,
      mul_comm]
    apply le_antisymm
    · rw [att,mass,Fin.prod_univ_two,mul_comm,mul_comm _ (‖((-1 : ℝ) : ℂ) - z 1‖ ^ _)]
      exact reflected_powers ht (Or.inl rfl) (by rw [hz.real]; linarith only [hz.left])
        hr hi he (by omega)
    · simpa only [mass,Fin.prod_univ_two] using below_peak z x
        (show (-1:ℝ) ∈ interval by constructor <;> norm_num)

end Endpoints

/-- The largest possible ratio of the two distances in the
endpoint regime is 3 + 2 sqrt(2). This algebraic estimate uses
the defining equation for sqrt(2). -/
theorem endpoint_factor {a b s : ℝ} (hs : s^2 = 2) (hp : 0 < s)
    (threshold : 2 * (a^2-b^2) ≤ 1) :
    (1+a)^2 + b^2 ≤ (3+2*s)^2 * ((1-a)^2+b^2) := by
  have scaled : (s*a)^2 = 2 * a^2 := by rw [mul_pow,hs]
  have hn : 0 ≤ 2*(1+a^2+b^2) - 3*s*a := by
    rcases le_total (s*a) 1 with h | h
    · have p : 0 ≤ (s*a - 1) * (s*a - 2) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith only [h]) (by linarith only [h])
      linarith only [scaled,p,sq_nonneg b]
    · have p : 0 ≤ (s*a - 1) * (2*s*a - 1) :=
        mul_nonneg (by linarith only [h]) (by linarith only [h])
      linarith only [scaled,p,threshold]
  have identity : (3+2*s)^2 * ((1-a)^2+b^2) - ((1+a)^2+b^2) =
      2*s*(3+2*s) * (2*(1+a^2+b^2) - 3*s*a) +
      (s^2-2) * (-4*(1+a^2+b^2)+(10+12*s)*a) := by ring
  rw [← sub_nonneg,identity,hs,sub_self,zero_mul,add_zero]
  exact mul_nonneg (by positivity) hn

theorem mirror_base {z : Sites 2} (hz : Mirror z) :
    ‖((1 : ℝ) : ℂ) - z 0‖ ≤ (3+2*Real.sqrt 2) * ‖((1 : ℝ) : ℂ) - z 1‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [mul_pow,distance_square,distance_square,hz.real,hz.imag]
  have h := endpoint_factor (a := -(z 0).re) (b := (z 0).im)
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by rw [neg_sq]; exact hz.threshold)
  simpa only [sub_eq_add_neg,neg_neg] using h

/-! ## Certifying a maximizing endpoint even when it ties

Expand a small primitive row into a list of sites, with repetitions.
The following are unnormalized Bernstein coefficients. The program
can compute the same sums by multiplying short coefficient lists.
-/

section Subdivision

abbrev Branch (n : ℕ) := Fin n → Fin 3

def orderSum (f : Branch n) : ℕ := ∑ i, (f i).val

def quadratic (z : ℂ) (l r : ℝ) (a : Fin 3) : ℝ :=
  if a = 0 then (l - z.re)^2 + z.im^2
  else if a = 1 then 2*((l - z.re)*(r - z.re) + z.im^2)
  else (r - z.re)^2 + z.im^2

def control (w : Sites n) (l r : ℝ) (j : ℕ) : ℝ :=
  ∑ f : Branch n, if orderSum f = j then ∏ i, quadratic (w i) l r (f i) else 0

def BoundedCell (w : Sites n) (l r upper : ℝ) : Prop :=
  ∀ j ≤ 2*n, control w l r j ≤ ((2*n).choose j : ℝ) * upper

theorem list_of_counts (z : Sites r) (x : Vec r) :
    ∃ n, ∃ w : Sites n, ∀ t : ℝ, mass z x t = ∏ i, ‖(t : ℂ) - w i‖ := by
  let J := Σ i, Fin (x i).toNat
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,fun k => z (e.symm k).1,?_⟩
  intro t
  rw [← Equiv.prod_comp e, Fintype.prod_sigma]
  simp [mass]

theorem quadratic_expansion (z : ℂ) (l r t : ℝ) :
    ‖(((1-t)*l+t*r : ℝ) : ℂ) - z‖^2 =
      ∑ a : Fin 3, quadratic z l r a * t^a.val * (1-t)^(2-a.val) := by
  rw [distance_square,Fin.sum_univ_three]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [quadratic,h20,h21]
  ring

theorem complement_sum (f : Branch n) :
    (∑ i, (2 - (f i).val : ℕ)) + orderSum f = 2*n := by
  rw [orderSum,← sum_add_distrib]
  have one (i) : 2 - (f i).val + (f i).val = 2 :=
    Nat.sub_add_cancel (by have := (f i).isLt; omega)
  simp only [one,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]

theorem product_expansion (w : Sites n) (l r t : ℝ) :
    (∏ i, ‖(((1-t)*l+t*r : ℝ) : ℂ) - w i‖)^2 =
    ∑ j ∈ range (2*n+1), control w l r j * t^j * (1-t)^(2*n-j) := by
  rw [← prod_pow]
  simp only [quadratic_expansion]
  rw [Fintype.prod_sum]
  simp only [control,sum_mul]
  rw [sum_comm (s := range (2*n+1)) (t := univ)]
  apply sum_congr rfl
  intro f _
  have hi := complement_sum f
  rw [sum_eq_single (orderSum f)]
  · rw [if_pos rfl,prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,
      show (∑ i, (2 - (f i).val : ℕ)) = 2*n - orderSum f by omega]
    rfl
  · intro j _ hj
    rw [if_neg (Ne.symm hj),zero_mul,zero_mul]
  · intro hj
    exact (hj (mem_range.mpr (by omega))).elim

theorem cell_bound {w : Sites n} {l r t upper : ℝ}
    (bound : BoundedCell w l r upper) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∏ i, ‖(((1-t)*l+t*r : ℝ) : ℂ) - w i‖)^2 ≤ upper := by
  rw [product_expansion]
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr hu
  calc
    _ ≤ ∑ j ∈ range (2*n+1), t^j * (1-t)^(2*n-j) * ((2*n).choose j : ℝ) * upper := by
      apply sum_le_sum
      intro j hj
      have h := bound j (Nat.le_of_lt_succ (mem_range.mp hj))
      linarith only [mul_le_mul_of_nonneg_right h
        (show 0 ≤ t^j * (1-t)^(2*n-j) by positivity)]
    _ = upper := by
      rw [← sum_mul,← add_pow,show t + (1-t) = 1 by ring,one_pow,one_mul]

/-- The cells need not be disjoint. They need only cover the
interval and pass the coefficient test against the same endpoint. -/
theorem endpoint_from_cells {w : Sites n} {e : ℝ} (he : e ∈ interval)
    (factors : ∀ t : ℝ, mass z x t = ∏ i, ‖(t : ℂ) - w i‖)
    (cover : ∀ t ∈ interval, ∃ l r u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ t = (1-u)*l + u*r ∧
      BoundedCell w l r (mass z x e ^ 2)) : peak z x = mass z x e := by
  obtain ⟨t,ht,eq,_⟩ := mass_attained z x
  obtain ⟨l,r,u,hu,hu',point,h⟩ := cover t ht
  apply le_antisymm _ (below_peak _ _ he)
  rw [eq,point,factors]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mass_nonneg _ _ _) (cell_bound h hu hu')

end Subdivision

/-! ## More than two slots

There are h+1 slots and l sites. The first h rows are stored in one
integer vector. The last row is determined by subtraction. The
formula e(i,j) = j + l*i is the canonical row-major ordering.
The proofs work with any bijective indexing of these positions.
-/

section Tables

variable {h l : ℕ}

abbrev Layout (h l r : ℕ) := (Fin h × Fin l) ≃ Fin r
abbrev Table (h l : ℕ) := Fin (h+1) → Vec l

def rowMajor (h l : ℕ) : Layout h l (h*l) := finProdFinEquiv

def head (e : Layout h l r) (x : Vec r) (i : Fin h) : Vec l :=
  fun j => x (e (i,j))

def rest (e : Layout h l r) (m : Vec l) (x : Vec r) : Vec l :=
  fun j => m j - ∑ i, head e x i j

def unpack (e : Layout h l r) (m : Vec l) (x : Vec r) : Table h l :=
  Fin.snoc (head e x) (rest e m x)

def pack (e : Layout h l r) (T : Table h l) : Vec r :=
  fun i => T (e.symm i).1.castSucc (e.symm i).2

def total (T : Table h l) : Vec l := fun j => ∑ i, T i j

def ValidTable (T : Table h l) : Prop := ∀ i j, 0 ≤ T i j

def tablePrice (f : Cost l) (T : Table h l) : ℝ := ∑ i, f (T i)

def objective (e : Layout h l r) (f : Cost l) (m : Vec l) : Cost r :=
  fun x => tablePrice f (unpack e m x)

variable {e : Layout h l r} {M : Vec l} {T : Table h l}

/-- Each site supplies one finite upper bound for every one of its
stored counts. The residual slot is included in the argument. -/
theorem individual_cap (ht : ValidTable T) (hs : total T = M) (i j) : T i j ≤ M j := by
  exact (single_le_sum (f := fun k => T k j)
    (fun k _ => ht k j) (mem_univ i)).trans_eq (congrFun hs j)

theorem sum_degrees (hs : total T = M) : ∑ i, card (T i) = card M := by
  rw [← hs]
  simp only [card,total]
  rw [sum_comm]

theorem unpack_sum (e : Layout h l r) (M : Vec l) (x : Vec r) :
    total (unpack e M x) = M := by
  funext j
  rw [total,Fin.sum_univ_castSucc]
  simp only [unpack,Fin.snoc_castSucc,Fin.snoc_last,rest]
  ring

theorem pack_inverse (e : Layout h l r) (ht : total T = M) : unpack e M (pack e T) = T := by
  have pre (i : Fin h) : head e (pack e T) i = T i.castSucc := by
    funext j
    simp [head,pack]
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [unpack,Fin.snoc_last]
    funext j
    have h1 : M j = ∑ i, T i j := (congrFun ht j).symm
    rw [Fin.sum_univ_castSucc] at h1
    simp only [rest,pre,h1]
    ring
  | cast i => rw [unpack,Fin.snoc_castSucc,pre]

theorem heads_nonnegative (ht : ValidTable (unpack e M x)) : ∀ j, 0 ≤ x j := by
  intro j
  obtain ⟨⟨i,t⟩,rfl⟩ := e.surjective j
  simpa only [unpack,Fin.snoc_castSucc,head] using ht i.castSucc t

theorem residual_degree (e : Layout h l r) (M : Vec l) (x : Vec r) :
    card (rest e M x) = card M - card x := by
  have h : card x = ∑ i, ∑ j, head e x i j := by
    rw [card, ← Equiv.sum_comp e x, Fintype.sum_prod_type]
    rfl
  rw [h]
  simp only [card,rest,sum_sub_distrib]
  rw [sum_comm (f := fun j i => head e x i j)]

/-- Encode a tuple of test values by subtracting the coefficients
of the final slot from all of the preceding rows. -/
def flatCoeff (e : Layout h l r) (C : Table h l) : Vec r :=
  fun i => C (e.symm i).1.castSucc (e.symm i).2 - C (Fin.last h) (e.symm i).2

def flatPrice (e : Layout h l r) (M : Vec l) (C : Table h l) (s U : ℤ) : Row r :=
  ⟨flatCoeff e C, s * U - 1 - dot (C (Fin.last h)) M⟩

theorem flat_identity (e : Layout h l r) (M : Vec l) (C : Table h l) (x : Vec r) :
    (∑ i, dot (C i) (unpack e M x i)) = dot (flatCoeff e C) x + dot (C (Fin.last h)) M := by
  have h1 : dot (flatCoeff e C) x =
      (∑ i : Fin h, dot (C i.castSucc) (head e x i)) -
      ∑ i : Fin h, dot (C (Fin.last h)) (head e x i) := by
    rw [dot, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [flatCoeff,e.symm_apply_apply,sub_mul,sum_sub_distrib,head,dot]
  have h2 : dot (C (Fin.last h)) (rest e M x) =
      dot (C (Fin.last h)) M - ∑ i : Fin h, dot (C (Fin.last h)) (head e x i) := by
    simp only [dot,rest,mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm (f := fun j i => C (Fin.last h) j * head e x i j)]
  rw [Fin.sum_univ_castSucc,h1]
  simp only [unpack,Fin.snoc_last,Fin.snoc_castSucc,h2]
  ring

theorem flat_valid {C : Table h l} {s : ℤ} {f : Cost l}
    (ht : ValidTable (unpack e M x)) (hs : 0 < s)
    (tests : ∀ i, Test M f s (C i))
    (better : objective e f M x < U) :
    Holds (flatPrice e M C s U) x := by
  have le := individual_cap ht (unpack_sum e M x)
  have h1 := sum_le_sum (s := univ) fun i _ => tests i _ (ht i) (le i)
  rw [← Int.cast_sum, ← mul_sum, flat_identity] at h1
  have h2 := strict_integer hs h1 better
  change dot (flatCoeff e C) x ≤ s * U - 1 - dot (C (Fin.last h)) M
  omega

theorem flat_discount (e : Layout h l r) (M : Vec l) (C : Table h l) (s U h0 : ℤ) :
    reducePrice (flatPrice e M C s U) (s*h0) = flatPrice e M C s (U-h0) := by
  simp only [reducePrice,flatPrice]
  congr 1
  ring

/-- A one-dimensional change of the stored variables induces a
one-dimensional change on every row, including the complement. -/
theorem unpack_step (e : Layout h l r) (M : Vec l) (x v : Vec r) (t : ℤ) (i : Fin (h+1)) :
    unpack e M (step x v t) i = step (unpack e M x i) (unpack e 0 v i) t := by
  induction i using Fin.lastCases with
  | last =>
    funext j
    simp only [unpack,Fin.snoc_last,rest,head,step,Pi.zero_apply,sum_add_distrib,← mul_sum]
    ring
  | cast i =>
    simp only [unpack,Fin.snoc_castSucc]
    rfl

/-! ## Why a fresh price excludes the current sample

The point reported for one row supplies two different enclosures.
One belongs to the cost oracle. The other bounds the logarithm
of each individual distance at the finer precision used for cuts.
-/

def Contact (z : Sites l) (scale : ℝ) (s : ℤ) (x c : Vec l) (lo : ℝ) : Prop :=
  ∃ t ∈ interval, (∀ j, (t : ℂ) ≠ z j) ∧
    (∀ j, (c j : ℝ) ≤ (s : ℝ) * scale * Real.log ‖(t : ℂ) - z j‖) ∧
    (∀ j, (s : ℝ) * scale * Real.log ‖(t : ℂ) - z j‖ ≤ c j + 2) ∧
    lo ≤ scale * Real.log (mass z x t)

section Samples

variable {z : Sites l} {C : Table h l} {lo : Fin (h+1) → ℝ} {L : ℤ}

theorem sample_valid (ht : ValidTable (unpack e M x)) (hs : 0 < s)
    (hscale : 0 ≤ scale) (tests : ∀ i, Contact z scale s (T i) (C i) (lo i))
    (improve : objective e (priceLog z scale) M x < U) :
    Holds (flatPrice e M C s U) x := by
  apply flat_valid ht hs _ improve
  intro i
  obtain ⟨t,ht,avoid,coords,_,_⟩ := tests i
  exact probe_valid ⟨t,ht,avoid,coords⟩ hs hscale M

/-- The incumbent need only be as good as the upper bound at the
sample. The width loss occurs once. The extra error is twice the
total number of factors, in the finer units of the test. -/
theorem sample_gap (ht : ValidTable T) (sum : total T = M) (hs : 0 < s)
    (tests : ∀ i, Contact z scale s (T i) (C i) (lo i))
    (width : (U : ℝ) - ∑ i, lo i ≤ 2 * (L : ℝ)) :
    s * (U - 2 * L) ≤ (∑ i, dot (C i) (T i)) + 2 * card M := by
  have ps : 0 ≤ (s : ℝ) := Int.cast_nonneg.mpr hs.le
  have one (i) : (s : ℝ) * lo i ≤ ((dot (C i) (T i) + 2 * card (T i) : ℤ) : ℝ) := by
    obtain ⟨t,_,avoid,_,upper,low⟩ := tests i
    have h1 := mul_le_mul_of_nonneg_left low ps
    rw [← mul_assoc] at h1
    exact h1.trans (point_upper (ht i) avoid upper)
  have combined := sum_le_sum (s := univ) fun i _ => one i
  rw [← mul_sum,← Int.cast_sum,sum_add_distrib,← mul_sum,sum_degrees sum] at combined
  have h2 : (s : ℝ) * ((U : ℝ) - 2 * L) ≤
      ((((∑ i, dot (C i) (T i)) + 2 * card M) : ℤ) : ℝ) := by
    exact (mul_le_mul_of_nonneg_left (by linarith only [width]) ps).trans combined
  exact_mod_cast h2

/-- Margin 2L + 1 already suffices whenever the refinement factor
is at least twice the total degree. A margin of 4L therefore also
works for any positive L. -/
theorem sample_excluded {margin : ℤ} (ht : ValidTable (unpack e M x)) (hs : 0 < s)
    (tests : ∀ i, Contact z scale s (unpack e M x i) (C i) (lo i))
    (width : (U : ℝ) - ∑ i, lo i ≤ 2 * (L : ℝ))
    (fine : 2 * card M ≤ s) (enough : 2*L + 1 ≤ margin) :
    ¬ Holds (flatPrice e M C s (U-margin)) x := by
  have gap := sample_gap ht (unpack_sum e M x) hs tests width
  rw [flat_identity] at gap
  intro held
  change dot (flatCoeff e C) x ≤ s * (U-margin) - 1 - dot (C (Fin.last h)) M at held
  linarith only [gap,fine,held,mul_le_mul_of_nonneg_left enough hs.le]

end Samples

/-- Sorted anchor counts can always be obtained by permuting slots.
We maximize the sum of count times rank. An inversion would improve it. -/
theorem sort_slots (T : Table h l) (j : Fin l) :
    ∃ σ : Equiv.Perm (Fin (h+1)), Monotone (fun i => T (σ i) j) := by
  let W := fun (σ : Equiv.Perm (Fin (h+1))) (i : Fin (h+1)) =>
    (i.val : ℤ) * T (σ i) j
  obtain ⟨σ,_,best⟩ := exists_max_image univ (fun σ => ∑ i, W σ i) univ_nonempty
  refine ⟨σ, ?_⟩
  intro a b hab
  by_contra! bad
  have hne : a ≠ b := by
    rintro rfl
    exact (lt_irrefl _) bad
  let τ := (Equiv.swap a b).trans σ
  have one (i) : W τ i - W σ i =
      (if i = a then (a.val : ℤ) * (T (σ b) j - T (σ a) j) else 0) +
      (if i = b then (b.val : ℤ) * (T (σ a) j - T (σ b) j) else 0) := by
    by_cases ha : i = a
    · subst i; simp [W,τ,hne,mul_sub]
    by_cases hb : i = b
    · subst i; simp [W,τ,hne.symm,mul_sub]
    simp [W,τ,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]
  have diff : (∑ i, (W τ i - W σ i)) =
      (a.val : ℤ) * (T (σ b) j - T (σ a) j) +
      (b.val : ℤ) * (T (σ a) j - T (σ b) j) := by
    simp only [one,sum_add_distrib]
    simp
  rw [sum_sub_distrib] at diff
  have lt : (a.val : ℤ) < b.val := by
    have lt : a < b := lt_of_le_of_ne hab hne
    exact_mod_cast (show a.val < b.val from lt)
  linarith only [best τ (mem_univ _),diff,mul_pos (sub_pos.mpr lt) (sub_pos.mpr bad)]

/-- The anchor bound uses the number of remaining slots, including
this one. It also explains why a zero upper bound fixes a coordinate. -/
theorem sorted_cap (ht : ValidTable T) (sum : total T = M) (j : Fin l)
    (hs : Monotone (fun i => T i j)) (i : Fin (h+1)) :
    T i j ≤ M j / ((h + 1 - i.val : ℕ) : ℤ) := by
  have lim := i.isLt
  rw [Int.le_ediv_iff_mul_le (by omega : (0 : ℤ) < ((h + 1 - i.val : ℕ) : ℤ))]
  calc
    _ = ∑ _ ∈ Ici i, T i j := by
      rw [sum_const,nsmul_eq_mul,Fin.card_Ici,mul_comm]
    _ ≤ ∑ k ∈ Ici i, T k j :=
      sum_le_sum fun k hk => hs (mem_Ici.mp hk)
    _ ≤ ∑ k, T k j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => ht k j)
    _ = M j := congrFun sum j

def Legal (M : Vec l) (cap : Table h l → Prop) (T : Table h l) : Prop :=
  ValidTable T ∧ total T = M ∧ cap T

def Symmetric (cap : Table h l → Prop) : Prop :=
  ∀ T, cap T → ∀ σ : Equiv.Perm (Fin (h+1)), cap (T ∘ σ)

def Restricted (e : Layout h l r) (M : Vec l) (cap : Table h l → Prop)
    (anchor : Option (Fin l)) (x : Vec r) : Prop :=
  Legal M cap (unpack e M x) ∧ ∀ j, anchor = some j →
    Monotone (fun i => unpack e M x i j) ∧
    ∀ i, unpack e M x i j ≤ M j / ((h + 1 - i.val : ℕ) : ℤ)

theorem permute_price (T : Table h l) (f : Cost l) (σ : Equiv.Perm (Fin (h+1))) :
    tablePrice f (T ∘ σ) = tablePrice f T :=
  Equiv.sum_comp σ (fun i => f (T i))

theorem permute_legal {cap : Table h l → Prop} (hc : Symmetric cap)
    (ht : Legal M cap T) (σ : Equiv.Perm (Fin (h+1))) : Legal M cap (T ∘ σ) := by
  refine ⟨fun i j => ht.1 (σ i) j,?_,hc _ ht.2.2 σ⟩
  funext j
  exact (Equiv.sum_comp σ (fun i => T i j)).trans (congrFun ht.2.1 j)

theorem cap_symmetric (q : ℤ) :
    Symmetric (fun T : Table h l => ∀ i, card (T i) ≤ q) :=
  fun _ ht σ i => ht (σ i)

/-- If the prescribed degrees differ one takes no anchor. Equal
prescribed degrees permit sorting just as a common upper cap does. -/
theorem prescribed_symmetric (q : ℤ) :
    Symmetric (fun T : Table h l => ∀ i, card (T i) = q) :=
  fun _ ht σ i => ht (σ i)

/-- Every original table can be represented by stored coordinates
with the same objective. Set the anchor to none when slots have
different prescribed degrees. -/
theorem reduce_table (e : Layout h l r) (f : Cost l) {cap : Table h l → Prop}
    {anchor : Option (Fin l)} (hs : ∀ j, anchor = some j → Symmetric cap)
    (ht : Legal M cap T) :
    ∃ x : Vec r, Restricted e M cap anchor x ∧ objective e f M x = tablePrice f T := by
  cases anchor with
  | none =>
    refine ⟨pack e T,?_⟩
    rw [Restricted,objective,pack_inverse e ht.2.1]
    exact ⟨⟨ht,by simp⟩, rfl⟩
  | some j =>
    obtain ⟨σ,ordered⟩ := sort_slots T j
    have hp := permute_legal (hs j rfl) ht σ
    refine ⟨pack e (T ∘ σ),?_⟩
    rw [Restricted,objective,pack_inverse e hp.2.1]
    refine ⟨⟨hp,?_⟩,permute_price T f σ⟩
    intro j' hj
    cases hj
    exact ⟨ordered, sorted_cap hp.1 hp.2.1 j ordered⟩

/-! ## Continuous objectives with several slots -/

variable {Z : Sites l} {cap : Table h l → Prop} {anchor : Option (Fin l)}

/-- Every probe is evaluated at a single point for its own slot.
Different slots may use different points. -/
theorem table_probe {s : ℤ} {C : Table h l} (hs : 0 < s) (hscale : 0 ≤ scale)
    (tests : ∀ i, Probe Z scale s (C i)) :
    Implied (Restricted e M cap anchor) P (objective e (priceLog Z scale) M) U
      (flatPrice e M C s U) := by
  intro x hx _ improve
  exact flat_valid hx.1.1 hs (fun i => probe_valid (tests i) hs hscale M) improve

/-- The extrapolation rule is valid in every direction of the
flattened count space, including simultaneous changes in all slots. -/
theorem table_convex (Z : Sites l) (hscale : 0 ≤ scale) :
    ConvexRays (Restricted e M cap anchor) (objective e (priceLog Z scale) M) := by
  intro u v n hn hu h1 h2
  have one (i : Fin (h+1)) :
      (n : ℝ) * priceLog Z scale (unpack e M (step u v 1) i) ≤
      ((n : ℝ)-1) * priceLog Z scale (unpack e M u i) +
      priceLog Z scale (unpack e M (step u v n) i) := by
    rw [unpack_step, unpack_step e M u v n]
    exact cost_line Z hscale hn (hu.1.1 i)
      (by rw [← unpack_step]; exact h1.1.1 i) (by rw [← unpack_step]; exact h2.1.1 i)
  have summed := sum_le_sum (s := univ) fun i _ => one i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at summed
  exact summed

theorem total_nonnegative (ht : ValidTable T) (hs : total T = M) (j : Fin l) : 0 ≤ M j := by
  rw [← hs,total]
  exact sum_nonneg fun i _ => ht i j

/-- The product of all row polynomials at every point equals the
input product. Zero-degree rows have value one. -/
theorem table_product (Z : Sites l) (ht : ValidTable T) (hs : total T = M) (t : ℝ) :
    (∏ i, amplitude Z (T i) t) = amplitude Z M t := by
  simp only [amplitude]
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  have hsum : (∑ i, (T i j).toNat) = (M j).toNat := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum,Int.toNat_of_nonneg (total_nonnegative ht hs j)]
    exact (sum_congr rfl fun i _ => Int.toNat_of_nonneg (ht i j)).trans (congrFun hs j)
  rw [prod_pow_eq_pow_sum,hsum]

theorem table_mass (Z : Sites l) (ht : ValidTable T) (hs : total T = M) (t : ℝ) :
    (∏ i, mass Z (T i) t) = mass Z M t := by
  simpa only [norm_prod,amplitude_norm] using congrArg (fun w : ℂ => ‖w‖)
    (table_product Z ht hs t)

def tableRatio (Z : Sites l) (M : Vec l) (T : Table h l) : ℝ :=
  (∏ i, peak Z (T i)) / peak Z M

theorem table_one_le (Z : Sites l) (ht : ValidTable T) (hs : total T = M) :
    1 ≤ tableRatio Z M T := by
  obtain ⟨t,ht',he,_⟩ := mass_attained Z M
  rw [tableRatio,le_div_iff₀ (peak_pos _ _),one_mul,he,← table_mass Z ht hs]
  exact prod_le_prod (fun _ _ => mass_nonneg _ _ _) (fun _ _ => below_peak _ _ ht')

theorem table_identity (Z : Sites l) (M : Vec l) (T : Table h l) (scale : ℝ) :
    tablePrice (priceLog Z scale) T - priceLog Z scale M =
      scale * Real.log (tableRatio Z M T) := by
  have hn (i) (_ : i ∈ univ) := (peak_pos Z (T i)).ne'
  rw [tableRatio,Real.log_div (prod_ne_zero_iff.mpr hn) (peak_pos _ _).ne',Real.log_prod]
  · simp only [tablePrice,priceLog,mul_sub,mul_sum]
  · exact hn

/-- An allocation has at most min(k,n) nonempty slots. Rather
than count them, bound each width by two and also by twice the
degree. Empty rows must be returned exactly. -/
theorem table_width {lo hi : Fin (h+1) → ℝ} {f : Cost l}
    (ht : ValidTable T) (hs : total T = M)
    (low : ∀ i, lo i ≤ f (T i)) (high : ∀ i, f (T i) ≤ hi i)
    (width : ∀ i, hi i - lo i ≤ 2) (empty : ∀ i, card (T i) = 0 → hi i = lo i) :
    (∑ i, lo i) ≤ tablePrice f T ∧ tablePrice f T ≤ (∑ i, hi i) ∧
      (∑ i, hi i) - (∑ i, lo i) ≤ 2 * min ((h+1 : ℕ) : ℝ) (card M : ℝ) := by
  refine ⟨sum_le_sum fun i _ => low i, sum_le_sum fun i _ => high i, ?_⟩
  have deg (i) : hi i - lo i ≤ 2 * (card (T i) : ℝ) := by
    have h1 : 0 ≤ card (T i) := sum_nonneg fun j _ => ht i j
    by_cases he : card (T i) = 0
    · rw [empty i he,sub_self,he,Int.cast_zero,mul_zero]
    have h2 : (1 : ℝ) ≤ card (T i) := by exact_mod_cast (show 1 ≤ card (T i) by omega)
    linarith only [width i,h2]
  rw [← sum_sub_distrib]
  rcases le_total ((h+1 : ℕ) : ℝ) (card M : ℝ) with hl | hr
  · rw [min_eq_left hl]
    have hsum := sum_le_sum (s := univ) fun i _ => width i
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using hsum
  · rw [min_eq_right hr]
    have hsum := sum_le_sum (s := univ) fun i _ => deg i
    rwa [← mul_sum, ← Int.cast_sum, sum_degrees hs] at hsum

/-- A primitive step changes at least one stored count. Hence even
the longer feasible half of the line has length at most n. -/
theorem table_length {d : ℕ} {cap : Table h l → Prop} {anchor : Option (Fin l)}
    (hp : Primitive v) (len : Extent (Restricted e M cap anchor) u v d) :
    (d : ℤ) ≤ card M := by
  apply bounded_extent hp len (fun _ hx => heads_nonnegative hx.1.1)
  intro x hx a
  obtain ⟨⟨i,j⟩,hpair⟩ := e.surjective a
  have lim := individual_cap hx.1.1 hx.1.2.1 i.castSucc j
  have hm : M j ≤ card M := single_le_sum (f := M)
    (fun k _ => total_nonnegative hx.1.1 hx.1.2.1 k) (mem_univ j)
  simpa only [unpack,Fin.snoc_castSucc,head,hpair] using lim.trans hm

/-! ## Capacity and prescribed row degrees -/

/-- The final degree equation follows from the first h equations
and the total number of factors. -/
theorem last_degree {d : Vec (h+1)} (ht : total T = M) (hd : card d = card M)
    (first : ∀ i : Fin h, card (T i.castSucc) = d i.castSucc) :
    ∀ i, card (T i) = d i := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    have h1 := sum_degrees ht
    rw [Fin.sum_univ_castSucc, sum_congr rfl (fun i _ => first i)] at h1
    rw [card, Fin.sum_univ_castSucc] at hd
    exact add_left_cancel (h1.trans hd.symm)
  | cast i => exact first i

theorem full_capacity (ht : total T = M) (bounds : ∀ i, card (T i) ≤ q)
    (full : card M = ((h+1 : ℕ) : ℤ) * q) : ∀ i, card (T i) = q := by
  have sum : (∑ i, (q - card (T i))) = 0 := by
    rw [sum_sub_distrib,sum_degrees ht,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,full,sub_self]
  intro i
  have h1 : q - card (T i) ≤ ∑ j, (q - card (T j)) :=
    single_le_sum (f := fun j => q - card (T j))
      (fun j _ => sub_nonneg.mpr (bounds j)) (mem_univ _)
  have h2 := bounds i
  omega

/-- Given nonnegative multiplicities and prescribed degrees, one
can fill the final row and continue inductively on the remainder. -/
theorem prescribed_exists {d : Vec (h+1)} (hm : ∀ j, 0 ≤ M j) (hd : ∀ i, 0 ≤ d i)
    (match_sum : card d = card M) :
    ∃ T, Legal M (fun T : Table h l => ∀ i, card (T i) = d i) T := by
  induction h generalizing M with
  | zero =>
    refine ⟨fun _ => M,fun _ => hm,?_,?_⟩
    · funext j
      simp [total,Fin.sum_univ_one]
    · intro i
      have hi : i = 0 := by omega
      rw [hi,← match_sum]
      simp [card,Fin.sum_univ_one]
  | succ h ih =>
    let d' : Vec (h+1) := fun i => d i.castSucc
    have head_nonneg : 0 ≤ card d' := sum_nonneg fun i _ => hd _
    have sum : card d' + d (Fin.last (h+1)) = card M := by
      rw [← match_sum]
      conv_rhs => rw [card,Fin.sum_univ_castSucc]
      rfl
    obtain ⟨x,hx,bound⟩ := fill hm univ (hd (Fin.last (h+1)))
      (show d (Fin.last (h+1)) ≤ card M by omega)
    have x_degree : card x = d (Fin.last (h+1)) := hx
    have rest_nonneg (j) : 0 ≤ other M x j :=
      sub_nonneg.mpr (bound j (mem_univ _)).2
    have rest_degree : card d' = card (other M x) := by
      rw [count_other,x_degree]
      omega
    obtain ⟨S,valid,counts,degrees⟩ :=
      ih rest_nonneg (show ∀ i, 0 ≤ d' i from fun _ => hd _) rest_degree
    refine ⟨Fin.snoc S x,?_,?_,?_⟩
    · intro i j
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact (bound j (mem_univ _)).1
      | cast i => rw [Fin.snoc_castSucc]; exact valid i j
    · funext j
      rw [total,Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last]
      have e : (∑ i, S i j) = M j - x j := congrFun counts j
      omega
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact x_degree
      | cast i => rw [Fin.snoc_castSucc]; exact degrees i

/-- Binary multiplicities may be arbitrarily large. Capacity is
the only obstruction when each row has the same upper cap. -/
theorem table_capacity (hm : ∀ j, 0 ≤ M j) (hq : 0 ≤ q) (h : ℕ) :
    (∃ T, Legal M (fun T : Table h l => ∀ i, card (T i) ≤ q) T) ↔
      card M ≤ ((h+1 : ℕ) : ℤ) * q := by
  have capacity_sum : (∑ _i : Fin (h+1), q) = ((h+1 : ℕ) : ℤ) * q := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  constructor
  · rintro ⟨T,_,hs,cap⟩
    rw [← sum_degrees hs,← capacity_sum]
    exact sum_le_sum fun i _ => cap i
  · intro bound
    have h0 : 0 ≤ card M := sum_nonneg fun _ _ => hm _
    obtain ⟨d,hs,limits⟩ := fill (m := fun _ : Fin (h+1) => q) (fun _ => hq) univ h0
      (bound.trans_eq capacity_sum.symm)
    obtain ⟨T,ht,totalT,matchT⟩ :=
      prescribed_exists hm (fun i => (limits i (mem_univ i)).1) hs
    exact ⟨T,ht,totalT,fun i => (matchT i).trans_le (limits i (mem_univ i)).2⟩

/-- A common maximum witnesses the least possible product. A
zero-degree slot imposes no restriction on the point. -/
def Shared (Z : Sites l) (T : Table h l) : Prop :=
  ∃ t ∈ interval, ∀ i, peak Z (T i) = mass Z (T i) t

theorem table_unit (ht : ValidTable T) (hs : total T = M) (hc : Shared Z T) :
    tableRatio Z M T = 1 := by
  obtain ⟨t,ht',peakAt⟩ := hc
  apply le_antisymm _ (table_one_le Z ht hs)
  rw [tableRatio,div_le_iff₀ (peak_pos _ _),one_mul,prod_congr rfl (fun i _ => peakAt i),
    table_mass Z ht hs]
  exact below_peak _ _ ht'

theorem omit_empty (Z : Sites l) (T : Table h l) {t : ℝ} (ht : t ∈ interval)
    (nonempty : ∀ i, T i ≠ 0 → peak Z (T i) = mass Z (T i) t) : Shared Z T := by
  refine ⟨t,ht,?_⟩
  intro i
  by_cases hi : T i = 0
  · obtain ⟨_,_,he,_⟩ := mass_attained Z 0
    rw [hi,he]
    simp [mass]
  · exact nonempty i hi

/-- The integer proportionality test compares powers, and so works
also at zeros and for unoccupied slots. -/
theorem proportional (Z : Sites l) (ht' : ValidTable T) (hs : total T = M)
    (hn : 0 < card M) (hc : ∀ i j, T i j * card M = M j * card (T i)) : Shared Z T := by
  obtain ⟨t,ht,he,largest⟩ := mass_attained Z M
  refine ⟨t,ht,?_⟩
  intro i
  have equal (p : ℝ) : mass Z (T i) p ^ (card M).toNat =
      mass Z M p ^ (card (T i)).toNat := by
    simp only [mass, ← prod_pow]
    apply prod_congr rfl
    intro j _
    have hd : 0 ≤ card (T i) := sum_nonneg fun k _ => ht' _ k
    have hpow : (T i j).toNat * (card M).toNat = (M j).toNat * (card (T i)).toNat := by
      have heq : (((T i j).toNat * (card M).toNat : ℕ) : ℤ) =
          (((M j).toNat * (card (T i)).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg (ht' i j),Int.toNat_of_nonneg hn.le,
          Int.toNat_of_nonneg (total_nonnegative ht' hs j),Int.toNat_of_nonneg hd,hc]
      exact_mod_cast heq
    rw [← pow_mul, ← pow_mul,hpow]
  obtain ⟨w,hw,hw',_⟩ := mass_attained Z (T i)
  apply le_antisymm _ (below_peak _ _ ht)
  rw [hw']
  apply le_of_pow_le_pow_left₀ (by omega : (card M).toNat ≠ 0) (mass_nonneg _ _ _)
  rw [equal,equal,← he]
  exact pow_le_pow_left₀ (mass_nonneg _ _ _) (largest w hw) _

open scoped ComplexConjugate in
/-- A row permutation can be used as a witness of equal price
even when the two problems have asymmetric prescribed degrees. -/
theorem equivalent_price (Z : Sites l) (T : Table h l) (scale : ℝ)
    {σ : Equiv.Perm (Fin l)}
    (hz : ∀ i, Z i = -conj (Z (σ i))) (τ : Equiv.Perm (Fin (h+1))) :
    tablePrice (priceLog Z scale) ((fun i => permute σ (T i)) ∘ τ) =
      tablePrice (priceLog Z scale) T := by
  rw [permute_price]
  simp only [tablePrice,priceLog,reflect_peak hz]

/-- Equality of the norm ratio with one forces a common maximum.
Indeed every maximizer of the full product works simultaneously. -/
theorem table_unit_iff (Z : Sites l) (ht : ValidTable T) (hs : total T = M) :
    tableRatio Z M T = 1 ↔ Shared Z T := by
  refine ⟨?_,table_unit ht hs⟩
  intro unit
  obtain ⟨t,ht',he,_⟩ := mass_attained Z M
  have eq : (∏ i, peak Z (T i)) = ∏ i, mass Z (T i) t := by
    rw [table_mass Z ht hs,← he]
    exact (div_eq_one_iff_eq (peak_pos Z M).ne').mp unit
  refine ⟨t,ht',?_⟩
  intro i
  have pos : 0 < ∏ j ∈ univ.erase i, peak Z (T j) :=
    prod_pos fun j _ => peak_pos _ _
  apply le_antisymm _ (below_peak _ _ ht')
  apply (mul_le_mul_right pos).mp
  rw [mul_prod_erase _ (fun j => peak Z (T j)) (mem_univ i),eq,
    ← mul_prod_erase _ (fun j => mass Z (T j) t) (mem_univ i)]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => mass_nonneg _ _ _) (fun _ _ => below_peak _ _ ht'))
    (mass_nonneg _ _ _)

/-! ## Exact price ties from powers and reflection

The following criterion is useful when numerical intervals overlap.
Represent each row as a nonnegative integer multiple of a reference
row or of its reflection. Two allocations with the same total
multiplicity per reference row have exactly the same price.
-/

section ExactTies

def multiple (d : ℕ) (a : Vec l) : Vec l := fun j => d * a j

theorem multiple_mass (Z : Sites l) (d : ℕ) {a : Vec l}
    (ha : ∀ j, 0 ≤ a j) (t : ℝ) :
    mass Z (multiple d a) t = mass Z a t ^ d := by
  simp only [mass,← prod_pow]
  apply prod_congr rfl
  intro j _
  have he : (multiple d a j).toNat = (a j).toNat * d := by
    have h : ((multiple d a j).toNat : ℤ) = (((a j).toNat * d : ℕ) : ℤ) := by
      rw [multiple,Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (ha j)),
        Nat.cast_mul,Int.toNat_of_nonneg (ha j),mul_comm]
    exact_mod_cast h
  rw [he,pow_mul]

theorem multiple_peak (Z : Sites l) (d : ℕ) {a : Vec l} (ha : ∀ j, 0 ≤ a j) :
    peak Z (multiple d a) = peak Z a ^ d := by
  obtain ⟨t,ht,h1,_⟩ := mass_attained Z (multiple d a)
  obtain ⟨w,hw,h2,_⟩ := mass_attained Z a
  apply le_antisymm
  · rw [h1,multiple_mass Z d ha]
    exact pow_le_pow_left₀ (mass_nonneg _ _ _) (below_peak _ _ ht) _
  · rw [h2,← multiple_mass Z d ha]
    exact below_peak _ _ hw

variable {c : ℕ} {σ : Equiv.Perm (Fin l)} {R : Fin c → Vec l}

def Represents (σ : Equiv.Perm (Fin l)) (R : Fin c → Vec l) (T : Table h l)
    (key : Fin (h+1) → Fin c) (d : Fin (h+1) → ℕ) : Prop :=
  ∀ i, T i = multiple (d i) (R (key i)) ∨
    T i = permute σ (multiple (d i) (R (key i)))

def signature (key : Fin (h+1) → Fin c) (d : Fin (h+1) → ℕ) (j : Fin c) : ℕ :=
  ∑ i, if key i = j then d i else 0

theorem signature_price {key : Fin (h+1) → Fin c} {d : Fin (h+1) → ℕ}
    (hv : ∀ a, peak Z (permute σ a) = peak Z a) (hr : ∀ i j, 0 ≤ R i j)
    (ht : Represents σ R T key d) (scale : ℝ) :
    tablePrice (priceLog Z scale) T =
      ∑ j, (signature key d j : ℝ) * priceLog Z scale (R j) := by
  have row (i) : peak Z (T i) = peak Z (R (key i)) ^ d i := by
    rcases ht i with h | h
    · rw [h,multiple_peak Z _ (hr _)]
    · rw [h,hv,multiple_peak Z _ (hr _)]
  simp only [tablePrice,signature,Nat.cast_sum,sum_mul]
  rw [sum_comm (f := fun j i => ((if key i = j then d i else 0 : ℕ) : ℝ) *
    priceLog Z scale (R j))]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (key i)]
  · rw [if_pos rfl,priceLog,priceLog,row,Real.log_pow]
    ring
  · intro j _ hj
    rw [if_neg (Ne.symm hj),Nat.cast_zero,zero_mul]
  · intro h
    exact (h (mem_univ _)).elim

theorem signature_tie {S : Table h l} {key key' : Fin (h+1) → Fin c}
    {d d' : Fin (h+1) → ℕ} (hv : ∀ a, peak Z (permute σ a) = peak Z a)
    (hr : ∀ i j, 0 ≤ R i j) (ht : Represents σ R T key d) (hs : Represents σ R S key' d')
    (same : signature key d = signature key' d') (scale : ℝ) :
    tablePrice (priceLog Z scale) T = tablePrice (priceLog Z scale) S := by
  rw [signature_price hv hr ht,signature_price hv hr hs,same]

end ExactTies

/-! ## A certificate by counting reflected pairs

When two sites satisfy the endpoint test, every matched pair
contributes the same saving in log cost. This case admits a direct
solution for unequal capacities and prescribed degrees as well.
-/

section Matching

variable {B : Vec 2} {d : Vec (h+1)} {V : Table h 2}

def pairs (w : Vec 2) := min (w 0) (w 1)

def matched (V : Table h 2) := ∑ i, pairs (V i)

def limits (d : Vec (h+1)) (V : Table h 2) := ∀ i, card (V i) ≤ d i

def pairLimit (B : Vec 2) (d : Vec (h+1)) := min (pairs B) (∑ i, d i / 2)

theorem matched_bound (ht : total V = B) (hd : limits d V) : matched V ≤ pairLimit B d := by
  apply le_min
  · rw [← ht]
    exact le_min (sum_le_sum fun i _ => min_le_left (V i 0) (V i 1))
      (sum_le_sum fun i _ => min_le_right (V i 0) (V i 1))
  · apply sum_le_sum
    intro i _
    have h1 := hd i
    rw [card,Fin.sum_univ_two] at h1
    unfold pairs
    omega

/-- First place whole pairs. Fill the remaining capacity with the
unpaired copies of the first site and then of the second. -/
theorem matched_attained (hb : ∀ j, 0 ≤ B j) (hd : ∀ i, 0 ≤ d i) (room : card B ≤ card d) :
    ∃ V, Legal B (limits d) V ∧ matched V = pairLimit B d := by
  let P := pairLimit B d
  have nonneg (i) : 0 ≤ d i / 2 := by have := hd i; omega
  have hp : 0 ≤ P := le_min (le_min (hb 0) (hb 1)) (sum_nonneg fun _ _ => nonneg _)
  have lt : P ≤ B 0 ∧ P ≤ B 1 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨p,psum,pb⟩ := fill (m := fun i => d i / 2) nonneg univ hp (min_le_right _ _)
  let free := fun i => d i - 2*p i
  have hfree (i) : 0 ≤ free i := by
    have hh := (pb i (mem_univ _)).2
    dsimp only [free]
    omega
  have space : card free = card d - 2 * P := by
    simp only [free,card,sum_sub_distrib,← mul_sum,psum]
  have room' : B 0 + B 1 ≤ card d := by
    simpa only [card,Fin.sum_univ_two] using room
  obtain ⟨x,xsum,xb⟩ := fill hfree univ (show 0 ≤ B 0 - P by omega)
    (show B 0 - P ≤ card free by omega)
  let remain := other free x
  have hr (i) : 0 ≤ remain i := sub_nonneg.mpr (xb i (mem_univ _)).2
  have hrem : card remain = card free - (B 0 - P) := by
    rw [show remain = other free x from rfl,count_other,show card x = B 0 - P from xsum]
  obtain ⟨y,ysum,yb⟩ := fill hr univ (show 0 ≤ B 1 - P by omega)
    (show B 1 - P ≤ card remain by omega)
  let V : Table h 2 := fun i j => if j = 0 then p i + x i else p i + y i
  have first (i) : V i 0 = p i + x i := if_pos rfl
  have last (i) : V i 1 = p i + y i := if_neg (by decide)
  have valid : ValidTable V := by
    intro i j
    have hn := (pb i (mem_univ _)).1
    dsimp only [V]
    split_ifs
    · exact add_nonneg hn (xb i (mem_univ _)).1
    · exact add_nonneg hn (yb i (mem_univ _)).1
  have sum : total V = B := by
    funext j
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · simp only [total,first,sum_add_distrib,psum,xsum]
      ring
    · simp only [total,last,sum_add_distrib,psum,ysum]
      ring
  have cap : limits d V := by
    intro i
    have le : y i ≤ d i - 2*p i - x i := (yb i (mem_univ _)).2
    rw [card,Fin.sum_univ_two,first,last]
    omega
  refine ⟨V,⟨valid,sum,cap⟩,le_antisymm (matched_bound sum cap) ?_⟩
  change P ≤ matched V
  rw [← psum]
  apply sum_le_sum
  intro i _
  rw [pairs,first,last]
  exact le_min (le_add_of_nonneg_right (xb i (mem_univ _)).1)
    (le_add_of_nonneg_right (yb i (mem_univ _)).1)

theorem prescribed_of_full (ht : total V = B) (hd : limits d V) (full : card B = card d) :
    ∀ i, card (V i) = d i := by
  have h0 : (∑ i, (d i - card (V i))) = 0 := by
    rw [sum_sub_distrib,sum_degrees ht,full]
    exact sub_self _
  intro i
  have h1 : d i - card (V i) ≤ ∑ j, (d j - card (V j)) :=
    single_le_sum (f := fun j => d j - card (V j))
      (fun j _ => sub_nonneg.mpr (hd j)) (mem_univ _)
  have h2 := hd i
  omega

variable {Z₂ : Sites 2}

def saving (z : Sites 2) : ℝ :=
  Real.log ‖((1 : ℝ) : ℂ) - z 0‖ - Real.log ‖((1 : ℝ) : ℂ) - z 1‖

theorem mirror_positive (hz : Mirror Z₂) :
    0 < ‖((1 : ℝ) : ℂ) - Z₂ 0‖ ∧ 0 < ‖((1 : ℝ) : ℂ) - Z₂ 1‖ := by
  have h := peak_pos Z₂ (fun _ => 1)
  rw [mirror_peak hz] at h
  simp only [max_self,min_self,Int.toNat_one,pow_one] at h
  rcases mul_pos_iff.mp h with hp | hn
  · exact hp
  · exact (not_lt_of_ge (norm_nonneg _) hn.1).elim

theorem saving_nonnegative (hz : Mirror Z₂) : 0 ≤ saving Z₂ := by
  apply sub_nonneg.mpr
  apply Real.log_le_log (mirror_positive hz).2
  rw [← flip_endpoint (show (Z₂ 0).re = -(Z₂ 1).re by rw [hz.real,neg_neg]) hz.imag.symm]
  exact far_endpoint (by constructor <;> norm_num) (Or.inr rfl) (by simpa using hz.left)

theorem mirror_log (hz : Mirror Z₂) {x : Vec 2} (hx : ∀ j, 0 ≤ x j) :
    Real.log (peak Z₂ x) =
      (card x : ℝ) * Real.log ‖((1 : ℝ) : ℂ) - Z₂ 0‖ - (pairs x : ℝ) * saving Z₂ := by
  have hm : ((max (x 0) (x 1)).toNat : ℝ) =
      (card x : ℝ) - (pairs x : ℝ) := by
    have he : ((max (x 0) (x 1)).toNat : ℤ) = card x - pairs x := by
      rw [card,Fin.sum_univ_two,pairs]
      have := hx 0
      omega
    exact_mod_cast he
  have hn : ((min (x 0) (x 1)).toNat : ℝ) = (pairs x : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_min (hx 0) (hx 1))
  have pos := mirror_positive hz
  rw [mirror_peak hz,Real.log_mul (pow_pos pos.1 _).ne' (pow_pos pos.2 _).ne',
    Real.log_pow,Real.log_pow,hm,hn,saving]
  ring

theorem mirror_ratio (hz : Mirror Z₂) (ht : ValidTable V) (hs : total V = B) :
    Real.log (tableRatio Z₂ B V) = ((pairs B : ℝ) - (matched V : ℝ)) * saving Z₂ := by
  have h := table_identity Z₂ B V 1
  simp only [tablePrice,priceLog,one_mul] at h
  have rows (i) := mirror_log hz (ht i)
  simp only [rows] at h
  rw [mirror_log hz (total_nonnegative ht hs),sum_sub_distrib,← sum_mul,← sum_mul,
    ← Int.cast_sum,sum_degrees hs,← Int.cast_sum] at h
  rw [← h,matched]
  ring

/-- A legal assignment attaining the elementary pair bound is an
exact optimizer. The formula permits unequal capacities. -/
theorem mirror_certificate (hz : Mirror Z₂) (ht : Legal B (limits d) V)
    (fills : matched V = pairLimit B d) :
    IsLeast {w : ℝ | ∃ T, Legal B (limits d) T ∧ tableRatio Z₂ B T = w}
      (tableRatio Z₂ B V) := by
  refine ⟨⟨V,ht,rfl⟩,?_⟩
  rintro _ ⟨T,hs,rfl⟩
  have pv : 0 < tableRatio Z₂ B V := zero_lt_one.trans_le (table_one_le Z₂ ht.1 ht.2.1)
  have pt : 0 < tableRatio Z₂ B T := zero_lt_one.trans_le (table_one_le Z₂ hs.1 hs.2.1)
  rw [← Real.log_le_log_iff pv pt,mirror_ratio hz ht.1 ht.2.1,
    mirror_ratio hz hs.1 hs.2.1,fills]
  exact mul_le_mul_of_nonneg_right (sub_le_sub le_rfl
    (Int.cast_le.mpr (matched_bound hs.2.1 hs.2.2))) (saving_nonnegative hz)

/-- Under binary multiplicities and arbitrary slot capacities the
minimum log ratio is unmatched pairs times the single-pair saving. -/
theorem mirror_optimum (hz : Mirror Z₂) (hb : ∀ j, 0 ≤ B j) (hd : ∀ i, 0 ≤ d i)
    (room : card B ≤ card d) :
    ∃ V, Legal B (limits d) V ∧ (card B = card d → ∀ i, card (V i) = d i) ∧
      IsLeast {w : ℝ | ∃ T, Legal B (limits d) T ∧ tableRatio Z₂ B T = w}
        (tableRatio Z₂ B V) ∧
      Real.log (tableRatio Z₂ B V) = ((pairs B : ℝ) - (pairLimit B d : ℝ)) * saving Z₂ := by
  obtain ⟨V,ht,filled⟩ := matched_attained hb hd room
  refine ⟨V,ht,prescribed_of_full ht.2.1 ht.2.2,mirror_certificate hz ht filled,?_⟩
  rw [mirror_ratio hz ht.1 ht.2.1,filled]

theorem saving_bound (hz : Mirror Z₂) : saving Z₂ ≤ Real.log (3 + 2 * Real.sqrt 2) := by
  have p := mirror_positive hz
  have le := Real.log_le_log p.1 (mirror_base hz)
  have hn : (3 + 2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [Real.log_mul hn p.2.ne'] at le
  unfold saving
  linarith only [le]

end Matching

/-! ## What the proof certifies for all slots -/

variable {S : Table h l} {B : ℝ}

/-- The minimum exists even for unequal prescribed degrees.
The candidate witnesses nonemptiness. -/
theorem table_minimum (f : Cost l) (ht : Legal M cap T) :
    ∃ S, Legal M cap S ∧ ∀ R, Legal M cap R → tablePrice f S ≤ tablePrice f R := by
  classical
  let Labels := Fin (h+1) → ∀ j, Fin ((M j).toNat + 1)
  let decode : Labels → Table h l := fun z i j => ((z i j).val : ℤ)
  have code (R) (hr : Legal M cap R) : ∃ z, decode z = R := by
    have le := individual_cap hr.1 hr.2.1
    let label (i) (j) : Fin ((M j).toNat + 1) :=
      ⟨(R i j).toNat, by have := le i j; omega⟩
    exact ⟨label,funext fun i => funext fun j => Int.toNat_of_nonneg (hr.1 i j)⟩
  let choices := univ.filter fun t : Labels => Legal M cap (decode t)
  obtain ⟨z,hz⟩ := code _ ht
  have nonempty : choices.Nonempty :=
    ⟨z,mem_filter.mpr ⟨mem_univ _,by rwa [hz]⟩⟩
  obtain ⟨t,hs,best⟩ := exists_min_image choices (fun v => tablePrice f (decode v)) nonempty
  refine ⟨decode t,(mem_filter.mp hs).2,?_⟩
  intro R hr
  obtain ⟨w,rfl⟩ := code _ hr
  exact best w (mem_filter.mpr ⟨mem_univ _,hr⟩)

/-- A lower bound on the stored coordinates applies to all original
tables because the sorting convention preserves the objective. -/
theorem table_floor (hs : ∀ j, anchor = some j → Symmetric cap)
    (hscale : 0 ≤ scale) (hb : B ≤ U)
    (proof : Certified (Restricted e M cap anchor) (objective e (priceLog Z scale) M)
      U B (fun _ => True)) (ht : Legal M cap T) :
    B ≤ tablePrice (priceLog Z scale) T := by
  obtain ⟨x,hx,equal⟩ := reduce_table e (priceLog Z scale) hs ht
  rw [← equal]
  exact tree_sound proof (fun _ h => heads_nonnegative h.1.1) (table_convex Z hscale)
    hb x hx trivial

theorem table_order (Z : Sites l) (hscale : 0 < scale) (ht : Legal M cap T)
    (hr : Legal M cap S) :
    tablePrice (priceLog Z scale) T ≤ tablePrice (priceLog Z scale) S ↔
      tableRatio Z M T ≤ tableRatio Z M S := by
  have h1 : 0 < tableRatio Z M T := zero_lt_one.trans_le (table_one_le Z ht.1 ht.2.1)
  have h2 : 0 < tableRatio Z M S := zero_lt_one.trans_le (table_one_le Z hr.1 hr.2.1)
  conv_rhs =>
    rw [← Real.log_le_log_iff h1 h2, ← mul_le_mul_left hscale,
      ← table_identity, ← table_identity, sub_le_sub_iff_right]

/-- An exact proof bounds the whole domain by the incumbent's true
price. A narrow numerical interval alone is insufficient. -/
theorem table_optimal (hs : ∀ j, anchor = some j → Symmetric cap)
    (hscale : 0 < scale) (ht : Legal M cap T) (hU : tablePrice (priceLog Z scale) T ≤ U)
    (proof : Certified (Restricted e M cap anchor) (objective e (priceLog Z scale) M)
      U (tablePrice (priceLog Z scale) T) (fun _ => True)) :
    IsLeast {w : ℝ | ∃ S, Legal M cap S ∧ tableRatio Z M S = w} (tableRatio Z M T) := by
  refine ⟨⟨T,ht,rfl⟩,?_⟩
  rintro w ⟨S,hr,rfl⟩
  exact (table_order Z hscale ht hr).mp (table_floor hs hscale.le hU proof hr)

/-- Both the incumbent and the true minimum lie in the displayed
interval. The lower bound is clipped at zero by submultiplicativity. -/
theorem table_report {lo hi : ℝ} (hs : ∀ j, anchor = some j → Symmetric cap)
    (hscale : 0 ≤ scale) (ht : Legal M cap T) (hU : tablePrice (priceLog Z scale) T ≤ U)
    (hlo : lo ≤ priceLog Z scale M) (hhi : priceLog Z scale M ≤ hi) (hb : B ≤ U)
    (proof : Certified (Restricted e M cap anchor) (objective e (priceLog Z scale) M)
      U B (fun _ => True)) :
    (∀ S, Legal M cap S → max 0 (B - hi) ≤ scale * Real.log (tableRatio Z M S)) ∧
    scale * Real.log (tableRatio Z M T) ≤ U - lo ∧ max 0 (B - hi) ≤ U - lo := by
  have low (S) (hr : Legal M cap S) :
      max 0 (B - hi) ≤ scale * Real.log (tableRatio Z M S) := by
    apply max_le (mul_nonneg hscale (Real.log_nonneg (table_one_le Z hr.1 hr.2.1)))
    rw [← table_identity]
    exact sub_le_sub (table_floor hs hscale hb proof hr) hhi
  have high := sub_le_sub hU hlo
  rw [table_identity] at high
  exact ⟨low, high, (low T ht).trans high⟩

theorem table_bits {b p : ℕ} {lo hi : ℝ} (hp : p ≤ b)
    (hs : ∀ j, anchor = some j → Symmetric cap)
    (ht : Legal M cap T) (hU : tablePrice (priceLog Z (2^b)) T ≤ U)
    (hlo : lo ≤ priceLog Z (2^b) M) (hhi : priceLog Z (2^b) M ≤ hi) (hb : B ≤ U)
    (proof : Certified (Restricted e M cap anchor) (objective e (priceLog Z (2^b)) M)
      U B (fun _ => True)) (width : (U : ℝ) - lo - max 0 (B - hi) ≤ 2^(b-p))
    (hr : Legal M cap S) :
    Real.log (tableRatio Z M T) - Real.log (tableRatio Z M S) ≤ ((2 : ℝ)^p)⁻¹ := by
  have pos : 0 < (2:ℝ)^b := by positivity
  obtain ⟨low,high,_⟩ := table_report hs pos.le ht hU hlo hhi hb proof
  apply (mul_le_mul_left pos).mp
  rw [mul_sub,dyadic_scale hp]
  exact (sub_le_sub high (low _ hr)).trans width

end Tables

#print axioms dot_step
#print axioms dot_other
#print axioms dot_sub
#print axioms dot_neg
#print axioms dot_flip
#print axioms step_zero
#print axioms step_negative
#print axioms other_other
#print axioms pair_symmetry
#print axioms count_other
#print axioms second_row
#print axioms swap_slots
#print axioms orient
#print axioms anchor_zero
#print axioms saturated
#print axioms unrestrict
#print axioms fill
#print axioms capacity
#print axioms minimum_exists
#print axioms strict_integer
#print axioms price_valid
#print axioms weighted_sum
#print axioms farkas
#print axioms rule_out
#print axioms binary
#print axioms ternary
#print axioms reuse
#print axioms tighter_price
#print axioms price_allowance
#print axioms discounted_refutation
#print axioms dot_unit
#print axioms dot_combine
#print axioms combine_right
#print axioms bezout
#print axioms eliminate
#print axioms null_zero
#print axioms isolated
#print axioms primitive_line
#print axioms primitive_iff
#print axioms cap_system
#print axioms positive_slope
#print axioms span_correct
#print axioms domain_extent
#print axioms extrapolate
#print axioms local_exact
#print axioms ray_bound
#print axioms tied_neighbor
#print axioms ray_floor
#print axioms whole_line
#print axioms small_drop
#print axioms outward_step
#print axioms neighbor_back
#print axioms outward_accurate
#print axioms overlap_choice
#print axioms accurate_gap
#print axioms table_guard
#print axioms nonzero_coordinate
#print axioms bounded_extent
#print axioms extent_size
#print axioms side_accuracy
#print axioms guard_bits
#print axioms derived_null
#print axioms point_coverage
#print axioms line_coverage
#print axioms relocate
#print axioms move_center
#print axioms tree_sound
#print axioms tree_floor
#print axioms optimal
#print axioms report
#print axioms amplitude_norm
#print axioms mass_nonneg
#print axioms mass_attained
#print axioms below_peak
#print axioms away
#print axioms mass_pos
#print axioms peak_pos
#print axioms product_identity
#print axioms product_mass
#print axioms peak_product
#print axioms ratio_one_le
#print axioms ratio_identity
#print axioms base_price
#print axioms log_mass
#print axioms probe_valid
#print axioms probe_pair
#print axioms dyadic_probe
#print axioms enclose
#print axioms point_upper
#print axioms row_enclosure
#print axioms count_identity
#print axioms mass_line
#print axioms peak_line
#print axioms cost_line
#print axioms complement_step
#print axioms pair_convex
#print axioms common_unit
#print axioms empty_common
#print axioms equal_common
#print axioms one_site
#print axioms unit_optimal
#print axioms reflect_mass
#print axioms reflect_peak
#print axioms reflect_price
#print axioms price_order
#print axioms exact_choice
#print axioms minimum_bounds
#print axioms dyadic_scale
#print axioms bit_guarantee
#print axioms distance_square
#print axioms interval_square
#print axioms far_endpoint
#print axioms one_sided
#print axioms reflected_bound
#print axioms reflected_powers
#print axioms flip_endpoint
#print axioms mirror_peak
#print axioms endpoint_factor
#print axioms mirror_base
#print axioms list_of_counts
#print axioms quadratic_expansion
#print axioms complement_sum
#print axioms product_expansion
#print axioms cell_bound
#print axioms endpoint_from_cells
#print axioms individual_cap
#print axioms sum_degrees
#print axioms unpack_sum
#print axioms pack_inverse
#print axioms heads_nonnegative
#print axioms residual_degree
#print axioms flat_identity
#print axioms flat_valid
#print axioms flat_discount
#print axioms unpack_step
#print axioms sample_valid
#print axioms sample_gap
#print axioms sample_excluded
#print axioms sort_slots
#print axioms sorted_cap
#print axioms permute_price
#print axioms permute_legal
#print axioms cap_symmetric
#print axioms prescribed_symmetric
#print axioms reduce_table
#print axioms table_probe
#print axioms table_convex
#print axioms total_nonnegative
#print axioms table_product
#print axioms table_mass
#print axioms table_one_le
#print axioms table_identity
#print axioms table_width
#print axioms table_length
#print axioms last_degree
#print axioms full_capacity
#print axioms prescribed_exists
#print axioms table_capacity
#print axioms table_unit
#print axioms omit_empty
#print axioms proportional
#print axioms equivalent_price
#print axioms table_unit_iff
#print axioms multiple_mass
#print axioms multiple_peak
#print axioms signature_price
#print axioms signature_tie
#print axioms matched_bound
#print axioms matched_attained
#print axioms prescribed_of_full
#print axioms mirror_positive
#print axioms saving_nonnegative
#print axioms mirror_log
#print axioms mirror_ratio
#print axioms mirror_certificate
#print axioms mirror_optimum
#print axioms saving_bound
#print axioms table_minimum
#print axioms table_floor
#print axioms table_order
#print axioms table_optimal
#print axioms table_report
#print axioms table_bits

end Prices
