import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The price of a radius constraint for three real sites

The sites are 0, a, and -1. The number of slots is k = r + s and each
slot has degree q. Their respective multiplicities are r*q, s*(q-1), s.

The proofs use natural counts throughout, including for arbitrary
allocations with repeated copies of the endpoint in a single slot.
The attaining table is built directly by filling two bounded sums.
No termination argument for a sequence of exchanges is required.

The analytical part uses actual monic polynomials over the reals and
their supremum norms on the closed interval [-1,1]. The count tables
describe all monic complex factorizations of the stated degree.
The final estimates give explicit errors for the normalized profile
and the envelope restricted to this family.
-/

noncomputable section
open Finset

namespace RadiusPrice

variable {k r s q m n : ℕ} {D a : ℝ}

/-- The nonempty groups have r uncovered and s covered slots in the witness. -/
structure Params (k r s q : ℕ) : Prop where
  parts : r + s = k
  rpos : 0 < r
  spos : 0 < s
  degree : 2 ≤ q

theorem Params.kpos (p : Params k r s q) : 0 < k := by
  have := p.parts
  have := p.rpos
  omega

theorem Params.qpos (p : Params k r s q) : 0 < q := by
  have := p.degree
  omega

theorem Params.mass (p : Params k r s q) : r*q + s*(q-1) + s = k*q := by
  rw [← p.parts, add_mul]
  have he : s*(q-1) + s = s*q := by
    simpa using (show s*(q-1)+s*1 = s*q by
      rw [← mul_add, Nat.sub_add_cancel (show 1 ≤ q from p.qpos)])
  omega

theorem Params.of_lt (hr : 0 < r) (hrk : r < k) (hq : 2 ≤ q) :
    Params k r (k-r) q :=
  ⟨by omega, hr, by omega, hq⟩

structure Table (k : ℕ) where
  zero : Fin k → ℕ
  other : Fin k → ℕ
  tip : Fin k → ℕ

variable {T : Table k}

/-- Counts at 0, a, -1 in that order. -/
structure Valid (r s q : ℕ) (T : Table k) : Prop where
  row : ∀ i, T.zero i + T.other i + T.tip i = q
  zeros : (∑ i, T.zero i) = r*q
  others : (∑ i, T.other i) = s*(q-1)
  tips : (∑ i, T.tip i) = s

def avg (k m : ℕ) : ℝ := (m : ℝ) / k

/-- For nonintegral means these are f and 1-f, and both are zero otherwise. -/
def need (k m : ℕ) : ℝ :=
  max (avg k m - ⌊avg k m⌋₊) (↑⌈avg k m⌉₊ - avg k m)

def threshold (k r s q : ℕ) : ℝ :=
  max (need k (r*q)) (max (need k (s*(q-1))) (need k s))

def lo (k m : ℕ) (D : ℝ) : ℕ := ⌈avg k m - D⌉₊

def hi (k q m : ℕ) (D : ℝ) : ℕ := min q ⌊avg k m + D⌋₊

def price (k r s q : ℕ) (D : ℝ) : ℕ :=
  max (r * (q - hi k q (r*q) D)) (s * lo k (r*q) D)

def limitRadius (k q : ℕ) : ℝ := (1 - 1 / (k : ℝ)) * q

def distance (r s q : ℕ) (T : Table k) (i : Fin k) : ℝ :=
  max |(T.zero i : ℝ) - avg k (r*q)|
    (max |(T.other i : ℝ) - avg k (s*(q-1))| |(T.tip i : ℝ) - avg k s|)

/-- The extra proof argument only supplies nonemptiness of the maximum. -/
def radius (p : Params k r s q) (T : Table k) : ℝ :=
  univ.sup' ⟨⟨0, p.kpos⟩, mem_univ _⟩ (distance r s q T)

theorem radius_le_iff (p : Params k r s q) :
    radius p T ≤ D ↔ ∀ i, |(T.zero i : ℝ) - avg k (r*q)| ≤ D ∧
      |(T.other i : ℝ) - avg k (s*(q-1))| ≤ D ∧
      |(T.tip i : ℝ) - avg k s| ≤ D := by
  simp [radius, distance, sup'_le_iff, max_le_iff]

theorem avg_nonneg (k m : ℕ) : 0 ≤ avg k m := by
  unfold avg
  positivity

theorem need_nonneg (k m : ℕ) : 0 ≤ need k m :=
  le_trans (sub_nonneg.mpr (Nat.floor_le (avg_nonneg k m))) (le_max_left _ _)

theorem threshold_nonneg (k r s q : ℕ) : 0 ≤ threshold k r s q :=
  (need_nonneg k _).trans (le_max_left _ _)

theorem le_avg (hk : 0 < k) : (n : ℝ) ≤ avg k m ↔ k*n ≤ m := by
  rw [avg, le_div_iff₀ (by exact_mod_cast hk), mul_comm]
  norm_cast

theorem avg_le (hk : 0 < k) : avg k m ≤ (n : ℝ) ↔ m ≤ k*n := by
  rw [avg, div_le_iff₀ (by exact_mod_cast hk), mul_comm]
  norm_cast

theorem need_le_one (k m : ℕ) : need k m ≤ 1 := by
  apply max_le
  · linarith only [Nat.lt_floor_add_one (avg k m)]
  · linarith only [Nat.ceil_lt_add_one (avg_nonneg k m)]

theorem threshold_le_one (k r s q : ℕ) : threshold k r s q ≤ 1 :=
  max_le (need_le_one _ _) (max_le (need_le_one _ _) (need_le_one _ _))

theorem need_iff (hk : 0 < k) (hD : 0 ≤ D) :
    need k m ≤ D ↔ k * lo k m D ≤ m ∧ m ≤ k * ⌊avg k m + D⌋₊ := by
  have h0 := avg_nonneg k m
  have h1 := add_nonneg h0 hD
  rw [← le_avg hk, ← avg_le hk, ← Nat.le_floor_iff h0, ← Nat.ceil_le,
    lo, Nat.ceil_le, Nat.le_floor_iff h1, need, max_le_iff]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith only [ha,hb]

theorem window_iff (hD : 0 ≤ D) (hn : n ≤ q) :
    |(n : ℝ) - avg k m| ≤ D ↔ lo k m D ≤ n ∧ n ≤ hi k q m D := by
  rw [abs_le, lo, Nat.ceil_le, hi, le_min_iff, Nat.le_floor_iff
      (add_nonneg (avg_nonneg k m) hD), and_iff_right hn]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith only [ha,hb]

theorem window_budget (hk : 0 < k) (hm : m ≤ k*q) (h : need k m ≤ D) :
    k * lo k m D ≤ m ∧ m ≤ k * hi k q m D := by
  obtain ⟨hl,hu⟩ := (need_iff hk ((need_nonneg k m).trans h)).mp h
  refine ⟨hl, ?_⟩
  unfold hi
  rcases le_total q ⌊avg k m + D⌋₊ with hq | hq
  · rwa [min_eq_left hq]
  · rwa [min_eq_right hq]

theorem sum_nat_bounds (G : Finset (Fin k)) (f : Fin k → ℕ) {l u : ℕ}
    (h : ∀ i ∈ G, l ≤ f i ∧ f i ≤ u) :
    G.card*l ≤ ∑ i ∈ G, f i ∧ (∑ i ∈ G, f i) ≤ G.card*u := by
  constructor
  · simpa using (sum_le_sum (s := G) (f := fun _ => l) (g := f)
      (fun i hi => (h i hi).1))
  · simpa using (sum_le_sum (s := G) (f := f) (g := fun _ => u)
      (fun i hi => (h i hi).2))

theorem one_site_necessary (hk : 0 < k) (f : Fin k → ℕ) (hm : ∑ i, f i = m)
    (h : ∀ i, |(f i : ℝ) - avg k m| ≤ D) : need k m ≤ D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (h ⟨0, hk⟩)
  apply (need_iff hk hD).mpr
  have hw : ∀ i ∈ univ, lo k m D ≤ f i ∧ f i ≤ ⌊avg k m + D⌋₊ := by
    intro i _
    rw [lo, Nat.ceil_le, Nat.le_floor_iff (add_nonneg (avg_nonneg k m) hD)]
    obtain ⟨ha,hb⟩ := abs_le.mp (h i)
    constructor <;> linarith only [ha,hb]
  simpa [hm] using sum_nat_bounds univ f hw

theorem necessary (p : Params k r s q) (v : Valid r s q T)
    (hd : radius p T ≤ D) : threshold k r s q ≤ D := by
  have h := (radius_le_iff p).mp hd
  exact max_le (one_site_necessary p.kpos _ v.zeros fun i => (h i).1)
    (max_le (one_site_necessary p.kpos _ v.others fun i => (h i).2.1)
      (one_site_necessary p.kpos _ v.tips fun i => (h i).2.2))

/-! ## Feasibility for any number of sites

The difference of two integer quotients counts the copies at a
particular slot when a block is dealt in cyclic order. This works
for zero multiplicities and for blocks longer than a full cycle.
-/

def fraction (k m : ℕ) : ℝ := avg k m - ⌊avg k m⌋₊

theorem need_fraction (k m : ℕ) :
    need k m =
      if fraction k m = 0 then 0 else max (fraction k m) (1 - fraction k m) := by
  have h0 := Nat.floor_le (avg_nonneg k m)
  have h1 := Nat.le_ceil (avg k m)
  by_cases hz : fraction k m = 0
  · rw [if_pos hz]
    have hh : avg k m = ↑⌊avg k m⌋₊ := sub_eq_zero.mp hz
    rw [need,hh,Nat.floor_natCast,Nat.ceil_natCast]
    simp
  · rw [if_neg hz, need,fraction]
    have hf : ⌊avg k m⌋₊ ≠ ⌈avg k m⌉₊ := by
      intro he
      rw [← he] at h1
      exact hz (sub_eq_zero.mpr (le_antisymm h1 h0))
    have he : ⌈avg k m⌉₊ = ⌊avg k m⌋₊+1 := by
      have := Nat.floor_le_ceil (avg k m)
      have := Nat.ceil_le_floor_add_one (avg k m)
      omega
    rw [he,Nat.cast_add,Nat.cast_one]
    congr 1
    ring

def deal (k start copies : ℕ) (i : Fin k) : ℕ :=
  (start+copies+i.val)/k - (start+i.val)/k

theorem phase_sum (hk : 0 < k) (t : ℕ) :
    (∑ i : Fin k, (t + i.val)/k) = t := by
  refine (Fin.sum_univ_eq_sum_range (fun i => (t+i)/k) k).trans ?_
  induction t with
  | zero =>
    apply sum_eq_zero
    intro i hi
    simpa using Nat.div_eq_of_lt (mem_range.mp hi)
  | succ t ih =>
    have hs := (sum_range_succ' (fun i => (t+i)/k) k).symm.trans
      (sum_range_succ (fun i => (t+i)/k) k)
    rw [ih, Nat.add_div_right t hk, Nat.add_zero] at hs
    have he : (∑ i ∈ range k, (t.succ+i)/k) = ∑ i ∈ range k, (t+(i+1))/k := by
      apply sum_congr rfl
      intro i _
      rw [show t.succ+i=t+(i+1) by omega]
    rw [he]
    omega

theorem deal_telescope (k t m : ℕ) (i : Fin k) :
    deal k t m i + (t+i.val)/k = (t+m+i.val)/k :=
  Nat.sub_add_cancel (Nat.div_le_div_right (by omega : t+i.val ≤ t+m+i.val))

theorem deal_sum (hk : 0 < k) (t m : ℕ) : (∑ i, deal k t m i) = m := by
  have he : (∑ i, deal k t m i) + (∑ i : Fin k, (t + i.val)/k) =
      ∑ i : Fin k, (t+m+i.val)/k := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => deal_telescope _ _ _ i)
  rw [phase_sum hk, phase_sum hk] at he
  omega

theorem deal_window (hk : 0 < k) (t m : ℕ) (i : Fin k) :
    |(deal k t m i : ℝ) - avg k m| ≤ need k m := by
  let n := deal k t m i
  have hdiff : m < k*(n+1) ∧ k*n < m+k := by
    have h0 := Nat.div_add_mod (t+i.val) k
    have h1 := Nat.div_add_mod (t+m+i.val) k
    have h2 := Nat.mod_lt (t+i.val) hk
    have h3 := Nat.mod_lt (t+m+i.val) hk
    have he := congrArg (fun j : ℕ => k*j) (deal_telescope k t m i)
    change k*(n + (t+i.val)/k) = k*((t+m+i.val)/k) at he
    rw [Nat.mul_add] at he
    rw [Nat.mul_succ]
    omega
  have hl : ⌊avg k m⌋₊ ≤ n := by
    have ha : avg k m < ((n+1:ℕ):ℝ) := by
      by_contra! hh
      exact (not_le.mpr hdiff.1) ((le_avg hk).mp hh)
    exact Nat.le_of_lt_succ ((Nat.floor_lt (avg_nonneg k m)).mpr ha)
  have hu : n ≤ ⌈avg k m⌉₊ := by
    have hm := (avg_le hk).mp (Nat.le_ceil (avg k m))
    by_contra! hh
    have ht := Nat.mul_le_mul_left k (show ⌈avg k m⌉₊ + 1 ≤ n from hh)
    rw [Nat.mul_succ] at ht
    omega
  have hl' : (↑⌊avg k m⌋₊ : ℝ) ≤ n := by exact_mod_cast hl
  have hu' : (n : ℝ) ≤ ↑⌈avg k m⌉₊ := by exact_mod_cast hu
  change |(n : ℝ) - avg k m| ≤ need k m
  rw [abs_le, need]
  have hs : max (avg k m - ↑⌊avg k m⌋₊) (↑⌈avg k m⌉₊ - avg k m) ≥
      avg k m - ↑⌊avg k m⌋₊ := le_max_left _ _
  constructor
  · linarith only [hl',hs]
  · exact (sub_le_sub_right hu' _).trans (le_max_right _ _)

def cycle (k : ℕ) (mass : ℕ → ℕ) (j : ℕ) (i : Fin k) :=
  deal k (∑ t ∈ range j, mass t) (mass j) i

theorem cycle_tally (mass : ℕ → ℕ) (i : Fin k) (n : ℕ) :
    (∑ j ∈ range n, cycle k mass j i) = ((∑ t ∈ range n, mass t)+i.val)/k := by
  induction n with
  | zero => simp [Nat.div_eq_of_lt i.isLt]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ mass, ih, add_comm]
    exact deal_telescope k _ _ i

/-- The pointwise condition on the right is D ≥ D_min across all sites. -/
theorem general_feasible (hk : 0 < k) (mass : ℕ → ℕ) (n : ℕ)
    (hm : (∑ t ∈ range n, mass t) = k*q) :
    (∃ A : ℕ → Fin k → ℕ,
      (∀ j < n, (∑ i, A j i) = mass j) ∧
      (∀ i, (∑ j ∈ range n, A j i) = q) ∧
      ∀ j < n, ∀ i, |(A j i : ℝ)-avg k (mass j)| ≤ D) ↔
    ∀ j < n, need k (mass j) ≤ D := by
  constructor
  · rintro ⟨A,hA,_,hd⟩ j hj
    exact one_site_necessary hk (A j) (hA j hj) (hd j hj)
  · intro h
    refine ⟨cycle k mass,fun _ _ => deal_sum hk _ _,?_,?_⟩
    · intro i
      rw [cycle_tally,hm,Nat.mul_add_div hk,Nat.div_eq_of_lt i.isLt,add_zero]
    · intro j hj i
      exact (deal_window hk _ _ i).trans (h j hj)

/-! ## Sharp universal radius bound and lower bound on the price -/

/-- This holds for one site in any table, regardless of the total number of sites. -/
theorem universal_deviation (hk : 0 < k) (f : Fin k → ℕ) (hm : ∑ i, f i = m)
    (hf : ∀ i, f i ≤ q) (j : Fin k) :
    |(f j : ℝ) - avg k m| ≤ limitRadius k q := by
  have hdel := add_sum_erase univ f (mem_univ j)
  rw [hm] at hdel
  have ht := (sum_nat_bounds (univ.erase j) f
    (l := 0) (u := q) (fun i _ => ⟨Nat.zero_le _, hf i⟩)).2
  rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin] at ht
  have hm1 : f j ≤ m := by omega
  have hm2 : m ≤ f j + (k-1)*q := by omega
  have h0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h2 : (f j : ℝ) ≤ m := by exact_mod_cast hm1
  have h3 : (m : ℝ) ≤ f j + ((k : ℝ)-1)*q := by
    rw [← show ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 by rw [Nat.cast_sub hk,Nat.cast_one]]
    exact_mod_cast hm2
  have h4 : (f j : ℝ) ≤ q := by exact_mod_cast hf j
  have hj : 0 ≤ (f j : ℝ) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h1)
  have h6 := mul_nonneg (sub_nonneg.mpr h1) hj
  rw [abs_le, avg, limitRadius]
  constructor <;> field_simp <;> rw [div_le_div_iff_of_pos_right h0] <;>
    linarith only [h2,h3,h5,h6]

theorem universal_radius (p : Params k r s q) (v : Valid r s q T) :
    radius p T ≤ limitRadius k q := by
  apply (radius_le_iff p).mpr
  have hz : ∀ i, T.zero i ≤ q := fun i => by have := v.row i; omega
  have ha : ∀ i, T.other i ≤ q := fun i => by have := v.row i; omega
  have he : ∀ i, T.tip i ≤ q := fun i => by have := v.row i; omega
  intro i
  exact ⟨universal_deviation p.kpos _ v.zeros hz i,
    universal_deviation p.kpos _ v.others ha i,
    universal_deviation p.kpos _ v.tips he i⟩

/-- The number of copies at a lying in slots with no copy of -1. -/
def loss (T : Table k) : ℕ := ∑ i, if T.tip i = 0 then T.other i else 0

theorem uncovered (p : Params k r s q) (v : Valid r s q T) :
    ∃ U : Finset (Fin k), U.card = r ∧ ∀ i ∈ U, T.tip i = 0 := by
  let F := univ.filter (fun i => T.tip i = 0)
  have hcf : (univ.filter fun i => ¬T.tip i = 0).card ≤ s := by
    have ht := sum_le_sum (s := univ)
      (f := fun i => if ¬T.tip i = 0 then 1 else 0) (g := T.tip) (by
        intro i _
        dsimp only
        split <;> omega)
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, v.tips] at ht
    exact ht
  have hcard := filter_card_add_filter_neg_card_eq_card (s := univ)
    (fun i => T.tip i = 0)
  rw [card_univ, Fintype.card_fin] at hcard
  obtain ⟨U,hu,hr⟩ := exists_subset_card_eq (show r ≤ F.card by
    have := p.parts
    unfold F
    omega)
  exact ⟨U,hr,fun i hi => (mem_filter.mp (hu hi)).2⟩

theorem uncovered_one (p : Params k r s q) (v : Valid r s q T) :
    ∃ i, T.tip i = 0 ∧ T.other i ≤ loss T := by
  obtain ⟨U,hU,hz⟩ := uncovered p v
  obtain ⟨i,hi⟩ := card_pos.mp (hU.symm ▸ p.rpos : 0 < U.card)
  have he := hz i hi
  refine ⟨i,he,?_⟩
  have hw := single_le_sum (s := univ)
    (f := fun j => if T.tip j = 0 then T.other j else 0)
    (fun j _ => Nat.zero_le _) (mem_univ i)
  dsimp only at hw
  rw [if_pos he] at hw
  exact hw

theorem loss_lower (p : Params k r s q) (v : Valid r s q T)
    (hd : radius p T ≤ D) : price k r s q D ≤ loss T := by
  obtain ⟨U,hU,hz⟩ := uncovered p v
  have hD := (threshold_nonneg k r s q).trans (necessary p v hd)
  have hw : ∀ i, lo k (r*q) D ≤ T.zero i ∧ T.zero i ≤ hi k q (r*q) D := by
    intro i
    exact (window_iff hD (by have := v.row i; omega)).mp ((radius_le_iff p).mp hd i).1
  have hs : (∑ i ∈ U, T.other i) ≤ loss T := by
    calc
      _ = ∑ i ∈ U, if T.tip i = 0 then T.other i else 0 :=
        sum_congr rfl fun i hi => (if_pos (hz i hi)).symm
      _ ≤ _ := sum_le_sum_of_subset (subset_univ U)
  refine le_trans ?_ hs
  apply max_le
  · have h := sum_le_sum (s := U)
      (f := fun _ => q - hi k q (r*q) D) (g := T.other) (by
        intro i hi
        have := v.row i
        have := hz i hi
        have := (hw i).2
        dsimp only
        omega)
    simpa [hU] using h
  · have hbal : (∑ i ∈ U, T.zero i) + (∑ i ∈ U, T.other i) = r*q := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i ∈ U, q := sum_congr rfl fun i hi => by
          have := v.row i
          have := hz i hi
          omega
        _ = _ := by simp [hU]
    have hrest := sum_sdiff (f := T.zero) (subset_univ U)
    rw [v.zeros] at hrest
    have hb := sum_le_sum (s := univ \ U)
      (f := fun _ => lo k (r*q) D) (g := T.zero) fun i _ => (hw i).1
    have hcard : (univ \ U).card = s := by
      rw [card_sdiff (subset_univ U), card_univ, Fintype.card_fin, hU]
      have := p.parts
      omega
    rw [sum_const, smul_eq_mul, hcard] at hb
    omega

theorem radius_loss (p : Params k 1 s q) (v : Valid 1 s q T) :
    limitRadius k q - radius p T ≤ (loss T : ℝ) := by
  obtain ⟨i,hz,hl⟩ := uncovered_one p v
  have hm := (abs_le.mp (((radius_le_iff p).mp (le_refl (radius p T)) i).1)).2
  simp only [avg, one_mul] at hm
  have he : T.zero i + T.other i = q := by simpa [hz] using v.row i
  have he' : (T.zero i : ℝ) + T.other i = q := by exact_mod_cast he
  have hl' : (T.other i : ℝ) ≤ loss T := by exact_mod_cast hl
  unfold limitRadius
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  linarith only [hm, he', hl']

theorem extremal_radius (p : Params k 1 s q) (v : Valid 1 s q T)
    (h : loss T = 0) : radius p T = limitRadius k q := by
  have hl := radius_loss p v
  rw [h,Nat.cast_zero] at hl
  exact le_antisymm (universal_radius p v) (sub_nonpos.mp hl)

/-! ## Filling two boxes

On uncovered slots fill the number at a, and on covered slots fill
the number at 0. The same total is needed on the two sides.
-/

/-- The first n slots of G in increasing order, or all slots if n is larger. -/
def initial (G : Finset (Fin k)) (n : ℕ) : Finset (Fin k) :=
  univ.image (G.orderEmbOfCardLe (min_le_right n G.card))

theorem initial_spec (G : Finset (Fin k)) (hn : n ≤ G.card) :
    initial G n ⊆ G ∧ (initial G n).card = n := by
  unfold initial
  constructor
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact orderEmbOfCardLe_mem _ _ _
  · rw [card_image_of_injective _ (G.orderEmbOfCardLe
        (min_le_right n G.card)).injective,card_univ,Fintype.card_fin,min_eq_left hn]

/-- Equal division of w. The first w mod |G| slots receive one extra copy. -/
def fill (G : Finset (Fin k)) (w : ℕ) (i : Fin k) : ℕ :=
  w / G.card + if i ∈ initial G (w % G.card) then 1 else 0

theorem group_fill (G : Finset (Fin k)) {u l w : ℕ}
    (hg : 0 < G.card) (hl : G.card*l ≤ w) (hu : w ≤ G.card*u) :
    (∑ i ∈ G, fill G w i) = w ∧ ∀ i ∈ G, l ≤ fill G w i ∧ fill G w i ≤ u := by
  let R := initial G (w % G.card)
  obtain ⟨hR,hr⟩ : R ⊆ G ∧ R.card = w % G.card := initial_spec G (Nat.mod_lt w hg).le
  have he : (∑ i ∈ G, if i ∈ R then (1 : ℕ) else 0) = w % G.card := by
    have hf : G.filter (fun i => i ∈ R) = R := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun hi => hR hi)
    rw [← sum_filter, hf, sum_const, smul_eq_mul, mul_one, hr]
  change (∑ i ∈ G, (w / G.card + if i ∈ R then 1 else 0)) = w ∧ _
  constructor
  · rw [sum_add_distrib, sum_const, smul_eq_mul, he, add_comm]
    exact Nat.mod_add_div _ _
  · intro i _
    have lo' : l ≤ w / G.card := (Nat.le_div_iff_mul_le hg).mpr
      (by rwa [mul_comm])
    have eq := Nat.mod_add_div w G.card
    have hi' : w / G.card ≤ u := Nat.le_of_mul_le_mul_left
      (by omega : G.card * (w / G.card) ≤ G.card * u) hg
    unfold fill
    split
    · next h =>
        have hp : 0 < w % G.card := hr ▸ card_pos.mpr ⟨i,h⟩
        have hlt : w / G.card < u := Nat.lt_of_mul_lt_mul_left
          (by omega : G.card * (w / G.card) < G.card * u)
        omega
    · omega

theorem lower_transfer {t x : ℕ} (hk : r+s=k) (h : k*x ≤ r*t) :
    s*x ≤ r*(t-x) := by
  rw [← hk, add_mul] at h
  rw [Nat.mul_sub]
  omega

theorem upper_transfer {t x : ℕ} (hk : r+s=k) (h : r*t ≤ k*x) :
    r*(t-x) ≤ s*x := by
  rw [← hk, add_mul] at h
  rw [Nat.mul_sub]
  omega

/-- The integer inequalities that make the two fillings compatible. -/
theorem fits_boxes (p : Params k r s q) {l h u v : ℕ}
    (hl : k*l ≤ r*q) (hh : r*q ≤ k*h)
    (hu : k*u ≤ s*(q-1)) (hv : s*(q-1) ≤ k*v) :
    let w := max (r*(q-h)) (s*l)
    w ≤ r*min v (q-l) ∧ w ≤ s*min h (q-1-u) := by
  have lh := Nat.le_of_mul_le_mul_left (hl.trans hh) p.kpos
  have low : l+u ≤ q-1 := by
    have hlt : k*(l+u) < k*q := by
      rw [mul_add]
      have := p.mass
      have := p.spos
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have high : q ≤ h+v := by
    have hlt : k*(q-1) < k*(h+v) := by
      rw [mul_add]
      have e : k*(q-1) + k = k*q := by
        have eq : q-1+1=q := Nat.sub_add_cancel p.qpos
        simpa only [mul_add, mul_one] using congrArg (fun j => k*j) eq
      have := p.parts
      have := p.mass
      have := p.rpos
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have flip : s+r=k := (Nat.add_comm _ _).trans p.parts
  have l1 := lower_transfer p.parts hl
  have h1 := upper_transfer p.parts hh
  have l2 := lower_transfer flip hu
  have h2 := upper_transfer flip hv
  have lv : s*l ≤ r*v := by
    rcases le_total q (l+v) with hv' | hv'
    · exact l1.trans (Nat.mul_le_mul_left _ (by omega))
    · by_cases hb : l+v = q
      · exact l1.trans (Nat.mul_le_mul_left _ (by omega))
      · exact (Nat.mul_le_mul_left _ (by omega : l ≤ q-1-v)).trans h2
  have hu' : r*(q-h) ≤ s*(q-1-u) := by
    by_cases hb : q ≤ h+u
    · exact (Nat.mul_le_mul_left _ (by omega : q-h ≤ u)).trans l2
    · exact h1.trans (Nat.mul_le_mul_left _ (by omega))
  dsimp only
  constructor
  · rw [mul_min]
    exact le_min (max_le (Nat.mul_le_mul_left _ (by omega)) lv)
      (max_le (Nat.mul_le_mul_left _ (by omega)) l1)
  · rw [mul_min]
    exact le_min (max_le h1 (Nat.mul_le_mul_left _ lh))
      (max_le hu' (Nat.mul_le_mul_left _ (by omega)))

theorem boxes_for_price (p : Params k r s q) (hd : threshold k r s q ≤ D) :
    let w := price k r s q D
    let l := lo k (r*q) D
    let h := hi k q (r*q) D
    let u := lo k (s*(q-1)) D
    let v := hi k q (s*(q-1)) D
    w ≤ r*min v (q-l) ∧ w ≤ s*min h (q-1-u) := by
  obtain ⟨hz,ha,_⟩ := (show need k (r*q) ≤ D ∧ need k (s*(q-1)) ≤ D ∧
    need k s ≤ D by simpa [threshold, max_le_iff] using hd)
  have mt := p.mass
  obtain ⟨hl,hh⟩ := window_budget p.kpos (by omega : r*q ≤ k*q) hz
  obtain ⟨hu,hv⟩ := window_budget p.kpos (by omega : s*(q-1) ≤ k*q) ha
  exact fits_boxes p hl hh hu hv

theorem mean_identity (p : Params k r s q) :
    avg k (r*q) + avg k (s*(q-1)) + avg k s = q := by
  have h0 : (k:ℝ) ≠ 0 := by exact_mod_cast p.kpos.ne'
  have he : (↑(r*q) : ℝ) + ↑(s*(q-1)) + s = (k:ℝ)*q := by exact_mod_cast p.mass
  unfold avg
  rw [← add_div, ← add_div, he, mul_div_cancel_left₀ _ h0]

theorem mean_tip (p : Params k r s q) : 0 < avg k s ∧ avg k s < 1 := by
  have hs : (0 : ℝ) < s := by exact_mod_cast p.spos
  have hk : (0 : ℝ) < k := by exact_mod_cast p.kpos
  have hsk : (s : ℝ) < k := by
    exact_mod_cast (show s < k by have := p.parts; have := p.rpos; omega)
  rw [avg]
  exact ⟨div_pos hs hk, (div_lt_iff₀ hk).mpr (by simpa using hsk)⟩

theorem tip_window (p : Params k r s q) (hd : threshold k r s q ≤ D)
    (hn : n = 0 ∨ n = 1) : |(n : ℝ) - avg k s| ≤ D := by
  have ht := (le_max_right _ _).trans ((le_max_right _ _).trans hd :
    max (need k (s*(q-1))) (need k s) ≤ D)
  obtain ⟨hp,hu⟩ := mean_tip p
  have hf : ⌊avg k s⌋₊ = 0 := (Nat.floor_eq_iff hp.le).mpr
    ⟨by simpa using hp.le, by simpa using hu⟩
  have hc : ⌈avg k s⌉₊ = 1 := (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr
    ⟨by simpa using hp, by simpa using hu.le⟩
  rw [need, hf, hc, Nat.cast_zero, Nat.cast_one, max_le_iff] at ht
  rcases hn with rfl | rfl <;> rw [abs_le] <;> norm_num <;> constructor <;>
    linarith only [ht.1, ht.2, hp, hu]

/-- The two inactive faces of the a-window follow from the window at 0. -/
theorem slot_windows (p : Params k r s q) (hd : threshold k r s q ≤ D)
    {b c e : ℕ} (hrow : b+c+e=q)
    (hz : lo k (r*q) D ≤ b ∧ b ≤ hi k q (r*q) D)
    (he : (e=0 ∧ c ≤ hi k q (s*(q-1)) D) ∨
          (e=1 ∧ lo k (s*(q-1)) D ≤ c)) :
    |(b:ℝ)-avg k (r*q)| ≤ D ∧ |(c:ℝ)-avg k (s*(q-1))| ≤ D ∧
      |(e:ℝ)-avg k s| ≤ D := by
  have hD := (threshold_nonneg _ _ _ _).trans hd
  have hb := (window_iff hD (by omega : b ≤ q)).mpr hz
  have hc : (b : ℝ) + c + e = q := by exact_mod_cast hrow
  have hi := mean_identity p
  have ht := mean_tip p
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  refine ⟨hb,abs_le.mpr ?_,tip_window p hd (he.imp And.left And.left)⟩
  rcases he with ⟨he,hu⟩ | ⟨he,hl⟩
  · have hx := (Nat.le_floor_iff (add_nonneg (avg_nonneg _ _) hD)).mp
      ((le_min_iff.mp hu).2)
    rw [he,Nat.cast_zero] at hc
    constructor <;> linarith only [hx, hc, hi, ht.1, hb2]
  · have hx := Nat.ceil_le.mp hl
    rw [he,Nat.cast_one] at hc
    constructor <;> linarith only [hx, hc, hi, ht.2, hb1]

/-- The input arrays store a-counts on U and zero-counts off U. -/
def assemble (q : ℕ) (U : Finset (Fin k)) (x y : Fin k → ℕ) : Table k where
  zero i := if i ∈ U then q - x i else y i
  other i := if i ∈ U then x i else q-1-y i
  tip i := if i ∈ U then 0 else 1

theorem partition (p : Params k r s q) :
    ∃ U : Finset (Fin k), U.card = r ∧ (univ \ U).card = s := by
  have h0 : r ≤ (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    have := p.parts
    omega
  obtain ⟨U, _, hU⟩ := exists_subset_card_eq h0
  refine ⟨U,hU,?_⟩
  rw [card_sdiff (subset_univ _), card_univ, Fintype.card_fin,hU]
  have := p.parts
  omega

theorem assemble_valid (p : Params k r s q) (U : Finset (Fin k)) (x y : Fin k → ℕ)
    (hr : U.card = r) (hs : (univ \ U).card = s)
    (hx : ∀ i ∈ U, x i ≤ q) (hy : ∀ i ∈ univ \ U, y i ≤ q-1)
    (hw : (∑ i ∈ U, x i) = ∑ i ∈ univ \ U, y i) :
    Valid r s q (assemble q U x y) := by
  let M := assemble q U x y
  have hq := p.qpos
  have row : ∀ i, M.zero i + M.other i + M.tip i = q := by
    intro i
    by_cases h : i ∈ U
    · have := hx i h
      simp only [M, assemble, if_pos h]
      omega
    · have := hy i (mem_sdiff.mpr ⟨mem_univ i,h⟩)
      simp only [M, assemble, if_neg h]
      omega
  have zeros : (∑ i, M.zero i) = r*q := by
    have he : (∑ i ∈ U, M.zero i) + (∑ i ∈ U, x i) = r*q := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i ∈ U, q := sum_congr rfl fun i hi => by
          simpa only [M, assemble, if_pos hi] using Nat.sub_add_cancel (hx i hi)
        _ = _ := by simp [hr]
    have hh : (∑ i ∈ univ \ U, M.zero i) = ∑ i ∈ univ \ U, y i :=
      sum_congr rfl fun i hi => by simp [M, assemble, (mem_sdiff.mp hi).2]
    rw [← sum_sdiff (f := M.zero) (subset_univ U), hh, ← hw, add_comm]
    exact he
  have tips : (∑ i, M.tip i) = s := by
    have h1 : (∑ i ∈ U, M.tip i) = 0 :=
      sum_eq_zero fun i hi => by simp [M, assemble, hi]
    have h2 : (∑ i ∈ univ \ U, M.tip i) = ∑ _i ∈ univ \ U, 1 :=
      sum_congr rfl fun i hi => by simp [M, assemble, (mem_sdiff.mp hi).2]
    rw [← sum_sdiff (f := M.tip) (subset_univ U), h1,h2]
    simp [hs]
  refine ⟨row,zeros,?_,tips⟩
  have hn : (∑ i, (M.zero i + M.other i + M.tip i)) = k*q := by
    simp [row]
  rw [sum_add_distrib, sum_add_distrib, zeros,tips] at hn
  change (∑ i, M.other i) = s*(q-1)
  have := p.mass
  omega

theorem assemble_loss (q : ℕ) (U : Finset (Fin k)) (x y : Fin k → ℕ) :
    loss (assemble q U x y) = ∑ i ∈ U, x i := by
  unfold loss
  calc
    _ = ∑ i, if i ∈ U then x i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ U <;> simp [assemble,h]
    _ = _ := by rw [← sum_filter]; simp

/-- Unconstrained witness, explicit for any prescribed set of r slots. -/
def pure (q : ℕ) (U : Finset (Fin k)) : Table k :=
  assemble q U (fun _ => 0) (fun _ => 0)

theorem pure_allocation (p : Params k r s q) (U : Finset (Fin k))
    (hu : U.card = r) : Valid r s q (pure q U) ∧ loss (pure q U) = 0 := by
  have hs : (univ \ U).card = s := by
    rw [card_sdiff (subset_univ _), card_univ, Fintype.card_fin,hu]
    have := p.parts
    omega
  unfold pure
  exact ⟨assemble_valid p _ _ _ hu hs (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (by simp), by simp [assemble_loss]⟩

/-- Fix U to be the first r slots. At the optimum w copies of a
go into U and w copies of zero go into its complement. -/
def allocation (k r q w : ℕ) : Table k :=
  let U : Finset (Fin k) := initial univ r
  assemble q U (fill U w) (fill (univ \ U) w)

theorem allocation_exact (p : Params k r s q) (hd : threshold k r s q ≤ D) :
    let T := allocation k r q (price k r s q D)
    Valid r s q T ∧ radius p T ≤ D ∧ loss T = price k r s q D := by
  let U : Finset (Fin k) := initial univ r
  let x := fill U (price k r s q D)
  let y := fill (univ \ U) (price k r s q D)
  have hU : U.card = r := (initial_spec univ (by
    rw [card_univ,Fintype.card_fin]
    have := p.parts
    omega : r ≤ (univ : Finset (Fin k)).card)).2
  have hV : (univ \ U).card = s := by
    rw [card_sdiff (subset_univ _),card_univ,Fintype.card_fin,hU]
    have := p.parts
    omega
  have hUpos : 0 < U.card := by rw [hU]; exact p.rpos
  have hVpos : 0 < (univ \ U).card := by rw [hV]; exact p.spos
  have hUlo : U.card * (q-hi k q (r*q) D) ≤ price k r s q D := by
    rw [hU]; exact le_max_left _ _
  have hVlo : (univ \ U).card * lo k (r*q) D ≤ price k r s q D := by
    rw [hV]; exact le_max_right _ _
  obtain ⟨hu,hv⟩ := boxes_for_price p hd
  change price k r s q D ≤ r * min (hi k q (s*(q-1)) D) (q-lo k (r*q) D) at hu
  change price k r s q D ≤ s * min (hi k q (r*q) D) (q-1-lo k (s*(q-1)) D) at hv
  -- Rewrite just the cardinal factors. The parameters in price stay fixed.
  obtain ⟨hx,hxb⟩ := group_fill U hUpos hUlo
    (show price k r s q D ≤ U.card * min (hi k q (s*(q-1)) D) (q-lo k (r*q) D)
      by rwa [hU])
  obtain ⟨hy,hyb⟩ := group_fill (univ \ U) hVpos hVlo
    (show price k r s q D ≤ (univ \ U).card *
      min (hi k q (r*q) D) (q-1-lo k (s*(q-1)) D) by rwa [hV])
  have xq : ∀ i ∈ U, x i ≤ q := fun i hi =>
    ((le_min_iff.mp (hxb i hi).2).2).trans (Nat.sub_le _ _)
  have yq : ∀ i ∈ univ \ U, y i ≤ q-1 := fun i hi =>
    ((le_min_iff.mp (hyb i hi).2).2).trans (Nat.sub_le _ _)
  have va := assemble_valid p U x y hU hV xq yq (hx.trans hy.symm)
  refine ⟨va,(radius_le_iff p).mpr ?_,(assemble_loss q U x y).trans hx⟩
  have h0 : lo k (r*q) D ≤ q := by
    have hn : need k (r*q) ≤ D := (le_max_left _ _).trans hd
    have hm : r*q ≤ k*q := by have := p.mass; omega
    exact Nat.le_of_mul_le_mul_left ((window_budget p.kpos hm hn).1.trans hm) p.kpos
  have h1 : lo k (s*(q-1)) D ≤ q-1 := by
    have hn : need k (s*(q-1)) ≤ D :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hd)
    have hm : s*(q-1) ≤ k*q := by have := p.mass; omega
    have hsk : s ≤ k := by have := p.parts; omega
    exact Nat.le_of_mul_le_mul_left ((window_budget p.kpos hm hn).1.trans
      (Nat.mul_le_mul_right _ hsk)) p.kpos
  intro i
  apply slot_windows p hd (va.row i)
  · by_cases h : i ∈ U
    · obtain ⟨hl,hh⟩ := hxb i h
      obtain ⟨_,ht⟩ := le_min_iff.mp hh
      simp only [assemble, if_pos h, x]
      omega
    · obtain ⟨hl,hh⟩ := hyb i (mem_sdiff.mpr ⟨mem_univ i,h⟩)
      simp only [assemble, if_neg h]
      exact ⟨hl,(le_min_iff.mp hh).1⟩
  · by_cases h : i ∈ U
    · left
      simpa [assemble,h] using (le_min_iff.mp (hxb i h).2).1
    · have ht := (le_min_iff.mp (hyb i (mem_sdiff.mpr ⟨mem_univ i,h⟩)).2).2
      right
      refine ⟨by simp [assemble,h],?_⟩
      simpa only [assemble,if_neg h] using
        Nat.le_sub_of_add_le' ((Nat.le_sub_iff_add_le h1).mp ht)

theorem realize (p : Params k r s q) (hd : threshold k r s q ≤ D) :
    ∃ T : Table k, Valid r s q T ∧ radius p T ≤ D ∧ loss T = price k r s q D :=
  ⟨allocation k r q (price k r s q D),allocation_exact p hd⟩

theorem feasible_iff (p : Params k r s q) :
    (∃ T : Table k, Valid r s q T ∧ radius p T ≤ D) ↔ threshold k r s q ≤ D := by
  constructor
  · rintro ⟨T,v,h⟩
    exact necessary p v h
  · intro h
    obtain ⟨T,v,hd,_⟩ := realize p h
    exact ⟨T,v,hd⟩

theorem exact_count (p : Params k r s q) (hd : threshold k r s q ≤ D) :
    IsLeast {w | ∃ T : Table k, Valid r s q T ∧ radius p T ≤ D ∧ loss T = w}
      (price k r s q D) := by
  refine ⟨realize p hd, ?_⟩
  rintro w ⟨T,v,ht,rfl⟩
  exact loss_lower p v ht

/-! ## Equality among arbitrary tables -/

theorem table_eq (T V : Table k) (h : ∀ i, T.zero i = V.zero i ∧
    T.other i = V.other i ∧ T.tip i = V.tip i) : T = V := by
  have hz : T.zero = V.zero := funext fun i => (h i).1
  have ha : T.other = V.other := funext fun i => (h i).2.1
  have he : T.tip = V.tip := funext fun i => (h i).2.2
  cases T
  cases V
  dsimp only at hz ha he
  cases hz
  cases ha
  cases he
  rfl

theorem zero_loss (p : Params k r s q) (v : Valid r s q T) :
    loss T = 0 ↔ ∃ U : Finset (Fin k), U.card = r ∧ T = pure q U := by
  constructor
  · intro h
    have hq := p.qpos
    have he : ∀ i, T.tip i = 0 → T.zero i = q ∧ T.other i = 0 := by
      intro i hi
      have hb := single_le_sum (s := univ)
        (f := fun j => if T.tip j = 0 then T.other j else 0)
        (fun j _ => Nat.zero_le _) (mem_univ i)
      change (if T.tip i = 0 then T.other i else 0) ≤ loss T at hb
      rw [if_pos hi,h] at hb
      have := v.row i
      omega
    obtain ⟨U,hU,hu⟩ := uncovered p v
    let V := univ \ U
    have hv : V.card = s := by
      rw [show V = univ \ U from rfl,card_sdiff (subset_univ _),
        card_univ,Fintype.card_fin,hU]
      have := p.parts
      omega
    have hu0 : (∑ i ∈ U, T.zero i) = r*q := by
      rw [sum_eq_card_nsmul (b := q) (fun i hi => (he i (hu i hi)).1),
        hU,smul_eq_mul]
    have hv0 : (∑ i ∈ V, T.zero i) = 0 := by
      have hh := sum_sdiff (f := T.zero) (subset_univ U)
      rw [hu0,v.zeros] at hh
      exact Nat.add_right_cancel (hh.trans (zero_add _).symm)
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)).mp hv0
    have hv1 : (∑ i ∈ V, T.tip i) = s := by
      have hh := sum_sdiff (f := T.tip) (subset_univ U)
      rwa [sum_eq_zero hu,add_zero,v.tips] at hh
    have hl : ∀ i ∈ V, 1 ≤ T.tip i := by
      intro i hi
      by_contra! h0
      have hb := (he i (by omega)).1
      have := hz i hi
      omega
    have ht : ∀ i ∈ V, T.tip i = 1 := by
      intro i hi
      by_contra hne
      have hb := hl i hi
      have hh : (∑ _j ∈ V, (1:ℕ)) < ∑ j ∈ V, T.tip j := by
        apply sum_lt_sum (f := fun _ => (1 : ℕ)) (g := T.tip) hl
        exact ⟨i,hi,show 1 < T.tip i by omega⟩
      rw [hv1,sum_const,hv,smul_eq_mul,mul_one] at hh
      exact (lt_irrefl _) hh
    refine ⟨U,hU,table_eq _ _ ?_⟩
    intro i
    by_cases hi : i ∈ U
    · obtain ⟨hb,hc⟩ := he i (hu i hi)
      simp [pure,assemble,hi,hb,hc,hu i hi]
    · have hi' : i ∈ V := mem_sdiff.mpr ⟨mem_univ i,hi⟩
      have ha : T.other i = q-1 := by
        have := hz i hi'
        have := ht i hi'
        have := v.row i
        omega
      simp [pure,assemble,hi,hz i hi',ht i hi',ha]
  · rintro ⟨U,hU,rfl⟩
    exact (pure_allocation p U hU).2

/-! ## A parameter giving the required endpoint maximum -/

def ratio (a : ℝ) : ℝ := (1+a)/(1-a)

def shrink (q : ℕ) : ℝ := 1-1/(q:ℝ)

def scale (q : ℕ) : ℝ := Real.log (2*(q:ℝ)) / ((q:ℝ)-1)

def site (q : ℕ) : ℝ := (Real.exp (scale q)-1)/(Real.exp (scale q)+1)

/-- In the paper the last factor is written exp((q-1)λ). -/
structure Good (q : ℕ) (a : ℝ) : Prop where
  left : 0 < a
  right : a < 1
  admissible : (1+a)/(2*(q:ℝ)) * shrink q ^ (q-1) * ratio a ^ (q-1) ≤ 1

theorem ratio_large (g : Good q a) : 1 < ratio a := by
  exact (one_lt_div (sub_pos.mpr g.right)).mpr (by linarith only [g.left])

theorem q_cast (hq : 2 ≤ q) : 1 < (q:ℝ) ∧ (↑(q-1:ℕ) : ℝ) = (q:ℝ)-1 := by
  constructor
  · exact_mod_cast (show 1 < q by omega)
  · rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]

theorem scale_pos (hq : 2 ≤ q) : 0 < scale q := by
  have h := (q_cast hq).1
  exact div_pos (Real.log_pos (by linarith)) (sub_pos.mpr h)

theorem site_range (hq : 2 ≤ q) : 0 < site q ∧ site q < 1 := by
  have h : 1 < Real.exp (scale q) := by
    simpa using Real.exp_lt_exp.mpr (scale_pos hq)
  have hv : 0 < Real.exp (scale q)+1 := by positivity
  exact ⟨div_pos (sub_pos.mpr h) hv,(div_lt_one hv).mpr (by linarith)⟩

theorem site_ratio (q : ℕ) : ratio (site q) = Real.exp (scale q) := by
  have h : 0 < Real.exp (scale q)+1 := by positivity
  have hb : (Real.exp (scale q)-1)/(Real.exp (scale q)+1) < 1 :=
    (div_lt_one h).mpr (by linarith)
  unfold ratio site
  rw [div_eq_iff (sub_pos.mpr hb).ne']
  field_simp
  ring

theorem site_log (q : ℕ) : Real.log (ratio (site q)) = scale q := by
  rw [site_ratio,Real.log_exp]

theorem site_power (hq : 2 ≤ q) : ratio (site q) ^ (q-1) = 2*(q:ℝ) := by
  obtain ⟨hh,he⟩ := q_cast hq
  have hv : 0 < 2*(q:ℝ) := by linarith
  rw [site_ratio, ← Real.exp_nat_mul, he, scale,
    mul_div_cancel₀ _ (sub_pos.mpr hh).ne', Real.exp_log hv]

theorem shrink_pos (hq : 2 ≤ q) : 0 < shrink q := by
  have h := (q_cast hq).1
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (q:ℝ))).mpr h)

/-- Bernoulli's inequality gives (1-1/q)^(q-1) ≤ 1/2. -/
theorem shrink_bound (hq : 2 ≤ q) : 2 * shrink q ^ (q-1) ≤ 1 := by
  obtain ⟨hh,he⟩ := q_cast hq
  have h0 : 0 < (q:ℝ) := by linarith
  have h1 := sub_pos.mpr hh
  have hf : 0 < 1 / ((q:ℝ)-1) := by positivity
  have h2 := one_add_mul_le_pow
    (show (-2 : ℝ) ≤ 1 / ((q:ℝ)-1) by linarith only [hf]) (q-1)
  rw [he, mul_one_div, div_self h1.ne', one_add_one_eq_two] at h2
  have h3 : (1+1/((q:ℝ)-1)) * shrink q = 1 := by
    unfold shrink
    field_simp
  calc
    _ ≤ (1+1/((q:ℝ)-1))^(q-1) * shrink q ^ (q-1) :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg (shrink_pos hq).le _)
    _ = 1 := by rw [← mul_pow, h3, one_pow]

theorem site_good (hq : 2 ≤ q) : Good q (site q) := by
  obtain ⟨ha,hb⟩ := site_range hq
  refine ⟨ha,hb,?_⟩
  have h0 : 0 < (q:ℝ) := by linarith only [(q_cast hq).1]
  rw [site_power hq]
  calc
    _ = (1+site q)*shrink q^(q-1) := by field_simp
    _ ≤ 2*shrink q^(q-1) := mul_le_mul_of_nonneg_right (by linarith only [hb])
      (pow_nonneg (shrink_pos hq).le _)
    _ ≤ 1 := shrink_bound hq

/-- A two-variable weighted AM-GM inequality, including both zero cases. -/
theorem peak_bound (hq : 2 ≤ q) {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : y + z = 1) :
    (q:ℝ)*y*z^(q-1) ≤ shrink q^(q-1) := by
  have hp := shrink_pos hq
  have hn : 0 < q-1 := by omega
  rcases hy.eq_or_lt with h | hy
  · rw [← h,mul_zero,zero_mul]
    exact (pow_nonneg hp.le _)
  rcases hz.eq_or_lt with h | hz
  · rw [← h,zero_pow hn.ne',mul_zero]
    exact (pow_nonneg hp.le _)
  obtain ⟨h1,he⟩ := q_cast hq
  have h0 : 0 < (q:ℝ) := by linarith
  have h2 := sub_pos.mpr h1
  have eq : (↑(q-1:ℕ) : ℝ)*(z/shrink q - 1) = q*z - ((q:ℝ)-1) := by
    have hdiv : shrink q = ((q:ℝ)-1)/q := by
      unfold shrink
      field_simp
    rw [he,mul_sub,mul_one,hdiv,div_div_eq_mul_div]
    field_simp
    ring
  have hy' := Real.log_le_sub_one_of_pos (mul_pos h0 hy)
  have hz' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hz hp))
    (Nat.cast_nonneg (α := ℝ) (q-1))
  rw [eq] at hz'
  have hlog : (q:ℝ)*y*(z/shrink q)^(q-1) ≤ 1 := by
    apply (Real.log_nonpos_iff (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith only [hy',hz',congrArg (fun t : ℝ => (q:ℝ)*t) hs]
  rw [div_pow, ← mul_div_assoc, div_le_one (pow_pos hp _)] at hlog
  exact hlog

/-- One copy of -1 controls any number up to q-1 of the copies of a. -/
theorem endpoint_factor (hq : 2 ≤ q) (g : Good q a) {x : ℝ}
    (hx : -1 ≤ x) (hy : x ≤ 1) {i : ℕ} (hi : i ≤ q-1) :
    |x+1| * |x-a|^i ≤ 2 * (1-a)^i := by
  have hb := sub_pos.mpr g.right
  have hc : 0 < 1+a := by linarith only [g.left]
  have hq' : 0 < (q:ℝ) := by linarith only [(q_cast hq).1]
  have ht : 0 ≤ x+1 := by linarith
  rw [abs_of_nonneg ht]
  have normalized : (x+1) * (|x-a|/(1-a))^i ≤ 2 := by
    by_cases h : |x-a|/(1-a) ≤ 1
    · calc
        _ ≤ 2 * 1 := mul_le_mul (by linarith only [hy])
          (pow_le_one₀ (by positivity) h)
          (by positivity) (by norm_num)
        _ = 2 := by norm_num
    have gt := lt_of_not_ge h
    have hxa : x ≤ a := by
      by_contra! hxa
      have he := (one_lt_div hb).mp gt
      rw [abs_of_nonneg (sub_nonneg.mpr hxa.le)] at he
      linarith only [hy,he]
    have hh := peak_bound hq (div_nonneg ht hc.le)
      (div_nonneg (sub_nonneg.mpr hxa) hc.le)
      (by rw [← add_div]; apply (div_eq_iff hc.ne').mpr; ring)
    have hm : 0 ≤ (1+a)/(2*(q:ℝ)) := by positivity
    have hr : 0 ≤ ratio a := (by norm_num : (0:ℝ) ≤ 1).trans (ratio_large g).le
    calc
      _ ≤ (x+1) * (|x-a|/(1-a))^(q-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ gt.le hi) ht
      _ = 2 * ((1+a)/(2*(q:ℝ)) *
        ((q:ℝ)*((x+1)/(1+a))*((a-x)/(1+a))^(q-1)) * ratio a^(q-1)) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hxa), neg_sub]
          unfold ratio
          rw [show (a-x)/(1-a) = (a-x)/(1+a)*((1+a)/(1-a)) from by
            field_simp, mul_pow]
          field_simp
          ring
      _ ≤ 2 * ((1+a)/(2*(q:ℝ)) * shrink q^(q-1) * ratio a^(q-1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hm)
            (pow_nonneg hr _)) (by norm_num)
      _ ≤ 2 := by linarith only [g.admissible]
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hb _)] at normalized
  exact normalized

/-! ## Polynomial degrees, products, norms and exact cost -/

open Polynomial

/-- b copies of 0, c copies of a, and e copies of -1. -/
def cell (a : ℝ) (b c e : ℕ) : ℝ[X] :=
  X^b * ((X-C a)^c * (X-C (-1))^e)

def factor (a : ℝ) (T : Table k) (i : Fin k) : ℝ[X] :=
  cell a (T.zero i) (T.other i) (T.tip i)

def family (r s q : ℕ) (a : ℝ) : ℝ[X] :=
  cell a (r*q) (s*(q-1)) s

theorem cell_monic (a : ℝ) (b c e : ℕ) : (cell a b c e).Monic :=
  (monic_X.pow b).mul (((monic_X_sub_C a).pow c).mul ((monic_X_sub_C (-1)).pow e))

theorem cell_degree (a : ℝ) (b c e : ℕ) :
    (cell a b c e).natDegree = b+c+e := by
  have hu := (monic_X_sub_C a).pow c
  have hv := (monic_X_sub_C (-1 : ℝ)).pow e
  unfold cell
  rw [natDegree_mul (monic_X.pow b).ne_zero (hu.mul hv).ne_zero,
    natDegree_mul hu.ne_zero hv.ne_zero]
  simp only [natDegree_pow,natDegree_X,natDegree_X_sub_C,mul_one,add_assoc]

theorem family_degree (p : Params k r s q) (a : ℝ) :
    (family r s q a).Monic ∧ (family r s q a).natDegree = k*q := by
  refine ⟨cell_monic _ _ _ _, ?_⟩
  rw [family, cell_degree, p.mass]

theorem factorization (v : Valid r s q T) (a : ℝ) :
    (∀ i, (factor a T i).Monic ∧ (factor a T i).natDegree = q) ∧
    (∏ i, factor a T i) = family r s q a := by
  constructor
  · intro i
    refine ⟨cell_monic _ _ _ _,?_⟩
    rw [factor, cell_degree, v.row i]
  · simp only [family, factor, cell, prod_mul_distrib, prod_pow_eq_pow_sum,
      v.zeros, v.others, v.tips]

theorem cell_value (a x : ℝ) (b c e : ℕ) :
    |(cell a b c e).eval x| = |x|^b * (|x-a|^c * |x+1|^e) := by
  simp [cell,abs_mul,abs_pow]

theorem three_sites (p : Params k r s q) (a x : ℝ) :
    (family r s q a).eval x = 0 ↔ x = 0 ∨ x = a ∨ x = -1 := by
  have hr : r*q ≠ 0 := (Nat.mul_pos p.rpos p.qpos).ne'
  have hn : 0 < q-1 := by have := p.degree; omega
  have hu : s*(q-1) ≠ 0 := (Nat.mul_pos p.spos hn).ne'
  have he := p.spos.ne'
  simp only [family,cell,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
    mul_eq_zero, pow_eq_zero_iff hr, pow_eq_zero_iff hu, pow_eq_zero_iff he,
    sub_eq_zero]

/-- The norm uses a supremum over the whole closed real interval. -/
def intervalNorm (P : ℝ[X]) : ℝ :=
  sSup {w | ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ |P.eval x| = w}

theorem intervalNorm_eq {P : ℝ[X]} {v x : ℝ} (hx : -1 ≤ x) (hy : x ≤ 1)
    (attain : |P.eval x| = v) (upper : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → |P.eval y| ≤ v) :
    intervalNorm P = v := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,hx,hy,attain⟩,?_⟩
  rintro t ⟨y,hu,hv,rfl⟩
  exact upper y hu hv

theorem cell_one (g : Good q a) (b c e : ℕ) :
    |(cell a b c e).eval 1| = (1-a)^c * 2^e := by
  rw [cell_value, abs_one, one_pow, one_mul, abs_of_pos (sub_pos.mpr g.right)]
  norm_num

theorem uncovered_norm (g : Good q a) (b c : ℕ) :
    intervalNorm (cell a b c 0) = (1+a)^c := by
  refine intervalNorm_eq (x := -1) le_rfl (by norm_num) ?_ ?_
  · rw [cell_value, abs_of_nonpos (by linarith only [g.left] : (-1:ℝ)-a ≤ 0)]
    simp [neg_sub, add_comm]
  · intro x hx hy
    have hxa : |x-a| ≤ 1+a := abs_le.mpr
      ⟨by linarith only [hx], by linarith only [hy,g.left]⟩
    have h1 := pow_le_one₀ (abs_nonneg x) (abs_le.mpr ⟨hx,hy⟩) (n := b)
    rw [cell_value,pow_zero,mul_one]
    exact (mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) hxa c)
      (by positivity) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (one_mul _)

theorem covered_norm (hq : 2 ≤ q) (g : Good q a) (b c e : ℕ) (hc : c ≤ q-1) :
    intervalNorm (cell a b c (e+1)) = (1-a)^c * 2^(e+1) := by
  refine intervalNorm_eq (x := 1) (by norm_num) le_rfl (cell_one g _ _ _) ?_
  intro x hx hy
  have h1 := pow_le_one₀ (abs_nonneg x) (abs_le.mpr ⟨hx,hy⟩) (n := b)
  have ht : |x+1| ≤ 2 := abs_le.mpr ⟨by linarith only [hx],by linarith only [hy]⟩
  have hb := sub_pos.mpr g.right
  calc
    _ = |x|^b * ((|x+1| * |x-a|^c) * |x+1|^e) := by
      rw [cell_value,pow_succ]
      ring
    _ ≤ 1 * ((2*(1-a)^c)*2^e) := by
      apply mul_le_mul h1 _ (by positivity) (by norm_num)
      exact mul_le_mul (endpoint_factor hq g hx hy hc)
        (pow_le_pow_left₀ (abs_nonneg _) ht e) (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem cell_norm (hq : 2 ≤ q) (g : Good q a) {b c e : ℕ} (row : b+c+e=q) :
    intervalNorm (cell a b c e) =
      ((1-a)^c * 2^e) * ratio a^(if e=0 then c else 0) := by
  cases e with
  | zero =>
    have hb := sub_pos.mpr g.right
    rw [uncovered_norm g, if_pos rfl, pow_zero, mul_one, ratio, div_pow,
      mul_div_cancel₀ _ (pow_pos hb c).ne']
  | succ e =>
    rw [covered_norm hq g _ _ _ (by omega), if_neg (Nat.succ_ne_zero _),
      pow_zero, mul_one]

theorem family_norm (p : Params k r s q) (g : Good q a) :
    intervalNorm (family r s q a) = (1-a)^(s*(q-1)) * 2^s := by
  refine intervalNorm_eq (x := 1) (by norm_num) le_rfl (cell_one g _ _ _) ?_
  intro x hx hy
  have h0 := pow_le_one₀ (abs_nonneg x) (abs_le.mpr ⟨hx,hy⟩) (n := r*q)
  have h := endpoint_factor p.degree g hx hy (le_refl (q-1))
  have h1 := pow_le_pow_left₀ (by positivity) h s
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (q-1) s,
    mul_comm (|x+1|^s), mul_comm ((2:ℝ)^s)] at h1
  rw [family, cell_value]
  exact (mul_le_mul h0 h1 (by positivity) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (one_mul _)

theorem family_norm_pos (p : Params k r s q) (g : Good q a) :
    0 < intervalNorm (family r s q a) := by
  rw [family_norm p g]
  have := sub_pos.mpr g.right
  positivity

def cost (r s q : ℕ) (a : ℝ) (T : Table k) : ℝ :=
  (∏ i, intervalNorm (factor a T i)) / intervalNorm (family r s q a)

/-- The multiplicative identity before taking logarithms. -/
theorem exact_cost (p : Params k r s q) (g : Good q a) (v : Valid r s q T) :
    cost r s q a T = ratio a ^ loss T := by
  have he :
      (∏ i, intervalNorm (factor a T i)) =
        intervalNorm (family r s q a) * ratio a ^ loss T := by
    simp only [factor, cell_norm p.degree g (v.row _), prod_mul_distrib,
      prod_pow_eq_pow_sum, v.others, v.tips, family_norm p g, loss]
  rw [cost, he, mul_div_cancel_left₀ _ (family_norm_pos p g).ne']

theorem exact_log (p : Params k r s q) (g : Good q a) (v : Valid r s q T) :
    Real.log (cost r s q a T) = Real.log (ratio a) * (loss T : ℝ) := by
  rw [exact_cost p g v, Real.log_pow, mul_comm]

/-! ## Completeness for monic complex factorizations

Reading the three multiplicities from the multiset of roots of each
factor recovers a valid table. The proof does not assume a priori that
the individual factors split or have real coefficients.
-/

theorem coe_real (x : ℝ) : Complex.ofRealHom x = (x:ℂ) := rfl

def liftReal (P : ℝ[X]) : ℂ[X] := P.map Complex.ofRealHom

def readTable (a : ℝ) (F : Fin k → ℂ[X]) : Table k where
  zero i := (F i).roots.count 0
  other i := (F i).roots.count (a:ℂ)
  tip i := (F i).roots.count (-1)

def lifted (a : ℝ) (T : Table k) (i : Fin k) : ℂ[X] :=
  liftReal (factor a T i)

structure Splitting (r s q : ℕ) (a : ℝ) (F : Fin k → ℂ[X]) : Prop where
  monic : ∀ i, (F i).Monic
  degree : ∀ i, (F i).natDegree = q
  whole : (∏ i, F i) = liftReal (family r s q a)

theorem lifted_valid (a : ℝ) (v : Valid r s q T) : Splitting r s q a (lifted a T) := by
  obtain ⟨hf,hp⟩ := factorization v a
  constructor
  · intro i
    exact Monic.map _ (hf i).1
  · intro i
    exact ((hf i).1.natDegree_map _).trans (hf i).2
  · rw [← hp]
    simp only [lifted, liftReal, Polynomial.map_prod]

theorem mapped_roots (a : ℝ) (b c e : ℕ) :
    (liftReal (cell a b c e)).roots =
    b • ({0} : Multiset ℂ) + (c • {(a:ℂ)} + e • {(-1:ℂ)}) := by
  have mon := ((monic_X_sub_C (a:ℂ)).pow c).mul
    ((monic_X_sub_C (-1:ℂ)).pow e)
  simp only [liftReal,cell,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,coe_real,Complex.ofReal_neg,
    Complex.ofReal_one]
  rw [roots_mul ((monic_X.pow b).mul mon).ne_zero,roots_mul mon.ne_zero,
    roots_X_pow,roots_pow,roots_pow,roots_X_sub_C,roots_X_sub_C]

theorem mapped_card (a : ℝ) (b c e : ℕ) :
    (liftReal (cell a b c e)).roots.card = b+c+e := by
  rw [mapped_roots]
  simp only [Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,mul_one,
    add_assoc]

theorem mapped_count (g : Good q a) (b c e : ℕ) :
    let R := (liftReal (cell a b c e)).roots
    R.count 0 = b ∧ R.count (a:ℂ) = c ∧ R.count (-1) = e := by
  have ha : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g.left.ne'
  have hb : (a:ℂ) ≠ -1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg]
    exact fun h => (show a ≠ -1 by linarith only [g.left]) (Complex.ofReal_injective h)
  dsimp only
  rw [mapped_roots]
  simp [Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,
    ha,ha.symm,hb,hb.symm]

theorem read_lifted (g : Good q a) (T : Table k) :
    readTable a (lifted a T) = T :=
  table_eq _ _ (fun i => mapped_count g (T.zero i) (T.other i) (T.tip i))

variable {F : Fin k → ℂ[X]}

theorem count_total (h : Splitting r s q a F) (x : ℂ) :
    (∑ i, (F i).roots.count x) = (liftReal (family r s q a)).roots.count x := by
  have hn : (∏ i, F i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (h.monic i).ne_zero)
  rw [← h.whole, roots_prod F univ hn,Multiset.count_bind]
  rfl

theorem recover_roots (g : Good q a) (h : Splitting r s q a F) (i : Fin k) :
    (F i).roots = (lifted a (readTable a F) i).roots := by
  have hc := mapped_count g ((readTable a F).zero i) ((readTable a F).other i)
    ((readTable a F).tip i)
  apply Multiset.ext'
  intro x
  by_cases hx : x = 0
  · subst x
    exact hc.1.symm
  by_cases hy : x = (a:ℂ)
  · subst x
    exact hc.2.1.symm
  by_cases hz : x = -1
  · subst x
    exact hc.2.2.symm
  have ht : (liftReal (family r s q a)).roots.count x = 0 := by
    rw [family,mapped_roots]
    simp [Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,hx,hy,hz]
  have hw : (F i).roots.count x ≤ ∑ j, (F j).roots.count x :=
    single_le_sum (f := fun j => (F j).roots.count x) (fun j _ => Nat.zero_le _)
      (mem_univ i)
  have hz' : (F i).roots.count x = 0 :=
    Nat.eq_zero_of_le_zero (hw.trans_eq ((count_total h x).trans ht))
  rw [hz',lifted,factor,mapped_roots]
  simp [Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,hx,hy,hz]

theorem recover_table (p : Params k r s q) (g : Good q a) (h : Splitting r s q a F) :
    Valid r s q (readTable a F) ∧ F = lifted a (readTable a F) := by
  let T := readTable a F
  have hc := mapped_count g (r*q) (s*(q-1)) s
  have hz : (∑ i, T.zero i) = r*q := (count_total h 0).trans hc.1
  have ha : (∑ i, T.other i) = s*(q-1) := (count_total h (a:ℂ)).trans hc.2.1
  have he : (∑ i, T.tip i) = s := (count_total h (-1)).trans hc.2.2
  have card (i : Fin k) : (F i).roots.card = T.zero i + T.other i + T.tip i := by
    rw [recover_roots g h i]
    exact mapped_card _ _ _ _
  have hle : ∀ i ∈ univ, T.zero i + T.other i + T.tip i ≤ q := by
    intro i _
    rw [← card i, ← h.degree i]
    exact card_roots' (F i)
  have hall : (∑ i, (T.zero i + T.other i + T.tip i)) = ∑ _i : Fin k, q := by
    rw [sum_add_distrib,sum_add_distrib,hz,ha,he,p.mass]
    simp
  have hrow : ∀ i, T.zero i + T.other i + T.tip i = q :=
    fun i => (sum_eq_sum_iff_of_le hle).mp hall i (mem_univ i)
  have hv : Valid r s q T := ⟨hrow,hz,ha,he⟩
  refine ⟨hv,?_⟩
  have hlift := lifted_valid a hv
  funext i
  have hr : (F i).roots.card = (F i).natDegree := by rw [card,hrow,h.degree]
  have h' : (lifted a T i).roots.card = (lifted a T i).natDegree := by
    rw [← show (F i).roots = (lifted a T i).roots from recover_roots g h i,
      hr,h.degree,hlift.degree]
  have h1 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (h.monic i) hr
  rw [recover_roots g h i] at h1
  exact h1.symm.trans (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hlift.monic i) h')

def complexNorm (P : ℂ[X]) : ℝ :=
  sSup {w | ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ ‖P.eval (x:ℂ)‖ = w}

theorem mapped_norm (P : ℝ[X]) : complexNorm (liftReal P) = intervalNorm P := by
  have hm (x : ℝ) : ‖(liftReal P).eval (x:ℂ)‖ = |P.eval x| := by
    change ‖(P.map Complex.ofRealHom).eval (Complex.ofRealHom x)‖ = _
    rw [eval_map,eval₂_at_apply,coe_real,Complex.norm_real,Real.norm_eq_abs]
  unfold complexNorm intervalNorm
  simp only [hm]

def complexCost (r s q : ℕ) (a : ℝ) (F : Fin k → ℂ[X]) : ℝ :=
  (∏ i, complexNorm (F i)) / complexNorm (liftReal (family r s q a))

theorem lifted_cost (r s q : ℕ) (a : ℝ) (T : Table k) :
    complexCost r s q a (lifted a T) = cost r s q a T := by
  simp only [complexCost,lifted,mapped_norm,cost]

/-- Equality of feasible cost sets, with any predicate on the recovered table. -/
theorem cost_sets (p : Params k r s q) (g : Good q a) (Cnd : Table k → Prop) :
    {z | ∃ F : Fin k → ℂ[X], Splitting r s q a F ∧ Cnd (readTable a F) ∧
        complexCost r s q a F = z} =
    {z | ∃ T : Table k, Valid r s q T ∧ Cnd T ∧ cost r s q a T = z} := by
  ext z
  constructor
  · rintro ⟨F,h,hc,rfl⟩
    obtain ⟨hv,he⟩ := recover_table p g h
    refine ⟨readTable a F,hv,hc,?_⟩
    exact (lifted_cost _ _ _ a _).symm.trans
      (congrArg (complexCost r s q a) he.symm)
  · rintro ⟨T,h,hc,rfl⟩
    exact ⟨lifted a T,lifted_valid a h,by rwa [read_lifted g],lifted_cost _ _ _ _ _⟩

/-! ## The two exact minima and the extremal example -/

def unconstrained (k r s q : ℕ) (a : ℝ) : Set ℝ :=
  {z | ∃ T : Table k, Valid r s q T ∧ cost r s q a T = z}

def constrained (p : Params k r s q) (a D : ℝ) : Set ℝ :=
  {z | ∃ T : Table k, Valid r s q T ∧ radius p T ≤ D ∧ cost r s q a T = z}

theorem unit_minimum (p : Params k r s q) (g : Good q a) :
    IsLeast (unconstrained k r s q a) 1 := by
  constructor
  · obtain ⟨U,hU,_⟩ := partition p
    obtain ⟨v,hv⟩ := pure_allocation p U hU
    exact ⟨pure q U,v,by rw [exact_cost p g v,hv,pow_zero]⟩
  · rintro z ⟨T,v,rfl⟩
    rw [exact_cost p g v]
    exact one_le_pow₀ (ratio_large g).le

theorem optimal_iff (p : Params k r s q) (g : Good q a) (v : Valid r s q T) :
    cost r s q a T = 1 ↔ ∃ U : Finset (Fin k), U.card = r ∧ T = pure q U := by
  rw [← zero_loss p v]
  constructor
  · intro he
    have hl := exact_log p g v
    rw [he,Real.log_one] at hl
    have hz := (mul_eq_zero.mp hl.symm).resolve_left (Real.log_pos (ratio_large g)).ne'
    exact_mod_cast hz
  · intro h
    rw [exact_cost p g v,h,pow_zero]

/-- Every valid table, with any distribution of the s endpoint copies. -/
theorem log_lower (p : Params k r s q) (g : Good q a) (v : Valid r s q T)
    (hd : radius p T ≤ D) :
    Real.log (ratio a) * (price k r s q D : ℝ) ≤ Real.log (cost r s q a T) := by
  rw [exact_log p g v]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast loss_lower p v hd)
    (Real.log_pos (ratio_large g)).le

theorem constrained_least (p : Params k r s q) (g : Good q a)
    (hd : threshold k r s q ≤ D) :
    IsLeast (constrained p a D) (ratio a ^ price k r s q D) := by
  constructor
  · obtain ⟨T,v,hv,hw⟩ := realize p hd
    exact ⟨T,v,hv,by rw [exact_cost p g v,hw]⟩
  · rintro z ⟨T,v,hv,rfl⟩
    rw [exact_cost p g v]
    exact pow_le_pow_right₀ (ratio_large g).le (loss_lower p v hv)

/-- Exact log price in the full parameter range of the three-site family. -/
theorem radius_price (p : Params k r s q) (g : Good q a)
    (hd : threshold k r s q ≤ D) :
    Real.log (sInf (constrained p a D)) =
      Real.log (ratio a) * (price k r s q D : ℝ) := by
  rw [(constrained_least p g hd).csInf_eq,Real.log_pow,mul_comm]

theorem canonical_price (p : Params k r s q) (hd : threshold k r s q ≤ D) :
    Real.log (sInf (constrained p (site q) D)) =
      scale q * (price k r s q D : ℝ) := by
  rw [radius_price p (site_good p.degree) hd,site_log]

theorem radius_log_bound (p : Params k 1 s q) (v : Valid 1 s q T) :
    ((1 - 1 / (k : ℝ))*q - radius p T) / ((q : ℝ)-1) * Real.log (2*(q:ℝ))
      ≤ Real.log (cost 1 s q (site q) T) := by
  rw [exact_log p (site_good p.degree) v,site_log]
  calc
    _ = scale q * (limitRadius k q - radius p T) := by
      unfold scale limitRadius
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (radius_loss p v) (scale_pos p.degree).le

theorem optimal_saturates (p : Params k 1 s q) (v : Valid 1 s q T)
    (opt : cost 1 s q (site q) T = 1) :
    radius p T = (1 - 1 / (k : ℝ))*q :=
  extremal_radius p v ((zero_loss p v).mpr
    ((optimal_iff p (site_good p.degree) v).mp opt))

/-- The concrete polynomial at every k ≥ 2 and q ≥ 2. -/
theorem sharp_radius (hk : 2 ≤ k) (hq : 2 ≤ q) :
    let p := Params.of_lt (show 0 < 1 by decide) (show 1 < k by omega) hq
    let a := site q
    let P := family 1 (k-1) q a
    0 < a ∧ a < 1 ∧ P.Monic ∧ P.natDegree = k*q ∧
    (∀ x : ℝ, P.eval x = 0 ↔ x = 0 ∨ x = a ∨ x = -1) ∧
    IsLeast (unconstrained k 1 (k-1) q a) 1 ∧
    ∀ T : Table k, Valid 1 (k-1) q T →
      radius p T ≤ limitRadius k q ∧
      (limitRadius k q - radius p T)/((q:ℝ)-1) * Real.log (2*(q:ℝ))
        ≤ Real.log (cost 1 (k-1) q a T) ∧
      (cost 1 (k-1) q a T = 1 → radius p T = limitRadius k q) := by
  let p := Params.of_lt (show 0 < 1 by decide) (show 1 < k by omega) hq
  have g := site_good hq
  have hm := family_degree p (site q)
  exact ⟨g.left,g.right,hm.1,hm.2,three_sites p _,unit_minimum p g,
    fun _ v => ⟨universal_radius p v,radius_log_bound p v,optimal_saturates p v⟩⟩

/-! ## Consequences for arbitrary monic complex factors -/

def allCosts (k r s q : ℕ) (a : ℝ) : Set ℝ :=
  {z | ∃ F : Fin k → ℂ[X], Splitting r s q a F ∧ complexCost r s q a F = z}

def cappedCosts (p : Params k r s q) (a D : ℝ) : Set ℝ :=
  {z | ∃ F : Fin k → ℂ[X], Splitting r s q a F ∧ radius p (readTable a F) ≤ D ∧
    complexCost r s q a F = z}

theorem all_costs_eq (p : Params k r s q) (g : Good q a) :
    allCosts k r s q a = unconstrained k r s q a := by
  simpa only [allCosts,unconstrained,true_and] using cost_sets p g (fun _ => True)

theorem capped_costs_eq (p : Params k r s q) (g : Good q a) (D : ℝ) :
    cappedCosts p a D = constrained p a D :=
  cost_sets p g (fun T => radius p T ≤ D)

theorem complex_unit (p : Params k r s q) (g : Good q a) :
    IsLeast (allCosts k r s q a) 1 := by
  rw [all_costs_eq p g]
  exact unit_minimum p g

theorem complex_feasible (p : Params k r s q) (g : Good q a) :
    (cappedCosts p a D).Nonempty ↔ threshold k r s q ≤ D := by
  rw [capped_costs_eq p g,← feasible_iff p]
  constructor
  · rintro ⟨_,T,v,h,_⟩
    exact ⟨T,v,h⟩
  · rintro ⟨T,v,h⟩
    exact ⟨_,T,v,h,rfl⟩

theorem complex_exact (p : Params k r s q) (g : Good q a) (h : Splitting r s q a F) :
    complexCost r s q a F = ratio a ^ loss (readTable a F) := by
  obtain ⟨v,he⟩ := recover_table p g h
  exact (congrArg (complexCost r s q a) he).trans
    ((lifted_cost _ _ _ _ _).trans (exact_cost p g v))

/-- The canonical table gives a concrete optimum even among complex factors. -/
theorem explicit_optimum (p : Params k r s q) (g : Good q a)
    (hd : threshold k r s q ≤ D) :
    let T := allocation k r q (price k r s q D)
    let F := lifted a T
    Splitting r s q a F ∧ radius p (readTable a F) ≤ D ∧
    IsLeast (cappedCosts p a D) (complexCost r s q a F) ∧
    Real.log (complexCost r s q a F) = Real.log (ratio a) * price k r s q D := by
  obtain ⟨v,hv,hw⟩ := allocation_exact p hd
  dsimp only
  refine ⟨lifted_valid a v,?_,?_,?_⟩
  · rwa [read_lifted g]
  · rw [capped_costs_eq p g,lifted_cost,exact_cost p g v,hw]
    exact constrained_least p g hd
  · rw [lifted_cost,exact_log p g v,hw]

theorem complex_price (p : Params k r s q) (g : Good q a)
    (hd : threshold k r s q ≤ D) :
    Real.log (sInf (cappedCosts p a D)) =
      Real.log (ratio a) * (price k r s q D : ℝ) := by
  rw [capped_costs_eq p g,radius_price p g hd]

theorem complex_radius (p : Params k 1 s q) (h : Splitting 1 s q (site q) F) :
    let T := readTable (site q) F
    radius p T ≤ limitRadius k q ∧
    (limitRadius k q - radius p T)/((q:ℝ)-1) * Real.log (2*(q:ℝ))
       ≤ Real.log (complexCost 1 s q (site q) F) ∧
    (complexCost 1 s q (site q) F = 1 → radius p T = limitRadius k q) := by
  obtain ⟨v,he⟩ := recover_table p (site_good p.degree) h
  have ht := (congrArg (complexCost 1 s q (site q)) he).trans
    (lifted_cost _ _ _ _ _)
  dsimp only
  rw [ht]
  exact ⟨universal_radius p v,radius_log_bound p v,optimal_saturates p v⟩

/-- Finite form of the uniform assertion about almost optimal costs. -/
theorem near_optimal (p : Params k 1 s q) (h : Splitting 1 s q (site q) F)
    {ε : ℝ} (hb : Real.log (complexCost 1 s q (site q) F) ≤ ε * Real.log (2*(q:ℝ))) :
    limitRadius k q - ε*((q:ℝ)-1) ≤ radius p (readTable (site q) F) := by
  have hp : 0 < Real.log (2*(q:ℝ)) :=
    Real.log_pos (by linarith only [(q_cast p.degree).1])
  have h1 := le_of_mul_le_mul_right ((complex_radius p h).2.1.trans hb) hp
  have h2 := (div_le_iff₀ (sub_pos.mpr (q_cast p.degree).1)).mp h1
  linarith only [h2]

/-! ## Uniform error estimates for the explicit family -/

/-- The two contributions before rounding to integer counts. -/
def continuousPrice (k r s q : ℕ) (D : ℝ) : ℝ :=
  max ((r:ℝ) * max ((q:ℝ)-avg k (r*q)-D) 0)
      ((s:ℝ) * max (avg k (r*q)-D) 0)

/-- This is k times the leading normalized price in the radius profile. -/
def curve (k r s q : ℕ) (D : ℝ) : ℝ :=
  min (r:ℝ) s * max (max (r:ℝ) s / k - D/q) 0

theorem floor_gap (k q m : ℕ) (D : ℝ) (hd : 0 ≤ D) :
    let x := max ((q:ℝ)-avg k m-D) 0
    x ≤ (↑(q-hi k q m D : ℕ) : ℝ) ∧ (↑(q-hi k q m D : ℕ) : ℝ) ≤ x + 1 := by
  dsimp only
  rw [Nat.cast_sub (show hi k q m D ≤ q from min_le_left _ _)]
  have h := Nat.lt_floor_add_one (avg k m + D)
  have hn := add_nonneg (avg_nonneg k m) hd
  · have hf := Nat.floor_le hn
    rcases le_total q ⌊avg k m+D⌋₊ with hq | hq
    · have hx : (q : ℝ) ≤ ↑⌊avg k m+D⌋₊ := by exact_mod_cast hq
      rw [hi,min_eq_left hq,sub_self,max_eq_right (by linarith only [hx,hf] :
        (q:ℝ)-avg k m-D ≤ 0)]
      norm_num
    · have hx : (↑⌊avg k m+D⌋₊ : ℝ) ≤ q := by exact_mod_cast hq
      rw [hi,min_eq_right hq]
      constructor
      · apply max_le <;> linarith only [hx,hf]
      · linarith only [h,le_max_left ((q:ℝ)-avg k m-D) 0]

theorem ceil_gap (x : ℝ) :
    max x 0 ≤ (↑⌈x⌉₊ : ℝ) ∧ (↑⌈x⌉₊ : ℝ) ≤ max x 0 + 1 := by
  refine ⟨max_le (Nat.le_ceil _) (Nat.cast_nonneg _),?_⟩
  by_cases h : 0 ≤ x
  · rw [max_eq_left h]
    exact (Nat.ceil_lt_add_one h).le
  · rw [max_eq_right (le_of_not_ge h), Nat.ceil_eq_zero.mpr (le_of_not_ge h)]
    norm_num

theorem price_rounding (p : Params k r s q) (hd : 0 ≤ D) :
    continuousPrice k r s q D ≤ (price k r s q D : ℝ) ∧
    (price k r s q D : ℝ) ≤ continuousPrice k r s q D + k := by
  have hr : (r:ℝ) ≤ k := by exact_mod_cast (show r ≤ k by have := p.parts; omega)
  have hs : (s:ℝ) ≤ k := by exact_mod_cast (show s ≤ k by have := p.parts; omega)
  obtain ⟨hl,hu⟩ := floor_gap k q (r*q) D hd
  obtain ⟨hl',hu'⟩ := ceil_gap (avg k (r*q)-D)
  rw [price, Nat.cast_max,Nat.cast_mul,Nat.cast_mul,lo,continuousPrice]
  constructor
  · exact max_le_max (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r))
      (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg s))
  · have h1 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) r)
    have h2 := mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α := ℝ) s)
    have h3 := le_max_left ((r:ℝ) * max ((q:ℝ)-avg k (r*q)-D) 0)
      ((s:ℝ) * max (avg k (r*q)-D) 0)
    have h4 := le_max_right ((r:ℝ) * max ((q:ℝ)-avg k (r*q)-D) 0)
      ((s:ℝ) * max (avg k (r*q)-D) 0)
    apply max_le
    · linarith only [h1,h3,hr]
    · linarith only [h2,h4,hs]

theorem price_cap (p : Params k r s q) (hd : 0 ≤ D) : price k r s q D ≤ k*q := by
  have hr : r ≤ k := by have := p.parts; omega
  have hs : s ≤ k := by have := p.parts; omega
  have havg := (avg_le p.kpos).mpr (Nat.mul_le_mul_right q hr)
  have hlo : lo k (r*q) D ≤ q := Nat.ceil_le.mpr (by linarith only [havg,hd])
  exact max_le (Nat.mul_le_mul hr (Nat.sub_le _ _)) (Nat.mul_le_mul hs hlo)

theorem continuous_curve (p : Params k r s q) (hd : 0 ≤ D) :
    continuousPrice k r s q D / q = curve k r s q D := by
  have hk : (0:ℝ) < k := by exact_mod_cast p.kpos
  have hq : (0:ℝ) < q := by exact_mod_cast p.qpos
  have he : (r:ℝ)+s = k := by exact_mod_cast p.parts
  have hm : ((r:ℝ)+s)*avg k (r*q) = r*(q:ℝ) := by
    rw [he, avg, mul_div_cancel₀ _ hk.ne', Nat.cast_mul]
  have hz : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg _
  unfold continuousPrice curve
  rcases le_total (r:ℝ) s with hr | hr
  · have h : (s:ℝ) * (avg k (r*q)-D) ≤ (r:ℝ)*((q:ℝ)-avg k (r*q)-D) := by
      linarith only [hm,mul_le_mul_of_nonneg_right hr hd]
    have h' : (s:ℝ) * max (avg k (r*q)-D) 0 ≤
        (r:ℝ) * max ((q:ℝ)-avg k (r*q)-D) 0 := by
      rw [mul_max_of_nonneg _ _ hs,mul_max_of_nonneg _ _ hz,mul_zero,mul_zero]
      exact max_le_max h le_rfl
    rw [max_eq_left h',min_eq_left hr,max_eq_right hr,mul_div_assoc,
      ← max_div_div_right hq.le,zero_div]
    have hu : ((q:ℝ)-avg k (r*q)-D)/q = (s:ℝ)/k-D/q := by
      rw [avg,Nat.cast_mul]
      field_simp
      linarith only [congrArg (fun x : ℝ => x*q) he]
    rw [hu]
  · have h : (r:ℝ)*((q:ℝ)-avg k (r*q)-D) ≤ (s:ℝ) * (avg k (r*q)-D) := by
      linarith only [hm,mul_le_mul_of_nonneg_right hr hd]
    have h' : (r:ℝ) * max ((q:ℝ)-avg k (r*q)-D) 0 ≤
        (s:ℝ) * max (avg k (r*q)-D) 0 := by
      rw [mul_max_of_nonneg _ _ hz,mul_max_of_nonneg _ _ hs,mul_zero,mul_zero]
      exact max_le_max h le_rfl
    rw [max_eq_right h',min_eq_right hr,max_eq_left hr,mul_div_assoc,
      ← max_div_div_right hq.le,zero_div]
    have hu : (avg k (r*q)-D)/q = (r:ℝ)/k-D/q := by
      rw [avg,Nat.cast_mul]
      field_simp
    rw [hu]

theorem normalization_error {Q K A W : ℝ} (hq : 1 < Q) (ha : 0 ≤ A)
    (hw : A ≤ W) (he : W ≤ A + K) (hc : W ≤ K*Q) :
    A/Q ≤ W/(Q-1) ∧ W/(Q-1) ≤ A/Q + 2*K/(Q-1) := by
  have h0 : 0 < Q := by linarith
  have h1 := sub_pos.mpr hq
  constructor
  · rw [div_le_div_iff₀ h0 h1]
    linarith only [mul_le_mul_of_nonneg_right hw h0.le,ha]
  · rw [← sub_le_iff_le_add]
    rw [← sub_div, div_le_div_iff₀ h1 h0]
    linarith only [mul_le_mul_of_nonneg_right he h0.le,hc,hw]

theorem log_pos (hq : 2 ≤ q) : 0 < Real.log (2*(q:ℝ)) :=
  Real.log_pos (by linarith only [(q_cast hq).1])

theorem normalized_price (p : Params k r s q) (hd : threshold k r s q ≤ D) :
    Real.log (sInf (constrained p (site q) D)) / Real.log (2*(q:ℝ)) =
    (price k r s q D : ℝ) / ((q:ℝ)-1) := by
  have hl := log_pos p.degree
  have hq := sub_pos.mpr (q_cast p.degree).1
  rw [canonical_price p hd,scale]
  field_simp
  ring

/-- A fully explicit error bound. Division by k gives the normalized profile. -/
theorem profile (p : Params k r s q) (hd : threshold k r s q ≤ D) :
    let z := Real.log (sInf (constrained p (site q) D)) / Real.log (2*(q:ℝ))
    curve k r s q D ≤ z ∧ z ≤ curve k r s q D + 2*k/((q:ℝ)-1) := by
  have hD := (threshold_nonneg _ _ _ _).trans hd
  obtain ⟨hw,he⟩ := price_rounding p hD
  have ha : 0 ≤ continuousPrice k r s q D :=
    le_trans (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (le_max_left _ _)
  have hc : (price k r s q D : ℝ) ≤ (k:ℝ)*q := by exact_mod_cast price_cap p hD
  dsimp only
  rw [normalized_price p hd,← continuous_curve p hD]
  exact normalization_error (q_cast p.degree).1 ha hw he hc

/-! ## The lower example for the envelope at three sites -/

def line (k r : ℕ) (d : ℝ) : ℝ :=
  (r:ℝ) * max (1-(r:ℝ)/k-d) 0

theorem small_nonempty (hk : 2 ≤ k) : (Icc 1 (k/2)).Nonempty :=
  nonempty_Icc.mpr (by omega)

def envelope (hk : 2 ≤ k) (d : ℝ) : ℝ :=
  (Icc 1 (k/2)).sup' (small_nonempty hk) (fun i => line k i d)

theorem curve_line (p : Params k r s q) :
    curve k r s q D = line k (min r s) (D/q) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast p.kpos
  have he : (↑(min r s) : ℝ) + ↑(max r s) = k := by
    exact_mod_cast (show min r s + max r s = k by have := p.parts; omega)
  have ht : (↑(max r s) : ℝ) / k = 1 - (↑(min r s) : ℝ)/k := by
    rw [eq_sub_iff_add_eq,← add_div,add_comm,he,div_self hk.ne']
  rw [curve,line,← Nat.cast_min,← Nat.cast_max,ht]

theorem curve_le_envelope (hk : 2 ≤ k) (p : Params k r s q) :
    curve k r s q D ≤ envelope hk (D/q) := by
  have h : min r s ∈ Icc 1 (k/2) := by
    have := p.rpos
    have := p.spos
    have := p.parts
    rw [mem_Icc]
    omega
  rw [curve_line p]
  exact le_sup' (fun i => line k i (D/q)) h

theorem envelope_attained (hk : 2 ≤ k) (hq : 2 ≤ q) (D : ℝ) :
    ∃ r s : ℕ, Params k r s q ∧ r ≤ s ∧ curve k r s q D = envelope hk (D/q) := by
  obtain ⟨r,hr,he⟩ := exists_mem_eq_sup' (small_nonempty hk) (fun i => line k i (D/q))
  obtain ⟨hl,hu⟩ := mem_Icc.mp hr
  have p := Params.of_lt (show 0 < r by omega) (show r < k by omega) hq
  refine ⟨r,k-r,p,by omega,?_⟩
  rw [curve_line p, min_eq_left (show r ≤ k-r by omega)]
  exact he.symm

/-- A log ratio of actual minimum costs, with both minima attained. -/
def premium (p : Params k r s q) (D : ℝ) : ℝ :=
  Real.log (sInf (constrained p (site q) D) /
    sInf (unconstrained k r s q (site q)))

theorem premium_eq (p : Params k r s q) (D : ℝ) :
    premium p D = Real.log (sInf (constrained p (site q) D)) := by
  rw [premium,(unit_minimum p (site_good p.degree)).csInf_eq,div_one]

theorem premium_bounds (p : Params k r s q) (hd : threshold k r s q ≤ D) :
    curve k r s q D * Real.log (2*(q:ℝ)) ≤ premium p D ∧
    premium p D ≤ curve k r s q D * Real.log (2*(q:ℝ)) + 6*k := by
  rw [premium_eq]
  obtain ⟨h1,h2⟩ := profile p hd
  have hq := (q_cast p.degree).1
  have hp := log_pos p.degree
  have hq2 : 2 ≤ (q:ℝ) := by exact_mod_cast p.degree
  have ht : Real.log (2*(q:ℝ)) ≤ 3*((q:ℝ)-1) := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < 2*(q:ℝ)),hq2]
  refine ⟨(le_div_iff₀ hp).mp h1, ((div_le_iff₀ hp).mp h2).trans ?_⟩
  rw [add_mul]
  apply add_le_add le_rfl
  have h3 := sub_pos.mpr hq
  calc
    _ ≤ 2*(k:ℝ)/((q:ℝ)-1) * (3*((q:ℝ)-1)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 6*(k:ℝ) := by field_simp; ring

/-- Upper estimate restricted to this family, with an absolute 6k error. -/
theorem family_upper (hk : 2 ≤ k) (p : Params k r s q) (hd : 1 ≤ D) :
    premium p D ≤ envelope hk (D/q) * Real.log (2*(q:ℝ)) + 6*k := by
  have h := (premium_bounds p ((threshold_le_one _ _ _ _).trans hd)).2
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (curve_le_envelope hk p) (log_pos p.degree).le) le_rfl)

/-- An explicit member of the family realizes the full lower envelope. -/
theorem envelope_witness (hk : 2 ≤ k) (hq : 2 ≤ q) (hd : 1 ≤ D) :
    ∃ r s : ℕ, ∃ p : Params k r s q, r ≤ s ∧
      IsLeast (unconstrained k r s q (site q)) 1 ∧
      envelope hk (D/q) * Real.log (2*(q:ℝ)) ≤ premium p D ∧
      premium p D ≤ envelope hk (D/q) * Real.log (2*(q:ℝ)) + 6*k := by
  obtain ⟨r,s,p,hl,hg⟩ := envelope_attained hk hq D
  have h := (premium_bounds p ((threshold_le_one _ _ _ _).trans hd)).1
  rw [hg] at h
  exact ⟨r,s,p,hl,unit_minimum p (site_good hq),h,family_upper hk p hd⟩

/-! ## Endpoint identities for the envelope -/

def halfProduct (k : ℕ) : ℝ := (↑(k*k/4 : ℕ) : ℝ) / k

theorem half_product (k : ℕ) : k/2 * (k-k/2) = k*k/4 := by
  let j := k/2
  have h : k = 2*j ∨ k = 2*j+1 := by unfold j; omega
  change j*(k-j) = k*k/4
  rcases h with h | h
  · have hs : k-j = j := by omega
    have he : k*k = 4*(j*j) := by
      calc
        _ = (2*j)*(2*j) := congrArg (fun n : ℕ => n*n) h
        _ = _ := by ring
    rw [he,hs,Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  · have hs : k-j = j+1 := by omega
    have he : k*k = 4*(j*(j+1))+1 := by
      calc
        _ = (2*j+1)*(2*j+1) := congrArg (fun n : ℕ => n*n) h
        _ = _ := by ring
    rw [he,hs,Nat.mul_add_div (by decide : 0 < 4)]
    norm_num

theorem line_zero (hk : 2 ≤ k) (hr : r ∈ Icc 1 (k/2)) :
    line k r 0 = (↑(r*(k-r) : ℕ) : ℝ) / k := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl := (mem_Icc.mp hr).2
  have hle : r ≤ k := by omega
  have h0 : (r:ℝ)/k ≤ 1 := (div_le_one hk0).mpr (by exact_mod_cast hle)
  rw [line,sub_zero,max_eq_left (sub_nonneg.mpr h0),Nat.cast_mul,Nat.cast_sub hle]
  field_simp

theorem envelope_at_zero (hk : 2 ≤ k) : envelope hk 0 = halfProduct k := by
  have h : k/2 ∈ Icc 1 (k/2) := mem_Icc.mpr ⟨by omega,le_rfl⟩
  apply le_antisymm
  · apply sup'_le
    intro i hi
    rw [line_zero hk hi,halfProduct,← half_product]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
    have h1 := (mem_Icc.mp hi).2
    have h2 : i*(k-i) ≤ k/2*(k-k/2) := by
      have h3 : k-i = k-k/2 + (k/2-i) := by omega
      have h4 : i + (k/2-i) = k/2 := by omega
      have h5 := Nat.mul_le_mul_right (k/2-i) (show i ≤ k-k/2 by omega)
      calc
        _ = i*(k-k/2) + i*(k/2-i) := by rw [← mul_add,← h3]
        _ ≤ i*(k-k/2)+(k/2-i)*(k-k/2) := Nat.add_le_add_left
          (by rwa [mul_comm (k/2-i)]) _
        _ = _ := by rw [← add_mul,h4]
    exact_mod_cast h2
  · have hl : line k (k/2) 0 ≤ envelope hk 0 := le_sup' (fun i => line k i 0) h
    rw [line_zero hk h,half_product] at hl
    exact hl

theorem envelope_vanishes (hk : 2 ≤ k) {d : ℝ} (hd : 1-1/(k:ℝ) ≤ d) :
    envelope hk d = 0 := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (small_nonempty hk) (fun i => line k i d)
  have hh : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  have hu := div_le_div_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) k)
  rw [envelope,he,line,max_eq_right (by linarith only [hd,hu] :
      1-(i:ℝ)/k-d ≤ 0),mul_zero]

/-! ## Numerical approximation of the maximum over r -/

def apex (d : ℝ) : ℝ := (max (1-d) 0)^2 / 4

theorem line_normalized (k r : ℕ) (d : ℝ) :
    line k r d / k = ((r:ℝ)/k) * max (1-d-(r:ℝ)/k) 0 := by
  rw [line,show 1-(r:ℝ)/k-d = 1-d-(r:ℝ)/k by ring, div_mul_eq_mul_div]

theorem line_upper (k r : ℕ) (d : ℝ) : line k r d / k ≤ apex d := by
  rw [line_normalized,apex]
  have hr : 0 ≤ (r:ℝ)/k := by positivity
  by_cases he : 1-d-(r:ℝ)/k ≤ 0
  · rw [max_eq_right he,mul_zero]
    positivity
  · have hb : 0 ≤ 1-d := by linarith only [hr,lt_of_not_ge he]
    rw [max_eq_left (lt_of_not_ge he).le,max_eq_left hb]
    linarith only [sq_nonneg ((1-d)/2 - (r:ℝ)/k)]

/-- Rounding down the vertex and using slot count one if it rounds to zero.
The grid error is at most 1/k^2, including a vertex outside the grid. -/
theorem line_near (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    ∃ j ∈ Icc 1 (k/2), apex d - 1/(k:ℝ)^2 ≤ line k j d / k := by
  let t := max (1-d) 0
  have ht : 0 ≤ t := le_max_right _ _
  have ht1 : t ≤ 1 := max_le (by linarith) (by norm_num)
  have h0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  let y := (k:ℝ)*t/2
  let j := max 1 ⌊y⌋₊
  have hy : 0 ≤ y := by unfold y; positivity
  have hfl := Nat.floor_le hy
  have hlo := Nat.lt_floor_add_one y
  have hf : 2*⌊y⌋₊ ≤ k := by
    have ht2 := mul_le_mul_of_nonneg_left ht1 h0.le
    have ha : (2:ℝ)*⌊y⌋₊ ≤ (k:ℝ) := by
      unfold y at hfl
      linarith only [ht2,hfl]
    exact_mod_cast ha
  have hh : j ∈ Icc 1 (k/2) := mem_Icc.mpr
    ⟨le_max_left _ _, max_le (by omega) (by omega)⟩
  have hlow : y-1 ≤ (j:ℝ) := by
    have hu : (↑⌊y⌋₊ : ℝ) ≤ j := by exact_mod_cast (le_max_right 1 ⌊y⌋₊)
    linarith only [hlo,hu]
  have hhigh : (j:ℝ) ≤ y+1 := by
    rw [show j = max 1 ⌊y⌋₊ from rfl,Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith only [hy]) (by linarith only [hfl])
  have hab : |(j:ℝ)/k - t/2| ≤ 1/(k:ℝ) := by
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ h0, add_mul, neg_mul, div_mul_cancel₀ _ h0.ne']
      unfold y at hlow
      linarith only [hlow]
    · rw [sub_le_iff_le_add,div_le_iff₀ h0]
      unfold y at hhigh
      rw [add_mul,div_mul_cancel₀ _ h0.ne']
      linarith only [hhigh]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs,div_pow,one_pow] at hsq
  have hratio : 0 ≤ (j:ℝ)/k := by positivity
  have hv : t - (j:ℝ)/k ≤ max (1-d-(j:ℝ)/k) 0 := by
    by_cases hh' : 1-d ≤ 0
    · rw [show t = 0 from max_eq_right hh']
      exact le_trans (by linarith : (0:ℝ)-(j:ℝ)/k ≤ 0) (le_max_right _ _)
    · rw [show t = 1-d from max_eq_left (lt_of_not_ge hh').le]
      exact le_max_left _ _
  refine ⟨j,hh,?_⟩
  rw [line_normalized]
  change t^2 / 4 - 1/(k:ℝ)^2 ≤ _
  linarith only [hsq, mul_le_mul_of_nonneg_left hv hratio]

theorem envelope_bounds (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    apex d - 1/(k:ℝ)^2 ≤ envelope hk d / k ∧ envelope hk d / k ≤ apex d := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  constructor
  · obtain ⟨j,hj,he⟩ := line_near hk hd
    exact he.trans (div_le_div_of_nonneg_right
      (le_sup' (fun i => line k i d) hj) hk0.le)
  · obtain ⟨j,_,he⟩ := exists_mem_eq_sup' (small_nonempty hk) (fun i => line k i d)
    rw [envelope,he]
    exact line_upper _ _ _

theorem normalized_premium (p : Params k r s q) (hd : threshold k r s q ≤ D) :
    let x := premium p D / ((k:ℝ)*Real.log (2*(q:ℝ)))
    curve k r s q D / k ≤ x ∧ x ≤ curve k r s q D / k + 2/((q:ℝ)-1) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast p.kpos
  have hq := sub_pos.mpr (q_cast p.degree).1
  obtain ⟨hl,hu⟩ := profile p hd
  have he : 2*(k:ℝ) / ((q:ℝ)-1) / k = 2 / ((q:ℝ)-1) := by field_simp; ring
  dsimp only
  rw [premium_eq, mul_comm (k:ℝ), ← div_div]
  refine ⟨div_le_div_of_nonneg_right hl hk.le,?_⟩
  have hh := div_le_div_of_nonneg_right hu hk.le
  rw [add_div,he] at hh
  exact hh

/-- An upper bound for every member and a matching lower witness. -/
theorem family_grid (hk : 2 ≤ k) (hq : 2 ≤ q) (hd : 1 ≤ D) :
    (∀ r s : ℕ, ∀ p : Params k r s q,
      premium p D / ((k:ℝ)*Real.log (2*(q:ℝ))) ≤ apex (D/q) + 2/((q:ℝ)-1)) ∧
    ∃ r s : ℕ, ∃ p : Params k r s q,
      apex (D/q) - 1/(k:ℝ)^2 ≤ premium p D / ((k:ℝ)*Real.log (2*(q:ℝ))) := by
  have h0 : 0 ≤ D := by linarith
  obtain ⟨hl,hu⟩ := envelope_bounds hk (show 0 ≤ D/(q:ℝ) by positivity)
  constructor
  · intro r s p
    have hh := (normalized_premium p ((threshold_le_one _ _ _ _).trans hd)).2
    exact hh.trans (add_le_add ((div_le_div_of_nonneg_right
      (curve_le_envelope hk p) (Nat.cast_nonneg k)).trans hu) le_rfl)
  · obtain ⟨r,s,p,_,he⟩ := envelope_attained hk hq D
    rw [← he] at hl
    exact ⟨r,s,p,hl.trans (normalized_premium p ((threshold_le_one _ _ _ _).trans hd)).1⟩

/-! ## A worked example at the feasibility threshold -/

theorem sample_parameters : Params 4 1 3 5 := ⟨rfl,by decide,by decide,by decide⟩

theorem sample_price : threshold 4 1 3 5 = 3/4 ∧ price 4 1 3 5 (3/4) = 3 := by
  have hf : ⌊(5:ℝ)/4⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hc : ⌈(5:ℝ)/4⌉₊ = 2 := (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr (by norm_num)
  have hg : ⌊(3:ℝ)/4⌋₊ = 0 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hj : ⌈(3:ℝ)/4⌉₊ = 1 := (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr (by norm_num)
  have hh : ⌊(3:ℝ)⌋₊ = 3 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hu : ⌈(3:ℝ)⌉₊ = 3 := (Nat.ceil_eq_iff (by decide : 3 ≠ 0)).mpr (by norm_num)
  have ht : ⌊(5:ℝ)/4 + 3/4⌋₊ = 2 :=
    (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hl : ⌈(5:ℝ)/4 - 3/4⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr (by norm_num)
  have h0 : avg 4 (1*5) = (5:ℝ)/4 := by norm_num [avg]
  have h1 : avg 4 (3*(5-1)) = (3:ℝ) := by norm_num [avg]
  have h2 : avg 4 3 = (3:ℝ)/4 := by norm_num [avg]
  simp only [threshold,price,hi,lo,need,h0,h1,h2,hf,hc,hg,hj,hh,hu,ht,hl]
  norm_num [max_def,min_def]

theorem sample_log :
    Real.log (sInf (cappedCosts sample_parameters (site 5) (3/4))) =
      (3/4)*Real.log 10 := by
  rw [capped_costs_eq sample_parameters (site_good (by decide : 2 ≤ 5)),
    canonical_price sample_parameters sample_price.1.le,sample_price.2,scale]
  norm_num
  ring

#print axioms Params.kpos
#print axioms Params.qpos
#print axioms Params.mass
#print axioms Params.of_lt
#print axioms radius_le_iff
#print axioms avg_nonneg
#print axioms need_nonneg
#print axioms threshold_nonneg
#print axioms le_avg
#print axioms avg_le
#print axioms need_le_one
#print axioms threshold_le_one
#print axioms need_iff
#print axioms window_iff
#print axioms window_budget
#print axioms sum_nat_bounds
#print axioms one_site_necessary
#print axioms necessary
#print axioms need_fraction
#print axioms phase_sum
#print axioms deal_telescope
#print axioms deal_sum
#print axioms deal_window
#print axioms cycle_tally
#print axioms general_feasible
#print axioms universal_deviation
#print axioms universal_radius
#print axioms uncovered
#print axioms uncovered_one
#print axioms loss_lower
#print axioms radius_loss
#print axioms extremal_radius
#print axioms initial_spec
#print axioms group_fill
#print axioms lower_transfer
#print axioms upper_transfer
#print axioms fits_boxes
#print axioms boxes_for_price
#print axioms mean_identity
#print axioms mean_tip
#print axioms tip_window
#print axioms slot_windows
#print axioms partition
#print axioms assemble_valid
#print axioms assemble_loss
#print axioms pure_allocation
#print axioms allocation_exact
#print axioms realize
#print axioms feasible_iff
#print axioms exact_count
#print axioms table_eq
#print axioms zero_loss
#print axioms ratio_large
#print axioms q_cast
#print axioms scale_pos
#print axioms site_range
#print axioms site_ratio
#print axioms site_log
#print axioms site_power
#print axioms shrink_pos
#print axioms shrink_bound
#print axioms site_good
#print axioms peak_bound
#print axioms endpoint_factor
#print axioms cell_monic
#print axioms cell_degree
#print axioms family_degree
#print axioms factorization
#print axioms cell_value
#print axioms three_sites
#print axioms intervalNorm_eq
#print axioms cell_one
#print axioms uncovered_norm
#print axioms covered_norm
#print axioms cell_norm
#print axioms family_norm
#print axioms family_norm_pos
#print axioms exact_cost
#print axioms exact_log
#print axioms coe_real
#print axioms lifted_valid
#print axioms mapped_roots
#print axioms mapped_card
#print axioms mapped_count
#print axioms read_lifted
#print axioms count_total
#print axioms recover_roots
#print axioms recover_table
#print axioms mapped_norm
#print axioms lifted_cost
#print axioms cost_sets
#print axioms unit_minimum
#print axioms optimal_iff
#print axioms log_lower
#print axioms constrained_least
#print axioms radius_price
#print axioms canonical_price
#print axioms radius_log_bound
#print axioms optimal_saturates
#print axioms sharp_radius
#print axioms all_costs_eq
#print axioms capped_costs_eq
#print axioms complex_unit
#print axioms complex_feasible
#print axioms complex_exact
#print axioms explicit_optimum
#print axioms complex_price
#print axioms complex_radius
#print axioms near_optimal
#print axioms floor_gap
#print axioms ceil_gap
#print axioms price_rounding
#print axioms price_cap
#print axioms continuous_curve
#print axioms normalization_error
#print axioms log_pos
#print axioms normalized_price
#print axioms profile
#print axioms small_nonempty
#print axioms curve_line
#print axioms curve_le_envelope
#print axioms envelope_attained
#print axioms premium_eq
#print axioms premium_bounds
#print axioms family_upper
#print axioms envelope_witness
#print axioms half_product
#print axioms line_zero
#print axioms envelope_at_zero
#print axioms envelope_vanishes
#print axioms line_normalized
#print axioms line_upper
#print axioms line_near
#print axioms envelope_bounds
#print axioms normalized_premium
#print axioms family_grid
#print axioms sample_parameters
#print axioms sample_price
#print axioms sample_log

end RadiusPrice
