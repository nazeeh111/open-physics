import MQSP.Normal
import MQSP.Projection

/-!
A separate finite branching search on specified pairs. It returns actual
signal orders with unit complex phases. The number of allowed last phases
is finite by the leading coefficient argument. It is not the greedy CDA.
-/
noncomputable section
namespace MQSP
open ComplexConjugate
open scoped Classical

variable {m n : ℕ} {r : Row m} {u : ℂ}

def root (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)

theorem root_sq (z : ℂ) (hz : z ≠ 0) : (root z)^2 = z := by
  rw [root, sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

def both (z : ℂ) : Finset ℂ := {root z, -root z}

theorem mem_both {a b : ℂ} (ha : a ≠ 0) (he : a^2 = b) : a ∈ both b := by
  have h := sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (root_sq b (by rw [← he]; exact pow_ne_zero _ ha)).symm)
  simpa only [both, Finset.mem_insert, Finset.mem_singleton] using h

/-- Try the two signs and both square roots at every nonzero coefficient of Q. -/
def trials (r : Row m) : Finset ℂ :=
  (r.2.support.biUnion fun w =>
    both (r.1 w / r.2 w) ∪ both (-(r.1 w / r.2 w))).filter unitPhase

theorem trials_unit (ht : u ∈ trials r) : unitPhase u :=
  (Finset.mem_filter.mp ht).2

theorem detects.mem (h : detects r u) (hu : unitPhase u) : u ∈ trials r := by
  obtain ⟨w, hn, he⟩ := h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨w, Finsupp.mem_support_iff.mpr hn, ?_⟩, hu⟩
  rw [Finset.mem_union]
  rcases he with he | he
  · exact Or.inl (mem_both hu.ne_zero (by rw [he, mul_div_cancel_right₀ _ hn]))
  · exact Or.inr (mem_both hu.ne_zero (by rw [he, mul_div_cancel_right₀ _ hn, neg_neg]))

/-- A word with its initial phase and one signal/phase pair at each node. -/
inductive Circuit (m : ℕ)
  | start : ℂ → Circuit m
  | append : Circuit m → Fin m → ℂ → Circuit m

namespace Circuit

def row : Circuit m → Row m
  | start z => (scalar z, 0)
  | append c j z => turn z (push (axis j) c.row)

def steps : Circuit m → ℕ
  | start _ => 0
  | append c _ _ => c.steps + 1

def valid : Circuit m → Prop
  | start z => unitPhase z
  | append c _ z => c.valid ∧ unitPhase z

theorem valid_legal {c : Circuit m} (h : c.valid) : legal c.steps c.row := by
  induction c with
  | start z => exact Word.start z h
  | append _ j z ih => exact (ih h.1).step j z h.2

def pad (j : Fin m) (c : Circuit m) :=
  (c.append j Complex.I).append j (conj Complex.I)

theorem pad_row (j : Fin m) (c : Circuit m) : (c.pad j).row = c.row := by
  rw [pad, row, row, push_imag _ _ Complex.conj_I, turn_cancel i_phase, push_push,
    add_neg_cancel, push_zero]

theorem pad_valid (j : Fin m) {c : Circuit m} (h : c.valid) : (c.pad j).valid :=
  ⟨⟨h, i_phase⟩, i_phase.bar⟩

end Circuit

def initialRow (r : Row m) : Prop :=
  unitPhase (r.1 0) ∧ (scalar (r.1 0), (0 : Laurent m)) = r

theorem legal_zero_iff (r : Row m) : legal 0 r ↔ initialRow r := by
  rcases r with ⟨P,Q⟩
  constructor
  · intro h
    change Word 0 P Q at h
    cases h with
    | start z hz =>
      have he : (scalar z : Laurent m) (0 : Lattice m) = z := by
        simp [scalar, AddMonoidAlgebra.single_apply]
      simpa only [initialRow, he, and_true] using hz
  · rintro ⟨hu, he⟩
    rw [← he]
    exact Word.start _ hu

/-- j₀ is any available coordinate for identity padding. -/
def search (j₀ : Fin m) : ℕ → Row m → Finset (Circuit m)
  | 0, s => if initialRow s then {Circuit.start (s.1 0)} else ∅
  | t+1, s =>
    (if 0 < t then (search j₀ (t-1) s).image (Circuit.pad j₀) else ∅) ∪
    (Finset.univ.biUnion fun j : Fin m =>
      (trials s).biUnion fun z =>
        (search j₀ t (peel j z s)).image fun c => Circuit.append c j z)
termination_by n _ => n

theorem search_sound (j₀ : Fin m) (n : ℕ) (s : Row m) (c : Circuit m)
    (hc : c ∈ search j₀ n s) : c.valid ∧ c.steps = n ∧ c.row = s := by
  induction n using Nat.strong_induction_on generalizing s c with
  | h n ih =>
    cases n with
    | zero =>
      rw [search] at hc
      split at hc
      · rename_i h
        rw [Finset.mem_singleton] at hc
        subst c
        exact ⟨h.1, rfl, h.2⟩
      · simp at hc
    | succ t =>
      rw [search, Finset.mem_union] at hc
      rcases hc with hc | hc
      · split at hc
        · rename_i ht
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hv, hk, he⟩ := ih _ (by omega) s a ha
          exact ⟨Circuit.pad_valid j₀ hv, by simp only [Circuit.pad, Circuit.steps]; omega,
            (Circuit.pad_row _ _).trans he⟩
        · simp at hc
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hc
        obtain ⟨z, hz, h⟩ := Finset.mem_biUnion.mp hj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hv, hk, he⟩ := ih t (Nat.lt_succ_self _) _ a ha
        exact ⟨⟨hv, trials_unit hz⟩, congrArg Nat.succ hk, by
          rw [Circuit.row, he, turn_peel _ (trials_unit hz)]⟩

theorem search_complete (j₀ : Fin m) (n : ℕ) (s : Row m) (h : legal n s) :
    (search j₀ n s).Nonempty := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero =>
      rw [search, if_pos ((legal_zero_iff _).mp h)]
      exact Finset.singleton_nonempty _
    | succ t =>
      rw [search]
      rcases h.reduction with ⟨ht, hs⟩ | ⟨j, z, hu, hd, hs⟩
      · obtain ⟨a, ha⟩ := ih (t-1) (by omega) s hs
        rw [if_pos ht]
        exact ⟨_, Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨a, ha, rfl⟩))⟩
      · obtain ⟨a, ha⟩ := ih t (Nat.lt_succ_self _) _ hs
        refine ⟨a.append j z, Finset.mem_union.mpr (Or.inr ?_)⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨z, hd.mem hu, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩⟩

def recover (j₀ : Fin m) (n : ℕ) (P : Laurent m) : Finset (Circuit m) :=
  (candidates n P).biUnion fun Q => search j₀ n (P, Q)

theorem recover_sound (j₀ : Fin m) (n : ℕ) (P : Laurent m) (c : Circuit m)
    (h : c ∈ recover j₀ n P) :
    c.valid ∧ c.steps = n ∧ c.row.1 = P ∧ c.row.2 ∈ candidates n P := by
  obtain ⟨Q, hQ, hc⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hv, hk, he⟩ := search_sound j₀ n (P,Q) c hc
  exact ⟨hv, hk, by rw [he], by rw [he]; exact hQ⟩

theorem recover_iff (j₀ : Fin m) (n : ℕ) (P : Laurent m) :
    (recover j₀ n P).Nonempty ↔ ∃ Q, Word n P Q := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hv,hk,hp,_⟩ := recover_sound j₀ n P c hc
    have h : Word c.steps c.row.1 c.row.2 := Circuit.valid_legal hv
    rw [hk, hp] at h
    exact ⟨_, h⟩
  · intro h
    obtain ⟨Q, hQ, hw⟩ := (projection n P).mp h
    obtain ⟨c,hc⟩ := search_complete j₀ n (P,Q) hw
    exact ⟨c, Finset.mem_biUnion.mpr ⟨Q, hQ, hc⟩⟩

end MQSP
