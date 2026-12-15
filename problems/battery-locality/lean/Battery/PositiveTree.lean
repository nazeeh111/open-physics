import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Rooted spanning maps and summing over a tree

The vertices are word positions, even when several positions have the same label.
Connectivity means that every nontrivial cut is crossed by an overlap.  A parent map
is rooted when it fixes a root and strictly decreases some rank everywhere else.
-/

noncomputable section
open Finset
open scoped Classical

namespace Battery.Positive

variable {ι J L : Type*} [Fintype L]

/-- Cut characterization of connectivity for the overlap graph of a word. -/
def Connected (U : J → Finset ι) (w : L → J) : Prop :=
  ∀ M : Finset L, M.Nonempty → M ≠ univ →
    ∃ x ∈ M, ∃ y ∉ M, ¬Disjoint (U (w x)) (U (w y))

/-- A parent map with a unique fixed root and decreasing ranks toward that root. -/
def RootedAt (p : L → L) (r : L) : Prop :=
  p r = r ∧ ∃ d : L → ℕ, ∀ x, x ≠ r → d (p x) < d x

private def Reached (U : J → Finset ι) (w : L → J) (r : L) (M : Finset L) : Prop :=
  r ∈ M ∧ ∃ (p : L → L) (d : L → ℕ), p r = r ∧ ∀ x ∈ M, x ≠ r →
    p x ∈ M ∧ d (p x) < d x ∧ ¬Disjoint (U (w (p x))) (U (w x))

variable [DecidableEq L] {U : J → Finset ι} {w : L → J} {r : L}

omit [Fintype L] in
private theorem reached_insert {M : Finset L} (hm : Reached U w r M)
    {x y : L} (hx : x ∈ M) (hy : y ∉ M) (hd : ¬Disjoint (U (w x)) (U (w y))) :
    Reached U w r (insert y M) := by
  obtain ⟨hr, p, d, hp, h⟩ := hm
  have hne : ∀ z ∈ M, z ≠ y := fun z hz e => hy (e ▸ hz)
  refine ⟨mem_insert_of_mem hr, Function.update p y x, Function.update d y (d x + 1), ?_, ?_⟩
  · rw [Function.update_of_ne (hne r hr), hp]
  · intro z hz hzr
    rcases mem_insert.mp hz with rfl | hz
    · rw [Function.update_self, Function.update_self, Function.update_of_ne (hne x hx)]
      exact ⟨mem_insert_of_mem hx, Nat.lt_succ_self _, hd⟩
    · obtain ⟨hpz, hdz, ho⟩ := h z hz hzr
      rw [Function.update_of_ne (hne z hz), Function.update_of_ne (hne _ hpz),
        Function.update_of_ne (hne z hz)]
      exact ⟨mem_insert_of_mem hpz, hdz, ho⟩

/-- Each connected word has a rooted spanning map at any prescribed root. -/
theorem Connected.spanning (h : Connected U w) (r : L) :
    ∃ p : L → L, RootedAt p r ∧
      ∀ x, x ≠ r → ¬Disjoint (U (w (p x))) (U (w x)) := by
  let states := (univ : Finset L).powerset.filter (Reached U w r)
  have hstates : states.Nonempty := by
    refine ⟨{r}, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩⟩
    refine ⟨mem_singleton_self _, id, fun _ => 0, rfl, ?_⟩
    exact fun x hx hxr => (hxr (mem_singleton.mp hx)).elim
  obtain ⟨M, hM, hmax⟩ := states.exists_max_image Finset.card hstates
  have hm := (mem_filter.mp hM).2
  have he : M = univ := by
    by_contra hne
    obtain ⟨x, hx, y, hy, hd⟩ := h M ⟨r, hm.1⟩ hne
    have hs : insert y M ∈ states := mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _), reached_insert hm hx hy hd⟩
    exact (not_le.mpr (card_lt_card (ssubset_insert hy))) (hmax _ hs)
  subst M
  obtain ⟨-, p, d, hp, hpd⟩ := hm
  exact ⟨p, ⟨hp, d, fun x hx => (hpd x (mem_univ _) hx).2.1⟩,
    fun x hx => (hpd x (mem_univ _) hx).2.2⟩

/-- Swapping one coordinate with an extra label is a bijection. -/
private def swapCoordinate (x : L) : ((L → J) × J) ≃ ((L → J) × J) where
  toFun z := (Function.update z.1 x z.2, z.1 x)
  invFun z := (Function.update z.1 x z.2, z.1 x)
  left_inv := by rintro ⟨w, j⟩; simp [Function.update_idem]
  right_inv := by rintro ⟨w, j⟩; simp [Function.update_idem]

variable [Fintype J]

private theorem sum_update (x : L) (f : (L → J) → ℝ) :
    (∑ w : L → J, ∑ j : J, f (Function.update w x j)) =
      (Fintype.card J : ℝ) * ∑ w : L → J, f w := by
  have he := (swapCoordinate x).sum_comp (fun z : (L → J) × J => f z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa [swapCoordinate, nsmul_eq_mul, ← mul_sum] using he

/-- Sum a product of nonnegative factors over all assignments.  A factor at x can
depend only on the label at x and labels of strictly smaller rank.  Its sum over
the label at x is bounded uniformly in all those other labels. -/
theorem sum_prod_of_rank [Nonempty J] (q : L → (L → J) → ℝ) (b : L → ℝ) (d : L → ℕ)
    (hq : ∀ x w, 0 ≤ q x w) (hb : ∀ x, 0 ≤ b x)
    (hs : ∀ x w, (∑ j : J, q x (Function.update w x j)) ≤ b x)
    (hdep : ∀ x y, x ≠ y → d x ≤ d y → ∀ w j, q x (Function.update w y j) = q x w) :
    (∑ w : L → J, ∏ x, q x w) ≤ ∏ x, b x := by
  let n := (Fintype.card J : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have partial_bound : ∀ M : Finset L,
      n ^ M.card * (∑ w : L → J, ∏ x ∈ M, q x w) ≤
        n ^ Fintype.card L * ∏ x ∈ M, b x := by
    intro M
    induction M using Finset.strongInductionOn with
    | _ M ih =>
      rcases M.eq_empty_or_nonempty with rfl | hM
      · simp [n, Fintype.card_fun]
      obtain ⟨x, hx, hmax⟩ := M.exists_max_image d hM
      have hstep : n * (∑ w : L → J, ∏ z ∈ M, q z w) ≤
          b x * ∑ w : L → J, ∏ z ∈ M.erase x, q z w := by
        rw [← sum_update x (fun w => ∏ z ∈ M, q z w), mul_sum]
        refine sum_le_sum fun w _ => ?_
        calc
          _ = (∑ j : J, q x (Function.update w x j)) * ∏ z ∈ M.erase x, q z w := by
            rw [sum_mul]
            refine sum_congr rfl fun j _ => ?_
            rw [← mul_prod_erase M (fun z => q z (Function.update w x j)) hx]
            congr 1
            exact prod_congr rfl fun z hz =>
              hdep z x (mem_erase.mp hz).1 (hmax z (mem_erase.mp hz).2) w j
          _ ≤ _ := mul_le_mul_of_nonneg_right (hs x w) (prod_nonneg fun z _ => hq z w)
      calc
        _ = n ^ (M.erase x).card * (n * ∑ w : L → J, ∏ z ∈ M, q z w) := by
            rw [← mul_assoc, ← pow_succ, card_erase_add_one hx]
        _ ≤ n ^ (M.erase x).card * (b x * ∑ w : L → J, ∏ z ∈ M.erase x, q z w) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hn.le _)
        _ = b x * (n ^ (M.erase x).card * ∑ w : L → J, ∏ z ∈ M.erase x, q z w) :=
            mul_left_comm _ _ _
        _ ≤ b x * (n ^ Fintype.card L * ∏ z ∈ M.erase x, b z) :=
            mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hx)) (hb x)
        _ = _ := by rw [mul_left_comm, mul_prod_erase M b hx]
  have h := partial_bound univ
  rw [card_univ] at h
  exact le_of_mul_le_mul_left h (pow_pos hn _)

end Battery.Positive
