import TreeBound

/-!
# A matching quota tree for a single chain

The search first determines an integer from a monotone count test, then
uses one of a family of prescribed decision trees. This also allows two
successive count values to share one continuation in the signed problem.
-/

open Finset
namespace QuotaTree
namespace Tree

variable {α : Type*} [DecidableEq α]

/-- Binary search for the value of f on the chosen count. The root may
query at cut u to implement the comparison with u. -/
theorem search (G : Finset α) (f cut : ℕ → ℕ)
    (compare : ∀ x u, f x ≤ u ↔ x ≤ cut u)
    (child : ℕ → Tree α) (c b : ℕ)
    (size : ∀ i, (child i).leaves = c) (deep : ∀ i, (child i).depth ≤ b)
    (d lo n : ℕ) (live : 0 < n) (space : n ≤ 2^d) :
    ∃ t : Tree α, t.leaves = c*n ∧ t.depth ≤ b+d ∧
      ∀ S, lo ≤ f (hits G S) → f (hits G S) < lo+n →
        t.run S = (child (f (hits G S))).run S := by
  induction d generalizing lo n with
  | zero =>
    rw [pow_zero] at space
    have e : n=1 := by omega
    refine ⟨child lo, by rw [size,e,Nat.mul_one], deep lo, ?_⟩
    intro S lower upper
    rw [show f (hits G S) = lo by omega]
  | succ d ih =>
    rw [pow_succ] at space
    by_cases e : n=1
    · refine ⟨child lo, by rw [size,e,Nat.mul_one], by have := deep lo; omega, ?_⟩
      intro S lower upper
      rw [show f (hits G S) = lo by omega]
    let k := n/2
    have hk : 0 < k := by unfold k; omega
    have hl : k ≤ 2^d := by unfold k; omega
    have hj : 0 < n-k := by unfold k; omega
    have hr : n-k ≤ 2^d := by unfold k; omega
    obtain ⟨L,lc,ld,lf⟩ := ih lo k hk hl
    obtain ⟨R,rc,rd,rf⟩ := ih (lo+k) (n-k) hj hr
    refine ⟨.ask G (cut (lo+k-1)) L R, ?_, ?_, ?_⟩
    · rw [leaves,lc,rc,← Nat.mul_add,show k+(n-k) = n by omega]
    · rw [depth]
      omega
    · intro S lower upper
      rw [run]
      by_cases h : f (hits G S) ≤ lo+k-1
      · rw [if_pos ((compare _ _).mp h)]
        exact lf S lower (by omega)
      · rw [if_neg (mt (compare _ _).mpr h)]
        exact rf S (by omega) (by omega)

/-- The leaf bound on chains is attained for every nested choice of fixed
sets. The search reads only counts in the original pool. -/
theorem match_chain (P : Chain α) (valid : P.Valid)
    (d : ℕ) (space : P.L+1 ≤ 2^d) :
    ∃ t : Tree α, P.Solved t ∧ t.leaves = P.L+1 ∧ t.depth ≤ d := by
  let child := fun i => Tree.leaf (α := α) (P.answer (P.k-i))
  obtain ⟨t, size, deep, h⟩ := search P.pool id id (fun _ _ => Iff.rfl)
    child 1 0 (fun _ => rfl) (fun _ => le_rfl) d (P.k-P.L) (P.L+1) (by omega) space
  refine ⟨t, ?_, by simpa using size, by simpa using deep⟩
  intro i C ok
  have room := valid.enough
  have he := ok.2.2
  have hi := ok.1
  have q : hits P.pool (P.row i C) = C.card := by
    have e : P.pool ∩ P.fixed i = ∅ := by
      ext x
      simp only [mem_inter, not_mem_empty, iff_false]
      exact fun u => disjoint_left.mp (valid.apart i hi) u.2 u.1
    simp only [hits,Chain.row,inter_union_distrib_left,e,
      inter_eq_right.mpr ok.2.1,empty_union]
  have eq := h (P.row i C) (by simp only [id,q]; omega)
    (by simp only [id,q]; omega)
  rw [eq]
  simp only [child,run,id,q,show P.k-C.card = i by omega]

end Tree
end QuotaTree
