import Cloning.Circuit
import Cloning.Game
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-! # An achievable score for the unrestricted game

The input is a normalized real pure state on eight qubits. The proof
uses the two single-pair projectors, the local permutation matrices,
and the trace expression in Cloning.Game.score. -/

namespace Cloning.Circuit
open Cloning.Game
noncomputable section

lemma test_eq (x r a b s c d : Bit) :
    test x r a b s c d =
    if sel x a b = r ∧ c = sel x s (sel x b a) ∧ d = sel x (sel x b a) s then
      (1/2 : ℂ) else 0 := by
  have h : (↑(1 / Real.sqrt 2 : ℝ) : ℂ) * star (↑(1 / Real.sqrt 2 : ℝ) : ℂ) = 1/2 := by
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1/2 := by
      rw [← sq, div_pow, Real.sq_sqrt (by norm_num), one_pow]
    simpa using congrArg Complex.ofReal hr
  by_cases hx : x = 0
  · simp only [test, sel, if_pos hx, phi]
    split_ifs <;> simp_all [eq_comm]
  · simp only [test, sel, if_neg hx, phi]
    split_ifs <;> simp_all [eq_comm]

theorem check_eq (x : Pair) (i j : Index) :
    check x i j = if good x i = true ∧ j.2 = insert x j.1 (rest x i)
      then (1/4 : ℂ) else 0 := by
  rcases i with ⟨⟨r,s⟩,⟨a,b,e⟩,⟨c,d,f⟩⟩
  rcases j with ⟨⟨t,u⟩,⟨g,h,l⟩,⟨v,w,m⟩⟩
  simp only [check, test_eq, good, Bool.and_eq_true, beq_iff_eq, insert, rest, Prod.mk.injEq]
  simp only [show l = e ↔ e = l from eq_comm, show m = f ↔ f = m from eq_comm]
  split_ifs <;> norm_num <;> tauto

def state (s c : ℝ) (i : Index) : ℝ := c * amp s i

lemma one_row {s : ℝ} (h : Root s) (c : ℝ) (x : Pair) (i : Index) :
    (∑ j : Index, check x i j * ↑(state s c (perm x j))) =
        (↑(c * ((s+4)/4) * weight s (pre x (perm x i))) : ℂ) := by
  simp only [check_eq, pre, Equiv.symm_apply_apply]
  by_cases hi : good x i = true
  · rw [Fintype.sum_prod_type]
    simp only [hi, true_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, state, ← Finset.mul_sum, ← Complex.ofReal_sum]
    have con := contraction h x (rest x i)
    unfold sample at con
    rw [con]
    push_cast
    ring
  · simp [hi,weight]

theorem norm_choice {s : ℝ} (h : Root s) :
    ∃ c : ℝ, ∑ i : Index, state s c i * state s c i = 1 := by
  let m := ∑ i : Index, amp s i * amp s i
  have hm : 0 < m := by
    obtain ⟨i,hi⟩ := nonzero h
    exact Finset.sum_pos' (fun z _ => mul_self_nonneg (amp s z))
      ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  refine ⟨(Real.sqrt m)⁻¹, ?_⟩
  calc
    _ = ((Real.sqrt m)⁻¹)^2 * m := by
      conv_rhs => arg 2; unfold m
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold state
      ring
    _ = 1 := by rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']

def alice (x : Pair) := matrix (localPerm x)
def bob (x : Pair) := matrix (localPerm (swap x))

theorem question {s : ℝ} (h : Root s) (c : ℝ) (x : Pair) :
    (Matrix.trace (check x * both (alice x) (bob x) * pure (state s c) *
        (both (alice x) (bob x)).conjTranspose)).re =
      ∑ i, (c * ((s+4)/4) * weight s (pre x i)) * state s c i := by
  have hw : both (alice x) (bob x) = matrix (perm x) :=
    both_matrix (localPerm x) (localPerm (swap x))
  rw [hw, permute_trace, ← Equiv.sum_comp (perm x)
    (fun i => (c * ((s+4)/4) * weight s (pre x i)) * state s c i)]
  simp only [one_row h, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

theorem wins {s : ℝ} (h : Root s) (c : ℝ)
    (hn : ∑ i, state s c i * state s c i = 1) :
    score (pure (state s c)) alice bob = (s+4)/16 := by
  unfold score
  simp only [question h]
  rw [Finset.sum_comm]
  have point (i : Index) :
      ∑ x : Pair, c * ((s+4)/4) * weight s (pre x i) * state s c i =
        ((s+4)/4) * (state s c i * state s c i) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    unfold state amp
    ring
  simp only [point, ← Finset.mul_sum, hn]
  ring

/-- There is an actual strategy in the set of unrestricted scores.
Both players use private dimension two and see the full pair. -/
theorem achievable {s : ℝ} (h : Root s) : (s+4)/16 ∈ attainable := by
  obtain ⟨c,hc⟩ := norm_choice h
  exact ⟨2, 2, by decide, by decide, pure (state s c), alice, bob,
    pure_density _ hc, fun x => reversible_matrix (localPerm x),
    fun x => reversible_matrix (localPerm (swap x)), (wins h c hc).symm⟩

end
end Cloning.Circuit
