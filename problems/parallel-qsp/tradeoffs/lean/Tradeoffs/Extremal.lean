import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Sharp leading coefficient inequality on the interval, by alternation. -/

noncomputable section
open Polynomial
open Real (cos)
open scoped Real

namespace Tradeoffs

def cheb (n : ℕ) : ℝ[X] := Chebyshev.T ℝ (n : ℤ)

theorem cheb_rec (n : ℕ) :
    cheb (n + 2) = C 2 * (X * cheb (n + 1)) - cheb n := by
  unfold cheb
  push_cast
  have h : C (2:ℝ) = (2:ℝ[X]) := by
    rw [show (2:ℝ) = 1+1 by norm_num, map_add, map_one, one_add_one_eq_two]
  rw [Chebyshev.T_add_two, mul_assoc, h]

theorem cheb_top (n : ℕ) :
    (cheb n).natDegree ≤ n ∧ (cheb n).coeff n = 2 ^ (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n ih ih' =>
    rw [cheb_rec]
    constructor
    · refine (natDegree_sub_le _ _).trans (max_le ?_ (ih.1.trans (by omega)))
      refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      rw [natDegree_X]
      have := ih'.1
      omega
    · rw [coeff_sub, coeff_C_mul, coeff_X_mul,
        coeff_eq_zero_of_natDegree_lt (ih.1.trans_lt (show n < n + 2 by omega)),
        ih'.2, sub_zero, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, pow_succ, mul_comm]

theorem ceval (n : ℕ) (θ : ℝ) : (cheb n).eval (cos θ) = cos (n * θ) := by
  simp [cheb, Chebyshev.T_real_cos]

theorem bounded (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) : |(cheb n).eval x| ≤ 1 := by
  obtain ⟨θ, _, he⟩ := intermediate_value_Icc' Real.pi_pos.le
    Real.continuous_cos.continuousOn (show x ∈ Set.Icc (cos π) (cos 0) by
      simpa using abs_le.mp hx)
  rw [← he, ceval]
  exact Real.abs_cos_le_one _

private theorem eval_cont (p : ℝ[X]) : Continuous (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact continuous_const.mul (continuous_id.pow n)

def node (n i : ℕ) : ℝ := cos (i * π / n)

theorem node_val {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (cheb n).eval (node n i) = (-1 : ℝ) ^ i := by
  rw [node, ceval, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  simpa using Real.cos_nat_mul_pi_sub 0 i

theorem node_dec {i j n : ℕ} (h : i < j) (hj : j ≤ n) :
    node n j < node n i := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · positivity
  · rw [div_le_iff₀ hpos, mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) Real.pi_pos.le
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast h)
      Real.pi_pos) hpos

private theorem many_roots {n : ℕ} (hn : 0 < n) (p : ℝ[X])
    (h : ∀ i < n, p.eval (node n (i+1)) * p.eval (node n i) < 0) :
    n ≤ p.natDegree := by
  classical
  have hp : p ≠ 0 := by
    intro e
    have := h 0 hn
    simp [e] at this
  have zero : ∀ i : Fin n, ∃ x ∈ Set.Ioo (node n (i.val+1)) (node n i.val), p.eval x = 0 := by
    intro i
    have lt := node_dec (Nat.lt_succ_self i.val) i.isLt
    rcases mul_neg_iff.mp (h i.val i.isLt) with z|z
    · exact intermediate_value_Ioo' lt.le (eval_cont p).continuousOn ⟨z.2,z.1⟩
    · exact intermediate_value_Ioo lt.le (eval_cont p).continuousOn ⟨z.1,z.2⟩
  choose r hr hz using zero
  have hrm : StrictAnti r := by
    intro i j hij
    have hij' : i.val + 1 ≤ j.val := hij
    have hle : node n j.val ≤ node n (i.val+1) := by
      rcases hij'.eq_or_lt with e | h'
      · rw [e]
      · exact (node_dec h' j.isLt.le).le
    exact (hr j).2.trans (hle.trans_lt (hr i).1)
  let f : Fin n → ↥(p.roots.toFinset) := fun i =>
    ⟨r i, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hz i))⟩
  have hf : Function.Injective f := by
    intro i j he
    exact hrm.injective (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_coe] at hc
  exact hc.trans (p.roots.toFinset_card_le.trans (card_roots' _))

/-- Alternation only needs the values at the extrema. -/
theorem node_coeff_bound {n : ℕ} (hn : 0 < n) (p : ℝ[X]) (hd : p.natDegree ≤ n)
    {B : ℝ} (hb : ∀ i : ℕ, i ≤ n → |p.eval (node n i)| ≤ B) :
    |p.coeff n| ≤ B * 2^(n-1) := by
  let a := p.coeff n / (2 : ℝ)^(n-1)
  let f := C a * cheb n - p
  have hf : f.natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (cheb_top n).1) hd)
  have ht : f.coeff n = 0 := by
    dsimp only [f]
    rw [coeff_sub, coeff_C_mul, (cheb_top n).2]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (by positivity))
  by_contra! bad
  have heel : B < |a| := by
    dsimp only [a]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^(n-1))]
    exact (lt_div_iff₀ (by positivity)).mpr bad
  have ev (i : ℕ) : f.eval (node n i) = a * (-1)^i - p.eval (node n i) := by
    rw [show f = C a * cheb n - p from rfl, eval_sub, eval_mul, eval_C, node_val hn]
  have hsign (i : ℕ) (_hi : i < n) : f.eval (node n (i+1)) * f.eval (node n i) < 0 := by
    rw [ev, ev, pow_succ, ← mul_assoc]
    have h₁ := abs_le.mp (hb i _hi.le)
    have h₂ := abs_le.mp (hb (i+1) _hi)
    have hm : B < |a * (-1)^i| := by simpa [abs_mul] using heel
    rcases lt_abs.mp hm with e|e
    · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hne : f ≠ 0 := by
    intro e
    have := hsign 0 hn
    simp [e] at this
  rw [← le_antisymm hf (many_roots hn f hsign), coeff_natDegree] at ht
  exact (leadingCoeff_ne_zero.mpr hne) ht

/-- A bound on the whole interval controls the coefficient, even if the
actual degree is smaller. The constant is attained by the Chebyshev polynomial. -/
theorem coeff_bound {n : ℕ} (hn : 0 < n) (p : ℝ[X]) (hd : p.natDegree ≤ n)
    {B : ℝ} (hb : ∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ B) :
    |p.coeff n| ≤ B * 2^(n-1) := by
  exact node_coeff_bound hn p hd fun _ _ => hb _ (Real.abs_cos_le_one _)

end Tradeoffs
