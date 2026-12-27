import Tradeoffs.Complex
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.DenselyOrdered

/-! Relative accuracy on a closed interval. Division by the prescribed
linear factors preserves an inequality through each zero, including
either endpoint. The remaining degree is the available slack. -/

noncomputable section
open Polynomial Finset
namespace Tradeoffs

/-- A nonzero constant times a product of interval linear factors. -/
inductive IntervalSplit : ℝ[X] → Prop
  | const (c : ℝ) (hc : c ≠ 0) : IntervalSplit (C c)
  | step {p : ℝ[X]} (a : ℝ) (ha : |a| ≤ 1) (h : IntervalSplit p) :
      IntervalSplit ((X - C a) * p)

theorem IntervalSplit.nonzero {p : ℝ[X]} (hp : IntervalSplit p) : p ≠ 0 := by
  induction hp with
  | const c h => exact C_ne_zero.mpr h
  | step a _ _ ih => exact mul_ne_zero (X_sub_C_ne_zero a) ih

theorem IntervalSplit.scalar {p : ℝ[X]} (hp : IntervalSplit p) {c : ℝ} (hc : c ≠ 0) :
    IntervalSplit (C c * p) := by
  induction hp with
  | const b h => rw [← C_mul]; exact .const _ (mul_ne_zero hc h)
  | step a ha _ ih => rw [mul_left_comm]; exact .step a ha ih

theorem IntervalSplit.mul {p q : ℝ[X]} (hp : IntervalSplit p) (hq : IntervalSplit q) :
    IntervalSplit (p * q) := by
  induction hp with
  | const c h => exact hq.scalar h
  | step a ha _ ih => rw [mul_assoc]; exact .step a ha ih

theorem IntervalSplit.pow {p : ℝ[X]} (hp : IntervalSplit p) (m : ℕ) :
    IntervalSplit (p ^ m) := by
  induction m with
  | zero => rw [pow_zero, ← C_1]; exact .const 1 one_ne_zero
  | succ m ih => rw [pow_succ]; exact ih.mul hp

theorem interval_linear (a : ℝ) (ha : |a| ≤ 1) : IntervalSplit (X - C a) := by
  have hone : IntervalSplit 1 := by rw [← C_1]; exact .const 1 one_ne_zero
  simpa using IntervalSplit.step a ha hone

private theorem close_interval {p s : ℝ[X]} {a b : ℝ} (ha : |a| ≤ 1)
    (h : ∀ x : ℝ, |x| ≤ 1 → x ≠ a → |s.eval x| ≤ b * |p.eval x|) :
    ∀ x : ℝ, |x| ≤ 1 → |s.eval x| ≤ b * |p.eval x| := by
  intro x hx
  by_cases he : x = a
  · subst x
    let good := {x : ℝ | |s.eval x| ≤ b * |p.eval x|}
    have hcl : IsClosed good :=
      isClosed_le s.continuous.abs (continuous_const.mul p.continuous.abs)
    obtain ⟨lo,hi⟩ := abs_le.mp ha
    rcases lo.eq_or_lt with hl|hl
    · have hs : Set.Ioo a 1 ⊆ good := fun t ht =>
        h t (abs_le.mpr ⟨lo.trans ht.1.le, ht.2.le⟩) ht.1.ne'
      have hh := closure_minimal hs hcl
      rw [closure_Ioo (by linarith : a ≠ 1)] at hh
      exact hh (Set.left_mem_Icc.mpr hi)
    · have hs : Set.Ioo (-1) a ⊆ good := fun t ht =>
        h t (abs_le.mpr ⟨ht.1.le, ht.2.le.trans hi⟩) ht.2.ne
      have hh := closure_minimal hs hcl
      rw [closure_Ioo hl.ne] at hh
      exact hh (Set.right_mem_Icc.mpr lo)
  · exact h x hx he

theorem controlled_quotient {p s : ℝ[X]} (hp : IntervalSplit p) {b : ℝ}
    (h : ∀ x : ℝ, |x| ≤ 1 → |s.eval x| ≤ b * |p.eval x|) :
    ∃ u : ℝ[X], s = p * u ∧ ∀ x : ℝ, |x| ≤ 1 → |u.eval x| ≤ b := by
  induction hp generalizing s with
  | const c hc =>
    refine ⟨C c⁻¹ * s, ?_, ?_⟩
    · rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    · intro x hx
      rw [eval_mul, eval_C, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hc), mul_comm]
      simpa using h x hx
  | @step p a ha _ ih =>
    have hz : s.IsRoot a := by
      have v := h a ha
      simp only [eval_mul, eval_sub, eval_C, eval_X, sub_self, zero_mul,
                 abs_zero, mul_zero, abs_nonpos_iff] at v
      exact v
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr hz
    have hq : ∀ x : ℝ, |x| ≤ 1 → |q.eval x| ≤ b * |p.eval x| := by
      refine close_interval ha ?_
      intro x hx hxa
      have v := h x hx
      simp only [eval_mul, eval_sub, eval_C, eval_X, abs_mul] at v
      rw [mul_left_comm b] at v
      exact le_of_mul_le_mul_left v (abs_pos.mpr (sub_ne_zero.mpr hxa))
    obtain ⟨u,hu,hb⟩ := ih hq
    exact ⟨u, by rw [hu,mul_assoc], hb⟩

theorem relative_quotient {p s : ℝ[X]} (hp : IntervalSplit p) {ε : ℝ} {d : ℕ}
    (degree : s.natDegree ≤ d)
    (h : ∀ x : ℝ, |x| ≤ 1 → |s.eval x - p.eval x| ≤ ε * |p.eval x|) :
    ∃ u : ℝ[X], s = p * u ∧ u.natDegree ≤ d - p.natDegree ∧
      ∀ x : ℝ, |x| ≤ 1 → |u.eval x - 1| ≤ ε := by
  obtain ⟨v,hv,he⟩ := controlled_quotient (s:=s-p) (b:=ε) hp
    (fun x hx => by rw [eval_sub]; exact h x hx)
  have hid : s = p * (v+1) := by rw [mul_add, mul_one, ← hv, sub_add_cancel]
  refine ⟨v+1,hid,?_,fun x hx => ?_⟩
  · by_cases h0 : v+1 = 0
    · simp [h0]
    rw [hid, natDegree_mul hp.nonzero h0] at degree
    omega
  · rw [eval_add,eval_one,add_sub_cancel_right]
    exact he x hx

/-- Relative approximation with complex amplitudes leaves a real
polynomial multiplier of degree at most the unused response degree. -/
theorem relative_products {k q : ℕ} {p : ℝ[X]} (hp : IntervalSplit p)
    (F : Fin k → ℂ[X]) (deg : ∀ i, (F i).natDegree ≤ q) {ε : ℝ}
    (h : ∀ x : ℝ, |x| ≤ 1 →
      |(∏ i, ‖(F i).eval (x:ℂ)‖^2) - p.eval x| ≤ ε * |p.eval x|) :
    ∃ u : ℝ[X], (∏ i, magnitude (F i)) = p * u ∧
      u.natDegree ≤ 2*(k*q) - p.natDegree ∧
      ∀ x : ℝ, |x| ≤ 1 → |u.eval x - 1| ≤ ε := by
  apply relative_quotient hp
  · refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin k, 2*q := sum_le_sum fun i _ =>
        (mag_degree _).trans (Nat.mul_le_mul_left 2 (deg i))
      _ = _ := by simp [Nat.mul_left_comm]
  · intro x hx
    simpa only [eval_prod, mag_eval] using h x hx

/-- Transfer any exact endpoint lower bound to every relative-error
factorization when the total degree is saturated. -/
theorem relative_transfer {k q : ℕ} (hk : 0 < k)
    {p : ℝ[X]} (hp : IntervalSplit p) (hd : p.natDegree = 2*(k*q))
    {θ : ℝ} (hθ : 0 ≤ θ)
    (lower : ∀ G : Fin k → ℂ[X], (∀ i, (G i).natDegree ≤ q) →
        (∀ x : ℝ, p.eval x = ∏ i, ‖(G i).eval (x:ℂ)‖^2) →
        ∃ x : Fin k → ℝ, (∀ i, |x i| = 1) ∧ θ ≤ (∏ i, ‖(G i).eval (x i:ℂ)‖)^k)
    (F : Fin k → ℂ[X]) (deg : ∀ i, (F i).natDegree ≤ q) {ε : ℝ} (he : ε < 1)
    (h : ∀ x : ℝ, |x| ≤ 1 →
      |(∏ i, ‖(F i).eval (x:ℂ)‖^2) - p.eval x| ≤ ε * |p.eval x|) :
    ∃ x : Fin k → ℝ, (∀ i, |x i| = 1) ∧
        Real.sqrt (1-ε)^k * θ ≤ (∏ i, ‖(F i).eval (x i:ℂ)‖)^k := by
  obtain ⟨u, hu, hd', hb⟩ := relative_products hp F deg h
  rw [hd, Nat.sub_self] at hd'
  let c := u.coeff 0
  have heq : u = C c := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd')
  have hv := hb 0 (by norm_num)
  rw [heq,eval_C] at hv
  have hc : 1-ε ≤ c := by linarith [(abs_le.mp hv).1]
  have hc0 : 0 < c := by linarith
  let b := Real.sqrt c
  have hb0 : 0 < b := Real.sqrt_pos.mpr hc0
  let j : Fin k := ⟨0,hk⟩
  let w (i : Fin k) := if i = j then b⁻¹ else (1:ℝ)
  let G (i : Fin k) := C (w i:ℂ) * F i
  have hG (i : Fin k) : (G i).natDegree ≤ q := (natDegree_C_mul_le _ _).trans (deg i)
  have heval (x : Fin k → ℝ) :
      ∏ i, ‖(G i).eval (x i:ℂ)‖ = b⁻¹ * ∏ i, ‖(F i).eval (x i:ℂ)‖ := by
    have hw (i : Fin k) : 0 ≤ w i := by unfold w; split <;> positivity
    simp only [G,eval_mul,eval_C,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hw _),prod_mul_distrib]
    simp [w]
  have hg (x : ℝ) : p.eval x = ∏ i, ‖(G i).eval (x:ℂ)‖^2 := by
    have hx := congrArg (Polynomial.eval x) hu
    rw [heq,eval_mul,eval_C,eval_prod] at hx
    simp only [mag_eval] at hx
    have hs : b^2 = c := Real.sq_sqrt hc0.le
    rw [prod_pow, heval (fun _ => x), mul_pow, inv_pow, hs, ← prod_pow, hx,
      mul_comm (p.eval x), ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
  obtain ⟨x,hx,hg'⟩ := lower G hG hg
  refine ⟨x,hx,?_⟩
  rw [heval, mul_pow, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hb0 k), mul_comm θ] at hg'
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt hc) _) hθ) hg'

/-- For degree-capped positive sums, every summand in a dominated
mixture is a constant nonnegative multiple of the split input. -/
theorem positive_proportional {ι : Type} [Fintype ι] {p : ℝ[X]}
    (hp : IntervalSplit p) (hn : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ p.eval x)
    (peak : ∃ x : ℝ, |x| ≤ 1 ∧ p.eval x = 1)
    (S : ι → ℝ[X]) (deg : ∀ i, (S i).natDegree ≤ p.natDegree)
    (hs : ∀ i x, |x| ≤ 1 → 0 ≤ (S i).eval x)
    {b : ℝ} (total : ∀ x, |x| ≤ 1 → (∑ i, (S i).eval x) ≤ b * p.eval x)
    (i : ι) : ∃ c ∈ Set.Icc (0:ℝ) b, S i = p * C c := by
  have bound (x : ℝ) (hx : |x| ≤ 1) : |(S i).eval x| ≤ b * |p.eval x| := by
    rw [abs_of_nonneg (hs i x hx), abs_of_nonneg (hn x hx)]
    exact (single_le_sum (s:=univ) (f:=fun j => (S j).eval x)
      (fun j _ => hs j x hx) (mem_univ i)).trans (total x hx)
  obtain ⟨u, hu, hb⟩ := controlled_quotient hp bound
  have hd : u.natDegree = 0 := by
    by_cases h0 : u = 0
    · simp [h0]
    have hdeg := deg i
    rw [hu,natDegree_mul hp.nonzero h0] at hdeg
    omega
  have hconst := eq_C_of_natDegree_eq_zero hd
  obtain ⟨x,hx,h1⟩ := peak
  have h0 := hs i x hx
  have hv := hb x hx
  rw [hu,hconst,eval_mul,eval_C,h1,one_mul] at h0
  rw [hconst,eval_C] at hv
  exact ⟨u.coeff 0,⟨h0,(abs_le.mp hv).2⟩,by rw [hu, ← hconst]⟩

end Tradeoffs
