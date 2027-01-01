import Repair

/-! Finite comparison with cancellation of the prior volume, a
two-copy exchange bound, and a weighted local energy estimate. -/
noncomputable section
open Finset Real
namespace YangMills.Pinning

variable {ι : Type*}

/-- The prior on the trial region covers the weighted old integral.
A bound by the unweighted volume of the old domain is unnecessary. -/
theorem balanced (a b : Finset ι) (p E D : ι → ℝ) (v : ℝ)
    (hp : ∀ x ∈ a, 0 ≤ p x) (hp' : ∀ y ∈ b, 0 ≤ p y)
    (vol : exp v * (∑ x ∈ a, p x * exp (-E x/2)) ≤ ∑ y ∈ b, p y)
    (cmp : ∀ x ∈ a, ∀ y ∈ b, D x - E x ≤ -E x/2 + v - E y) :
    ∑ x ∈ a, p x * exp (D x - E x) ≤ ∑ y ∈ b, p y * exp (-E y) := by
  let T := ∑ x ∈ a, p x * exp (D x - E x)
  by_cases hb : ∑ y ∈ b, p y = 0
  · have h : (∑ x ∈ a, p x * exp (-E x/2)) ≤ 0 := by
      apply le_of_mul_le_mul_left _ (exp_pos v)
      rw [mul_zero]
      exact vol.trans_eq hb
    have hz (x : ι) (hx : x ∈ a) : p x = 0 := by
      have h1 : p x * exp (-E x/2) ≤ 0 :=
        (Finset.single_le_sum (f:=fun i => p i * exp (-E i/2))
          (fun i hi => mul_nonneg (hp i hi) (exp_pos _).le) hx).trans h
      exact le_antisymm (nonpos_of_mul_nonpos_left h1 (exp_pos _)) (hp x hx)
    rw [Finset.sum_eq_zero (s:=a) (f:=fun x => p x * exp (D x - E x))
      (fun x hx => by simp only [hz x hx, zero_mul])]
    exact Finset.sum_nonneg (fun y hy => mul_nonneg (hp' y hy) (exp_pos _).le)
  have hb0 : 0 < ∑ y ∈ b, p y :=
    lt_of_le_of_ne (Finset.sum_nonneg hp') (Ne.symm hb)
  have h (y : ι) (hy : y ∈ b) :
      T ≤ (∑ j ∈ b, p j) * exp (-E y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right vol (exp_pos (-E y)).le)
    unfold T
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [mul_left_comm (exp v), mul_assoc (p x)]
    apply mul_le_mul_of_nonneg_left _ (hp x hx)
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith only [cmp x hx y hy])
  apply le_of_mul_le_mul_left _ hb0
  calc
    _ = ∑ y ∈ b, p y * T := by rw [← Finset.sum_mul]
    _ ≤ ∑ y ∈ b, p y * ((∑ j ∈ b, p j) * exp (-E y)) :=
      Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (hp' y hy)
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

/-- Substitution of the energy comparison. The old potential is outer,
and new is an upper bound on the replacement energy. -/
theorem price (inner outer new C R v : ℝ)
    (r : inner ≤ outer) (bound : new ≤ C*(outer-inner) + R + v) :
    inner/2 - C*(outer-inner) - R - outer ≤ -outer/2 + v - new := by
  linarith only [r,bound]

/-- An arbitrary barrier b can encode the weighted field, with no
counting of the rare event at the intermediate radii. -/
theorem local_event (a : Finset ι) (p : ι → ℝ)
    (E : ℕ → ι → ℝ) (b R : ℕ → ℝ) (H C q : ℝ) (n : ℕ)
    (hp : ∀ i ∈ a, 0 ≤ p i) (one : ∑ i ∈ a, p i = 1)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (id : (1+2*C)*q = 2*C)
    (mg : ∀ j < n, ∑ i ∈ a, p i * exp
      (E j i/2 - C*(E (j+1) i-E j i) - R j) ≤ exp H)
    (major : ∀ j < n, 2*C*b (j+1) + R j ≤ (1+2*C)*b j) :
    (∑ i ∈ a, p i * (E 0 i/2)) - H - b 0 ≤ q^n *
      ((∑ i ∈ a, p i * (E n i/2)) - H - b n) := by
  apply Repair.outward (fun j => ∑ i ∈ a, p i * (E j i/2)) b R H (2*C) q n
    (by positivity) hq id _ major
  intro j hj
  apply Repair.step a p (fun i => E j i/2) (fun i => E (j+1) i/2) H
    (2*C) (R j) hp one
  apply le_trans _ (mg j hj)
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    have eq : 2*C*(E (j+1) i/2-E j i/2) = C*(E (j+1) i-E j i) := by ring
    rw [eq])

/-- A permutation of the enlarged sample space exchanges the tests
off the connection event. This is the algebraic cancellation used
after the positive expansion. -/
theorem exchange [Fintype ι] (σ : Equiv.Perm ι) (p f g b : ι → ℝ)
    (weights : ∀ i, 0 ≤ p i) (invar : ∀ i, p (σ i) = p i)
    (flip : ∀ i, |f i - g (σ i)| ≤ b i) :
    |(∑ i, p i * f i) - ∑ i, p i * g i| ≤ ∑ i, p i * b i := by
  have reindex : (∑ i, p i * g (σ i)) = ∑ i, p i * g i := by
    calc
      _ = ∑ i, p (σ i) * g (σ i) := Finset.sum_congr rfl fun i _ => by rw [invar]
      _ = _ := Equiv.sum_comp σ (fun i => p i * g i)
  rw [← reindex,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (weights i)]
  exact mul_le_mul_of_nonneg_left (flip i) (weights i)

/-- Common reweighting of two low and high density-ratio cells,
written with the square roots l and h of their ratios. -/
theorem two_cells (l h : ℝ) (hl : 0 < l) (hh : 0 < h) :
    h/(h+l) - (l^2*h)/(l^2*h+h^2*l) = (h-l)/(h+l) := by
  have p : 0 < h+l := by positivity
  have q : 0 < l^2*h+h^2*l := by positivity
  rw [sub_eq_iff_eq_add]
  rw [← sub_eq_iff_eq_add',← sub_div]
  apply (div_eq_div_iff p.ne' q.ne').mpr
  ring

#print axioms balanced
#print axioms price
#print axioms local_event
#print axioms exchange
#print axioms two_cells
end YangMills.Pinning
