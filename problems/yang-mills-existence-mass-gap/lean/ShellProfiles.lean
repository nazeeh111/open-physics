import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar and finite-measure parts of the boundary-profile estimates.
The probabilistic and physical hypotheses are outside this file.
-/
namespace ShellProfiles
open Finset Filter Topology

/-- A row mass with uniform upper bound K. The exponent in the
moment is an arbitrary positive integer. -/
theorem row_moment {ι : Type*} (s : Finset ι) (p : ℕ) (w r : ι → ℝ)
    (K : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hb : ∀ i ∈ s, r i ≤ K) :
    (∑ i ∈ s, w i * r i ^ (p+1)) ≤ K^p * ∑ i ∈ s, w i * r i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [pow_succ]
  have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hr i hi) (hb i hi) p)
      (mul_nonneg (hw i hi) (hr i hi))
  linarith only [h]

/-- Cancel the common small scale of the ordinary prediction
and the reflected lower estimate, before passing to a limit. -/
theorem profile_scale (U B f g z s c K : ℝ)
    (hc : 0 < c) (hK : 0 ≤ K)
    (hU : U ≤ K*s*z + f) (hB : c*s*z ≤ B+g) :
    U ≤ (K/c)*(B+g)+f := by
  have h : 0 ≤ K/c := by positivity
  have r : K*s*z = (K/c)*(c*s*z) := by field_simp; ring
  exact hU.trans (add_le_add_right
    (r.le.trans (mul_le_mul_of_nonneg_left hB h)) f)

/-- A remote test and its reflected copy. Here x bounds the
conditional norm of the first copy and y that of the second. -/
theorem reflection_floor (q x y e : ℝ)
    (hm : q ≤ x*y + e) (hr : y^2 ≤ q+e) :
    q ≤ x^2 + 3*e := by
  linarith only [hm,hr,sq_nonneg (x-y)]

/-- Convert an approximate covariance equality into a comparison
of consecutive norms. -/
theorem shell_step (x y R e : ℝ) (hy : 0 < y)
    (h : y^2 ≤ R*x*y + e) : y ≤ R*x + e/y := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hy]
  linarith only [h]

/-- Time in this lemma indexes successive radii. -/
theorem shell_product (n : ℕ) (x R : ℕ → ℝ)
    (hR : ∀ i < n, 0 ≤ R i) (h : ∀ i < n, x (i+1) ≤ R i*x i) :
    x n ≤ (∏ i ∈ range n, R i)*x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have g := ih (fun i hi => hR i (Nat.lt_succ_of_lt hi))
      (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [prod_range_succ]
    linarith only [h n hn, mul_le_mul_of_nonneg_left g (hR n hn)]

/-- For the binary version of the shell estimate. -/
theorem binary_loss (d r e : ℝ)
    (h : d^2*(1-e)^2 ≤ 1-r^2) :
    d^2*(1-e)^2 ≤ 2*(1-r) := by
  linarith only [h,sq_nonneg (1-r)]

/-- A lower bound recurs at arbitrarily late indices. -/
def Recurrent (x : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ m ≥ n, c ≤ x m

/-- Only an upper estimate on the additive discrepancy is needed. -/
def Small (v : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ n : ℕ, ∀ m ≥ n, v m ≤ e

/-- A contractive recursion with a vanishing additive error fails
at arbitrarily late indices on a recurrent sequence. -/
theorem no_contraction (x v : ℕ → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hu : q < 1) (hx : Recurrent x) (hv : Small v)
    (n : ℕ) : ∃ m ≥ n, q*x m + v m < x (m+1) := by
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := hx
  obtain ⟨j,hj⟩ := hv ((1-q)*(c/2)) (by
    exact mul_pos (sub_pos.mpr hu) (half_pos hc))
  let N := n+j
  have ht : Tendsto (fun k : ℕ => q^k*x N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hu).mul_const (x N)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hc)))
  have aux : ∀ k : ℕ, x (N+k) ≤ q^k*x N+c/2 := by
    intro k
    induction k with
    | zero => simpa using (show x N ≤ x N + c/2 by linarith)
    | succ k ih =>
      have h1 := h (N+k) ((Nat.le_add_right n j).trans (Nat.le_add_right N k))
      have h2 := hj (N+k) ((Nat.le_add_left j n).trans (Nat.le_add_right N k))
      rw [← Nat.add_assoc, pow_succ]
      linarith only [h1,h2,mul_le_mul_of_nonneg_left ih hq]
  obtain ⟨m,hm,hmc⟩ := hc' (N+K)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_assoc] at hmc
  have hlt : q^(K+k)*x N < c/2 := hK _ (Nat.le_add_right K k)
  linarith only [hmc,aux (K+k),hlt]

/-- The power B^n is applied to both the observations and
the absolute errors before the scalar recursion. -/
theorem critical_rate (x v : ℕ → ℝ) (B q : ℝ)
    (hB : 0 < B) (hq : 0 ≤ q) (hu : q < 1/B)
    (hx : Recurrent (fun n => B^n*x n))
    (hv : Small (fun n => B^(n+1)*v n)) (n : ℕ) :
    ∃ m ≥ n, q*x m + v m < x (m+1) := by
  have hqB : 0 ≤ q*B := mul_nonneg hq hB.le
  obtain ⟨m,hm,hm'⟩ :=
    no_contraction _ _ _ hqB ((lt_div_iff₀ hB).mp hu) hx hv n
  refine ⟨m,hm,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ B^(m+1) by positivity)
  simp only [pow_succ] at hm' ⊢
  linarith only [hm']

theorem dyadic_trace (x v : ℕ → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hu : q < 1/256)
    (hx : Recurrent (fun n => 256^n*x n))
    (hv : Small (fun n => 256^(n+1)*v n)) (n : ℕ) :
    ∃ m ≥ n, q*x m + v m < x (m+1) :=
  critical_rate x v 256 q (by norm_num) hq hu hx hv n

theorem dyadic_shell (x v : ℕ → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hu : q < 1/16)
    (hx : Recurrent (fun n => 16^n*x n))
    (hv : Small (fun n => 16^(n+1)*v n)) (n : ℕ) :
    ∃ m ≥ n, q*x m + v m < x (m+1) :=
  critical_rate x v 16 q (by norm_num) hq hu hx hv n

/-- Comparison of single-site disagreements through a fully
observed buffer in a square lattice sheet. -/
theorem buffer_bound (d : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h0 : d 0 ≤ 1) (h : ∀ k, d (k+1) ≤ 4*q*d k) (n : ℕ) :
    d n ≤ (4*q)^n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ]
    linarith only [h n,mul_le_mul_of_nonneg_left ih (show 0 ≤ 4*q by positivity)]

/-- A chain of approximate conditional updates with contractive
one-step propagation. Only the sum of errors is charged. -/
theorem sum_error (n : ℕ) (a e : ℕ → ℝ) (x : ℝ)
    (h0 : a 0 ≤ x) (h : ∀ k < n, a (k+1) ≤ a k + e k) :
    a n ≤ x + ∑ k ∈ range n, e k := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have u := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    rw [sum_range_succ]
    linarith only [u,h n (Nat.lt_succ_self n)]

/-- On a unit vector annihilated by a lower-rank comparison,
out is the terminal norm and K bounds the starting norm. -/
theorem rank_floor (q out err K R : ℝ)
    (hK : 0 < K) (hl : q ≤ out) (hh : out ≤ R*K + err) :
    (q-err)/K ≤ R := by
  rw [div_le_iff₀ hK]
  linarith only [hl,hh]

/-- A nonempty chain of terminal lower bounds. -/
theorem absorb (D O p e f : ℝ)
    (hl : D ≤ O+e)
    (hu : O ≤ D*p + f) (he : e+f ≤ D/2) (hd : 0 < D) :
    1/2 ≤ p := by
  by_contra! h
  linarith only [hl,hu,he,mul_lt_mul_of_pos_left h hd]

/-- A list of nonnegative logarithmic losses with bounded sum
has few entries above the prescribed threshold. The same
estimate is used over the radii and over the eigenvalues. -/
theorem loss_count {ι : Type*} (s : Finset ι) (L : ι → ℝ)
    (b C : ℝ) (hp : ∀ i ∈ s, 0 ≤ L i)
    (hs : ∑ i ∈ s, L i ≤ C) :
    ((s.filter (fun i => b < L i)).card : ℝ) * b ≤ C := by
  let t := s.filter (fun i => b < L i)
  have hc : (t.card : ℝ) * b = ∑ _i ∈ t, b := by
    simp [nsmul_eq_mul]
  rw [hc]
  calc
    _ ≤ ∑ i ∈ t, L i :=
      sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ s, L i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i hi _ => hp i hi)
    _ ≤ C := hs

/-- Telescope the logarithmic determinants without changing
the order of the intermediate predictions. -/
theorem log_budget (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (a i - a (i+1))) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

/-- Stable lower estimate after transfer from the exterior
projections to the two local shells. -/
theorem transmitted (x y a b e g h : ℝ)
    (hg : 0 ≤ g)
    (hx : x ≤ a+e) (hy : b ≤ y+2*e)
    (hr : g*a ≤ b) (he : (2+g)*e ≤ (g-h)*x) :
    h*x ≤ y := by
  linarith only [mul_le_mul_of_nonneg_left hx hg,hy,hr,he]

#print axioms row_moment
#print axioms profile_scale
#print axioms reflection_floor
#print axioms shell_step
#print axioms shell_product
#print axioms binary_loss
#print axioms no_contraction
#print axioms critical_rate
#print axioms dyadic_trace
#print axioms dyadic_shell
#print axioms buffer_bound
#print axioms sum_error
#print axioms rank_floor
#print axioms absorb
#print axioms loss_count
#print axioms log_budget
#print axioms transmitted

end ShellProfiles
