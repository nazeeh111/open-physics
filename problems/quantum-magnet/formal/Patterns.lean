import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Finite arguments for the weak static fields in `paper/patterns.tex`.

A state can belong to any compact space. Its unperturbed free energy and
local expectations are real functions. A coordinate can be a site-letter
pair, or the real or imaginary part of a matrix entry. Identifying these
functions with quantum objects, proving the entropy and operator estimates,
and choosing translations by concentration are outside this file.
-/

open Finset
namespace Patterns

variable {ι X : Type*}

/-- Equation (pin). A global minimum of the nonlinear objective supplies
a fixed linear field which penalizes every squared deviation. -/
theorem pin (s : Finset ι) (p u : ι → ℝ) (F G h : ℝ)
    (hmin : G - h/2 * (∑ i ∈ s, u i ^ 2) ≤ F - h/2 * (∑ i ∈ s, p i ^ 2)) :
    h/2 * (∑ i ∈ s, (p i - u i)^2) ≤
      F - G - h * (∑ i ∈ s, u i * (p i - u i)) := by
  have expand : (∑ i ∈ s, (p i - u i)^2) =
      (∑ i ∈ s, p i ^ 2) - (∑ i ∈ s, u i ^ 2) -
        2 * (∑ i ∈ s, u i * (p i - u i)) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [expand]
  linarith

/-- The center is chosen once and works for every test state. The assumptions
concern the unperturbed problem only. Convexity and uniqueness are unnecessary. -/
theorem exists_pin [TopologicalSpace X] (A : Set X) (s : Finset ι)
    (F : X → ℝ) (p : X → ι → ℝ) (h : ℝ)
    (compact : IsCompact A) (nonempty : A.Nonempty)
    (continuous : ContinuousOn (fun x => F x - h/2 * ∑ i ∈ s, p x i ^ 2) A) :
    ∃ ω ∈ A, ∀ x ∈ A,
      h/2 * (∑ i ∈ s, (p x i - p ω i)^2) ≤
        F x - F ω - h * (∑ i ∈ s, p ω i * (p x i - p ω i)) := by
  obtain ⟨ω, hω, hmin⟩ := compact.exists_isMinOn nonempty continuous
  exact ⟨ω, hω, fun x hx => pin s (p x) (p ω) (F x) (F ω) h (hmin hx)⟩

/-- Equation (local) in total units. D is the actual deficit, E and Z
give energy and log partition contributions, and S is entropy. Cutting
costs at most b in each contribution. R pays for omitted coordinates.
The product comparison is an input, while the block penalties follow
from nonlinear minimality. -/
theorem block_lock {B : Type*} (blocks : Finset B) (s : Finset ι)
    (p u : B → ι → ℝ) (F G : B → ℝ)
    (h D E Z S Ecut Zcut b R total : ℝ) (hh : 0 ≤ h)
    (mins : ∀ j ∈ blocks, G j - h/2 * (∑ i ∈ s, u j i ^ 2) ≤
                           F j - h/2 * (∑ i ∈ s, p j i ^ 2))
    (rest : total ≤ (∑ j ∈ blocks, ∑ i ∈ s, (p j i - u j i)^2) + R)
    (deficit : D = E - S + Z)
    (energy : Ecut ≤ E + b) (partition : Zcut ≤ Z + b)
    (product : (∑ j ∈ blocks,
       (F j - G j - h * ∑ i ∈ s, u j i * (p j i - u j i))) ≤ Ecut - S + Zcut) :
    h/2 * total -
        (2*b + h/2 * R) ≤ D := by
  have bound : h/2 * (∑ j ∈ blocks, ∑ i ∈ s, (p j i - u j i)^2) ≤
      Ecut - S + Zcut := by
    rw [mul_sum]
    exact le_trans (sum_le_sum fun j hj =>
      pin s (p j) (u j) (F j) (G j) h (mins j hj)) product
  linarith [mul_le_mul_of_nonneg_left rest hh]

/-- For a score separated from the chosen profile by Nδ/8,
Cauchy-Schwarz forces a total squared deviation of at least Nδ²/(64s).
Here s bounds the alphabet size and N is the volume. -/
theorem score_gap (I : Finset ι) (p u w : ι → ℝ) (N s δ : ℝ)
    (hN : 0 < N) (hs : 0 < s) (hd : 0 < δ) (size : (I.card : ℝ) ≤ N*s)
    (weights : ∀ i ∈ I, |w i| ≤ 1)
    (cancel : (∑ i ∈ I, w i * u i) ≤ N*δ/8)
    (score : N*δ/4 ≤ ∑ i ∈ I, w i * p i) :
    N * δ^2 / (64*s) ≤ ∑ i ∈ I, (p i - u i)^2 := by
  have gap : N*δ/8 ≤ ∑ i ∈ I, w i * (p i - u i) := by
    simp_rw [mul_sub, sum_sub_distrib]
    linarith
  have norm : (∑ i ∈ I, w i ^ 2) ≤ N*s := by
    calc
      _ ≤ ∑ _i ∈ I, (1 : ℝ) := by
        apply sum_le_sum
        intro i hi
        simpa using sq_le_sq.mpr (show |w i| ≤ |(1:ℝ)| by simpa using weights i hi)
      _ ≤ _ := by simpa using size
  have sq : (N*δ/8)^2 ≤ (N*s) * ∑ i ∈ I, (p i - u i)^2 := by
    calc
      _ ≤ (∑ i ∈ I, w i * (p i - u i))^2 :=
        pow_le_pow_left₀ (by positivity) gap 2
      _ ≤ _ := le_trans (sum_mul_sq_le_sq_mul_sq I w (fun i => p i - u i))
        (mul_le_mul_of_nonneg_right norm (sum_nonneg fun _ _ => sq_nonneg _))
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 64*s)).mpr
  apply le_of_mul_le_mul_left _ hN
  linarith

/-- Equation (strict), with the constants and the total deficit of the paper.
Only the upper half of the absolute cancellation bound is needed. -/
theorem strict (I : Finset ι) (p u w : ι → ℝ) (N s δ h D err : ℝ)
    (hN : 0 < N) (hs : 0 < s) (hd : 0 < δ) (hh : 0 < h)
    (size : (I.card : ℝ) ≤ N*s) (weights : ∀ i ∈ I, |w i| ≤ 1)
    (cancel : (∑ i ∈ I, w i * u i) ≤ N*δ/8)
    (score : N*δ/4 ≤ ∑ i ∈ I, w i * p i)
    (localBound : h/2 * (∑ i ∈ I, (p i - u i)^2) - err ≤ D)
    (error : err ≤ h*δ^2/(256*s)*N) :
    h*δ^2/(256*s)*N ≤ D := by
  have gap := score_gap I p u w N s δ hN hs hd size weights cancel score
  have cmp := mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ h/2)
  have eq : h/2 * (N * δ^2 / (64*s)) = 2 * (h*δ^2/(256*s)*N) := by
    field_simp
    ring
  rw [eq] at cmp
  linarith

#print axioms pin
#print axioms exists_pin
#print axioms block_lock
#print axioms score_gap
#print axioms strict

section SoftMeasurement
open Real

/-- The soft decision probability for one outcome at a fixed word.
Its argument x is the vector of logits, including the dummy logit. -/
noncomputable def share (I : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  exp (x i) / ∑ j ∈ I, exp (x j)

private theorem denominator (I : Finset ι) (x : ι → ℝ) (hne : I.Nonempty) :
    0 < ∑ j ∈ I, exp (x j) :=
  sum_pos (fun _ _ => exp_pos _) hne

theorem share_pos (I : Finset ι) (x : ι → ℝ) (hne : I.Nonempty) (i : ι) :
    0 < share I x i :=
  div_pos (exp_pos _) (denominator I x hne)

theorem share_sum (I : Finset ι) (x : ι → ℝ) (hne : I.Nonempty) :
    ∑ i ∈ I, share I x i = 1 := by
  unfold share
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, mul_inv_cancel₀ (denominator I x hne).ne']

/-- Simultaneous changes of all logits cost at most twice the individual
change in the log ratio. No dependence on the size of the list enters. -/
theorem share_ratio (I : Finset ι) (x y : ι → ℝ) (A : ℝ)
    (step : ∀ i ∈ I, |x i - y i| ≤ A) (i : ι) (hi : i ∈ I) :
    share I x i ≤ exp (2*A) * share I y i := by
  have hne : I.Nonempty := ⟨i, hi⟩
  unfold share
  rw [← mul_div_assoc, div_le_div_iff₀ (denominator I x hne) (denominator I y hne),
    mul_sum, mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith [(abs_le.mp (step i hi)).2, (abs_le.mp (step j hj)).1]

private theorem relative_change (I : Finset ι) (x y : ι → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (step : ∀ i ∈ I, |x i - y i| ≤ A) (i : ι) (hi : i ∈ I) :
    |share I x i - share I y i| ≤ (exp (2*A)-1) * share I x i := by
  have fwd := share_ratio I x y A step i hi
  have rev := share_ratio I y x A
    (fun j hj => by rw [abs_sub_comm]; exact step j hj) i hi
  have hE : 0 ≤ exp (2*A)-1 := by linarith [add_one_le_exp (2*A)]
  refine abs_le.mpr ⟨by linarith, ?_⟩
  rcases le_total (share I x i) (share I y i) with h|h
  · exact le_trans (sub_nonpos.mpr h)
      (mul_nonneg hE (share_pos I x ⟨i, hi⟩ i).le)
  · linarith [mul_le_mul_of_nonneg_left h hE]

/-- Two simultaneous bounds on a probability change. The second can
use the mass of the complementary event, essential for a rare decision. -/
theorem root_change {x y r q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (h₁ : |x-y| ≤ r*x) (h₂ : |x-y| ≤ r*q) :
    (√x - √y)^2 ≤ r^2 * q := by
  rcases hx.eq_or_lt with h|h
  · subst x
    have : y = 0 := by simpa using h₁
    subst y
    simpa using mul_nonneg (sq_nonneg r) hq
  apply le_of_mul_le_mul_right _ h
  calc
    _ ≤ (√x - √y)^2 * (√x + √y)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [sq_sqrt hx, sq_sqrt hy, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]
    _ = |x-y| * |x-y| := by
      rw [← mul_pow, mul_comm (√x - √y) (√x + √y), ← sq_sub_sq,
        sq_sqrt hx, sq_sqrt hy, ← sq, sq_abs]
    _ ≤ (r*x) * (r*q) := mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg hr hx)
    _ = _ := by ring

/-- A normalized pair of probability vectors with bounded relative changes
has squared Hellinger distance controlled by the non-dummy mass. -/
theorem overlap [DecidableEq ι] (I : Finset ι) (d : ι) (hd : d ∈ I)
    (p u : ι → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (ps : ∑ i ∈ I, p i = 1) (us : ∑ i ∈ I, u i = 1)
    (rel : ∀ i ∈ I, |p i - u i| ≤ r * p i) :
    0 ≤ 1 - (∑ i ∈ I, √(p i * u i)) ∧
    1 - (∑ i ∈ I, √(p i * u i)) ≤ r^2 * (1 - p d) := by
  have ps' : (∑ i ∈ I.erase d, p i) + p d = 1 := (sum_erase_add _ _ hd).trans ps
  have us' : (∑ i ∈ I.erase d, u i) + u d = 1 := (sum_erase_add _ _ hd).trans us
  have pq : (∑ i ∈ I.erase d, p i) = 1 - p d := by linarith
  have hq : 0 ≤ 1 - p d := by
    rw [← pq]
    exact sum_nonneg fun i hi => hp i (mem_of_mem_erase hi)
  have dummy : |p d - u d| ≤ r * (1 - p d) := by
    calc
      _ = |∑ i ∈ I.erase d, (u i - p i)| := by
        rw [sum_sub_distrib]
        congr 1
        linarith
      _ ≤ ∑ i ∈ I.erase d, |u i - p i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I.erase d, r * p i := by
        apply sum_le_sum
        intro i hi
        rw [abs_sub_comm]
        exact rel i (mem_of_mem_erase hi)
      _ = _ := by rw [← mul_sum, pq]
  have tail : (∑ i ∈ I.erase d, (√(p i) - √(u i))^2) ≤ r^2 * (1 - p d) := by
    rw [← pq, mul_sum]
    apply sum_le_sum
    intro i hi
    have h := mem_of_mem_erase hi
    exact root_change (hp i h) (hu i h) hr (hp i h) (rel i h) (rel i h)
  have db := root_change (hp d hd) (hu d hd) hr hq (rel d hd) dummy
  have sqsum : (∑ i ∈ I, (√(p i) - √(u i))^2) =
      2 * (1 - ∑ i ∈ I, √(p i * u i)) := by
    calc
      _ = ∑ i ∈ I, (p i + u i - 2*√(p i * u i)) := by
        apply sum_congr rfl
        intro i hi
        rw [sqrt_mul (hp i hi)]
        nlinarith [sq_sqrt (hp i hi), sq_sqrt (hu i hi)]
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, ps, us, ← mul_sum]
        ring
  constructor
  · have nn : 0 ≤ ∑ i ∈ I, (√(p i) - √(u i))^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · rw [← sum_erase_add _ _ hd] at sqsum
    linarith

/-- The scalar disturbance estimate in the cost lemma, directly for the
soft decision probabilities. If x and y are logits λ N m, L can be twice
the number of letters a local term can change. The constant depends on L
alone, including when the non-dummy mass is exponentially small. -/
theorem soft_cost [DecidableEq ι] (I : Finset ι) (d : ι) (hd : d ∈ I)
    (x y : ι → ℝ) (t L : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L)
    (step : ∀ i ∈ I, |x i - y i| ≤ t*L) :
    0 ≤ 1 - (∑ i ∈ I, √(share I x i * share I y i)) ∧
    1 - (∑ i ∈ I, √(share I x i * share I y i)) ≤
      (2*L*exp (2*L))^2 * t^2 * (1 - share I x d) := by
  have hne : I.Nonempty := ⟨d, hd⟩
  have bound : exp (2*(t*L)) - 1 ≤ 2*L*exp (2*L)*t := by
    let z := 2*(t*L)
    have hz : 0 ≤ z := by unfold z; positivity
    have hmax : z ≤ 2*L := by unfold z; nlinarith
    have aux := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
    rw [← exp_add, neg_add_cancel, exp_zero] at aux
    change exp z - 1 ≤ _
    calc
      _ ≤ z * exp z := by linarith
      _ ≤ z * exp (2*L) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hmax) hz
      _ = _ := by unfold z; ring
  rw [← mul_pow]
  apply overlap I d hd (share I x) (share I y) _ (by positivity)
    (fun i _ => (share_pos I x hne i).le) (fun i _ => (share_pos I y hne i).le)
    (share_sum I x hne) (share_sum I y hne)
  intro i hi
  exact le_trans (relative_change I x y (t*L) (by positivity) step i hi)
    (mul_le_mul_of_nonneg_right bound (share_pos I x hne i).le)

end SoftMeasurement
#print axioms denominator
#print axioms share_pos
#print axioms share_sum
#print axioms share_ratio
#print axioms relative_change
#print axioms root_change
#print axioms overlap
#print axioms soft_cost

section Energy
open Real
variable {Y : Type*}

/-- An exterior block of a local term. For a test vector ψ take
v y = ‖P_y ψ‖ and M y z the real part of the matrix element of the
term between P_y ψ and P_z ψ. The matrix-element norm estimate is
an input. Symmetry controls both weighted squares directly. -/
theorem block_energy (Ω : Finset Y) (M Δ : Y → Y → ℝ) (v q : Y → ℝ)
    (B C : ℝ) (hB : 0 ≤ B)
    (entry : ∀ y ∈ Ω, ∀ z ∈ Ω, |M y z| ≤ B * v y * v z)
    (symm : ∀ y ∈ Ω, ∀ z ∈ Ω, Δ y z = Δ z y)
    (loss : ∀ y ∈ Ω, ∀ z ∈ Ω, 0 ≤ Δ y z ∧ Δ y z ≤ C * q y) :
    |∑ y ∈ Ω, ∑ z ∈ Ω, Δ y z * M y z| ≤
      Ω.card * B * C * ∑ y ∈ Ω, q y * v y ^ 2 := by
  let a := fun y => B*C/2 * (q y * v y ^ 2)
  have pair : ∀ y ∈ Ω, ∀ z ∈ Ω, |Δ y z * M y z| ≤ a y + a z := by
    intro y hy z hz
    obtain ⟨nn, row⟩ := loss y hy z hz
    have col : Δ y z ≤ C * q z := (symm y hy z hz).le.trans (loss z hz y hy).2
    rw [abs_mul, abs_of_nonneg nn]
    unfold a
    linarith [mul_le_mul_of_nonneg_left (entry y hy z hz) nn,
      mul_nonneg (mul_nonneg hB nn) (sq_nonneg (v y - v z)),
      mul_le_mul_of_nonneg_right row (mul_nonneg hB (sq_nonneg (v y))),
      mul_le_mul_of_nonneg_right col (mul_nonneg hB (sq_nonneg (v z)))]
  calc
    _ ≤ ∑ y ∈ Ω, ∑ z ∈ Ω, (a y + a z) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro y hy
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (pair y hy))
    _ = _ := by
      simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      unfold a
      rw [← mul_sum]
      ring

/-- Cost within one exterior block, starting from the logit changes.
The only cardinality factor is the number of local strings in Ω. -/
theorem soft_energy [DecidableEq ι] (I : Finset ι) (d : ι) (hd : d ∈ I)
    (Ω : Finset Y) (x : Y → ι → ℝ) (M : Y → Y → ℝ) (v : Y → ℝ)
    (t L B : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (entry : ∀ y ∈ Ω, ∀ z ∈ Ω, |M y z| ≤ B * v y * v z)
    (step : ∀ y ∈ Ω, ∀ z ∈ Ω, ∀ i ∈ I, |x y i - x z i| ≤ t*L) :
    |∑ y ∈ Ω, ∑ z ∈ Ω,
      (1 - ∑ i ∈ I, √(share I (x y) i * share I (x z) i)) * M y z| ≤
      Ω.card * B * ((2*L*exp (2*L))^2 * t^2) *
        ∑ y ∈ Ω, (1 - share I (x y) d) * v y ^ 2 := by
  refine block_energy Ω M
    (fun y z => 1 - ∑ i ∈ I, √(share I (x y) i * share I (x z) i))
    v (fun y => 1 - share I (x y) d) B _ hB entry ?_ ?_
  · intro y _ z _
    have eq : (∑ i ∈ I, √(share I (x y) i * share I (x z) i)) =
        ∑ i ∈ I, √(share I (x z) i * share I (x y) i) := by
      apply sum_congr rfl
      intro i _
      exact congrArg Real.sqrt (mul_comm _ _)
    exact congrArg (fun r : ℝ => 1 - r) eq
  · intro y hy z hz
    exact soft_cost I d hd (x y) (x z) t L ht ht' hL (step y hy z hz)

end Energy
#print axioms block_energy
#print axioms soft_energy

section Selection
open Real
variable {Y : Type*}

/-- Competing with a single larger logit gives an exponential tail. -/
theorem share_tail (I : Finset ι) (x : ι → ℝ) (i j : ι) (hj : j ∈ I)
    (z : ℝ) (hgap : x i - x j ≤ -z) : share I x i ≤ exp (-z) := by
  have lower : exp (x j) ≤ ∑ k ∈ I, exp (x k) :=
    single_le_sum (fun _ _ => (exp_pos _).le) hj
  calc
    _ ≤ exp (x i) / exp (x j) :=
      div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) lower
    _ = exp (x i - x j) := (exp_sub _ _).symm
    _ ≤ _ := exp_le_exp.mpr hgap

/-- An outcome of conditional mean score below δ/4 has small total mass.
The hypothesis on b is supplied by comparison with the dummy logit. -/
theorem failed_mass (Ω : Finset Y) (μ b m : Y → ℝ) (δ ε : ℝ)
    (hδ : 0 < δ) (δmax : δ ≤ 1) (he : 0 ≤ ε)
    (hm : ∀ y ∈ Ω, -1 ≤ m y) (hp : ∀ y ∈ Ω, 0 ≤ μ y) (hs : ∑ y ∈ Ω, μ y = 1)
    (hb : ∀ y ∈ Ω, 0 ≤ b y)
    (tail : ∀ y ∈ Ω, m y < 3*δ/8 → b y ≤ ε)
    (fail : (∑ y ∈ Ω, μ y * b y * m y) < δ/4 * (∑ y ∈ Ω, μ y * b y)) :
    (∑ y ∈ Ω, μ y * b y) ≤ 16*ε/δ := by
  have bound : (∑ y ∈ Ω, (3*δ/8 * (μ y * b y) - 2*ε * μ y)) ≤
      ∑ y ∈ Ω, μ y * b y * m y := by
    apply sum_le_sum
    intro y hy
    have step : 3*δ/8 * b y - 2*ε ≤ b y * m y := by
      by_cases hh : m y < 3*δ/8
      · have small := tail y hy hh
        linarith [mul_le_mul_of_nonneg_right (hm y hy) (hb y hy),
          mul_le_mul_of_nonneg_right δmax (hb y hy)]
      · linarith [mul_le_mul_of_nonneg_right (le_of_not_gt hh) (hb y hy)]
    linarith [mul_le_mul_of_nonneg_left step (hp y hy)]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hs] at bound
  apply (le_div_iff₀ hδ).mpr
  linarith

/-- Sum the penalties of all successful labels. A is the extensive
penalty a N, C j is the probability-weighted conditional deficit.
The test is stated without division, so it also covers zero mass. -/
theorem selected_cost (I : Finset ι) (d : ι) (hd : d ∈ I) (J : Finset ι)
    (Ω : Finset Y) (μ : Y → ℝ) (m : Y → ι → ℝ) (C : ι → ℝ) (A δ t : ℝ)
    (hA : 0 ≤ A) (hδ : 0 < δ) (δmax : δ ≤ 1) (ht : 0 ≤ t)
    (hp : ∀ y ∈ Ω, 0 ≤ μ y) (hs : ∑ y ∈ Ω, μ y = 1)
    (hm : ∀ y ∈ Ω, ∀ j ∈ J, -1 ≤ m y j)
    (dummy : ∀ y ∈ Ω, m y d = δ/2)
    (nonneg : ∀ j ∈ J, 0 ≤ C j)
    (success : ∀ j ∈ J,
       δ/4 * (∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j) ≤
       (∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j * m y j) →
       A * (∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j) ≤ C j) :
    A * ((∑ j ∈ J, ∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j) -
      J.card * (16 * exp (-(t*δ/8)) / δ)) ≤ ∑ j ∈ J, C j := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro j hj
  rcases le_or_gt (δ/4 * (∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j))
      (∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j * m y j) with h|h
  · apply le_trans _ (success j hj h)
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hA
  · have small := failed_mass Ω μ (fun y => share I (fun i => t * m y i) j)
      (fun y => m y j) δ (exp (-(t*δ/8))) hδ δmax (exp_pos _).le
      (fun y hy => hm y hy j hj) hp hs
      (fun y _ => (share_pos I _ ⟨d, hd⟩ j).le)
      (fun y hy low => by
        apply share_tail I (fun i => t * m y i) j d hd
        rw [dummy y hy]
        linarith [mul_le_mul_of_nonneg_left low.le ht]) h
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr small)) (nonneg j hj)

/-- The best-match event can use a different witness j for every word.
Here t denotes the full logit scale λ N. -/
theorem match_mass [DecidableEq ι] (I : Finset ι) (d : ι) (hd : d ∈ I)
    (Ω G : Finset Y) (subset : G ⊆ Ω) (μ : Y → ℝ) (m : Y → ι → ℝ) (δ t : ℝ)
    (ht : 0 ≤ t) (hp : ∀ y ∈ Ω, 0 ≤ μ y) (hs : ∑ y ∈ Ω, μ y = 1)
    (dummy : ∀ y ∈ Ω, m y d = δ/2)
    (matched : ∀ y ∈ G, ∃ j ∈ I, δ ≤ m y j) :
    (∑ y ∈ G, μ y) ≤
      (∑ j ∈ I.erase d, ∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j) +
        exp (-(t*δ/2)) := by
  rw [sum_comm (s := I.erase d) (t := Ω)]
  have bound : (∑ y ∈ G, μ y) ≤
      ∑ y ∈ G, ((∑ j ∈ I.erase d, μ y * share I (fun i => t * m y i) j) +
                  μ y * exp (-(t*δ/2))) := by
    apply sum_le_sum
    intro y hy
    obtain ⟨j, hj, high⟩ := matched y hy
    have low : share I (fun i => t * m y i) d ≤ exp (-(t*δ/2)) := by
      apply share_tail I (fun i => t * m y i) d j hj
      rw [dummy y (subset hy)]
      linarith [mul_le_mul_of_nonneg_left high ht]
    let x := fun i => t * m y i
    have aux : (∑ j ∈ I.erase d, share I x j) + share I x d = 1 :=
      (sum_erase_add _ _ hd).trans (share_sum I x ⟨d, hd⟩)
    rw [← mul_sum, ← mul_add]
    apply le_trans (le_of_eq (mul_one (μ y)).symm)
    apply mul_le_mul_of_nonneg_left _ (hp y (subset hy))
    exact aux.symm.le.trans (add_le_add (le_refl _) low)
  have extend := sum_le_sum_of_subset_of_nonneg subset
    (f := fun y => (∑ j ∈ I.erase d, μ y * share I (fun i => t * m y i) j) +
                    μ y * exp (-(t*δ/2)))
    (fun y hy _ => add_nonneg (sum_nonneg fun j _ =>
      mul_nonneg (hp y hy) (share_pos I _ ⟨d, hd⟩ j).le) (mul_nonneg (hp y hy) (exp_pos _).le))
  have upper := bound.trans extend
  rw [sum_add_distrib, ← sum_mul, hs, one_mul] at upper
  exact upper

/-- For q above the exponential cutoff, the binary entropy is at most
q(1+A/8). This includes q = 1 with Lean's zero convention for log. -/
theorem binary_cost {q A : ℝ} (hq : exp (-(A/8)) ≤ q) (hq' : q ≤ 1) :
    -q * log q - (1-q) * log (1-q) ≤ q * (1 + A/8) := by
  have hp := lt_of_lt_of_le (exp_pos _) hq
  have hlog := log_le_log (exp_pos _) hq
  rw [log_exp] at hlog
  have comp : -(1-q) * log (1-q) ≤ q := by
    rcases hq'.eq_or_lt with h|h
    · subst q
      simp
    · have hr : 0 < 1 - q := sub_pos.mpr h
      have hh := mul_le_mul_of_nonneg_right
        (log_le_sub_one_of_pos (inv_pos.mpr hr)) hr.le
      rw [log_inv, sub_mul, inv_mul_cancel₀ hr.ne'] at hh
      linarith
  linarith [mul_le_mul_of_nonneg_left hlog hp.le]

/-- Absorb the measurement and coding costs. In the paper A = a N,
B = C λ² N, K = log k, and e bounds the total failed mass. -/
theorem absorb {q A B D K e : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hD : 0 ≤ D) (he : 0 ≤ e) (hA : 8 ≤ A) (hB : B ≤ A/8) (hK : K ≤ A/8)
    (cost : A * (q-e) ≤ D + B*q + (-q * log q - (1-q) * log (1-q)) + q*K) :
    q ≤ 2*D/A + 2*e + exp (-(A/8)) := by
  have hpos : 0 < A := by linarith
  rcases le_total (exp (-(A/8))) q with h|h
  · have half : q - 2*e ≤ 2*D/A := by
      apply (le_div_iff₀ hpos).mpr
      linarith [binary_cost h hq', mul_le_mul_of_nonneg_right hA hq,
        mul_le_mul_of_nonneg_right hB hq, mul_le_mul_of_nonneg_left hK hq]
    linarith [exp_pos (-(A/8))]
  · exact h.trans (le_add_of_nonneg_left (by positivity))

end Selection
#print axioms share_tail
#print axioms failed_mass
#print axioms selected_cost
#print axioms match_mass
#print axioms binary_cost
#print axioms absorb

section Event
open Real
variable {Y : Type*}

/-- The total mass of the non-dummy outcomes is a probability. -/
theorem selection_mass [DecidableEq ι] (I : Finset ι) (d : ι) (hd : d ∈ I)
    (Ω : Finset Y) (μ : Y → ℝ) (x : Y → ι → ℝ)
    (hp : ∀ y ∈ Ω, 0 ≤ μ y) (hs : ∑ y ∈ Ω, μ y = 1) :
    0 ≤ (∑ j ∈ I.erase d, ∑ y ∈ Ω, μ y * share I (x y) j) ∧
    (∑ j ∈ I.erase d, ∑ y ∈ Ω, μ y * share I (x y) j) ≤ 1 := by
  have pos : ∀ j, 0 ≤ ∑ y ∈ Ω, μ y * share I (x y) j :=
    fun j => sum_nonneg fun y hy => mul_nonneg (hp y hy) (share_pos I _ ⟨d, hd⟩ j).le
  refine ⟨sum_nonneg (fun j _ => pos j), ?_⟩
  calc
    _ ≤ ∑ j ∈ I, ∑ y ∈ Ω, μ y * share I (x y) j :=
      sum_le_sum_of_subset_of_nonneg (erase_subset d I) (fun j _ _ => pos j)
    _ = ∑ y ∈ Ω, μ y := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← mul_sum, share_sum I _ ⟨d, hd⟩, mul_one]
    _ = 1 := hs

/-- Finite form of the last step of the field theorem. Here A = a N,
t = λ N, B bounds the energy cost per unit selected mass, and C j is
the weighted conditional deficit. The quantum estimates are represented
by success and cost. The conclusion tracks all three exponential errors
before passing to a small list rate and large volumes. -/
theorem event_bound [DecidableEq ι] (I : Finset ι) (d : ι) (hd : d ∈ I)
    (Ω G : Finset Y) (subset : G ⊆ Ω) (μ : Y → ℝ) (m : Y → ι → ℝ) (C : ι → ℝ)
    (A B D δ t q : ℝ) (hA : 8 ≤ A) (hB : B ≤ A/8) (hD : 0 ≤ D)
    (hK : log ((I.erase d).card : ℝ) ≤ A/8)
    (hδ : 0 < δ) (δmax : δ ≤ 1) (ht : 0 ≤ t)
    (hp : ∀ y ∈ Ω, 0 ≤ μ y) (hs : ∑ y ∈ Ω, μ y = 1)
    (hm : ∀ y ∈ Ω, ∀ j ∈ I.erase d, -1 ≤ m y j)
    (dummy : ∀ y ∈ Ω, m y d = δ/2)
    (matched : ∀ y ∈ G, ∃ j ∈ I, δ ≤ m y j)
    (mass : q = ∑ j ∈ I.erase d, ∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j)
    (nonneg : ∀ j ∈ I.erase d, 0 ≤ C j)
    (success : ∀ j ∈ I.erase d,
       δ/4 * (∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j) ≤
       (∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j * m y j) →
       A * (∑ y ∈ Ω, μ y * share I (fun i => t * m y i) j) ≤ C j)
    (cost : (∑ j ∈ I.erase d, C j) ≤ D + B*q +
      (-q * log q - (1-q) * log (1-q)) + q * log ((I.erase d).card : ℝ)) :
    (∑ y ∈ G, μ y) ≤ 2*D/A + 2*((I.erase d).card*(16*exp (-(t*δ/8))/δ)) +
      exp (-(A/8)) + exp (-(t*δ/2)) := by
  have prob := selection_mass I d hd Ω μ (fun y i => t * m y i) hp hs
  have lower := selected_cost I d hd (I.erase d) Ω μ m C A δ t (by linarith)
    hδ δmax ht hp hs hm dummy nonneg success
  have event := match_mass I d hd Ω G subset μ m δ t ht hp hs dummy matched
  subst q
  exact event.trans (add_le_add
    (absorb prob.1 prob.2 hD (by positivity) hA hB hK (lower.trans cost)) (le_refl _))

end Event
#print axioms selection_mass
#print axioms event_bound
end Patterns
