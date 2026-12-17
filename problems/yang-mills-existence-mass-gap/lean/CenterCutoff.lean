import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite parts of the optimal link-dimension theorem.
These results isolate the scalar estimates, weighted counting and power
identities. Analytic estimates and harmonic analysis remain separate. -/

namespace CenterCutoff

/-- A lower bound on the second moment and an upper support bound
require a positive mass outside a small ball. -/
theorem magnetic_tail (M c p : ℝ) (hM : 0 < M)
    (h : c*M ≤ (c/2)*M + p*M) : c/2 ≤ p := by
  apply le_of_not_gt
  intro hp
  nlinarith [mul_pos (sub_pos.mpr hp) hM]

/-- A squared error controlled by a sum of local errors, all with the
same upper bound. -/
theorem union_bound {I : Type*} (s : Finset I) (f : I → ℝ) (a e : ℝ)
    (ha : a^2 ≤ ∑ i ∈ s, f i) (hf : ∀ i ∈ s, f i ≤ e) :
    a^2 ≤ (s.card : ℝ)*e := by
  have h : ∑ i ∈ s, f i ≤ ∑ _i ∈ s, e := Finset.sum_le_sum hf
  simpa using ha.trans h

/-- In the residue decomposition, at least half the classes carry no
more than twice the average number of frequencies. -/
theorem heavy_residues {I : Type*} (s t : Finset I) (f : I → ℕ)
    (hsub : t ⊆ s) (ht : 0 < ∑ i ∈ s, f i)
    (hh : ∀ i ∈ t, 2*(∑ j ∈ s, f j) ≤ s.card * f i) :
    2*t.card ≤ s.card := by
  let N := ∑ i ∈ s, f i
  have hle : ∑ i ∈ t, f i ≤ N :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
  have h : ∑ _i ∈ t, 2*N ≤ ∑ i ∈ t, s.card * f i := Finset.sum_le_sum hh
  have hsum : (∑ i ∈ t, s.card * f i) = s.card * (∑ i ∈ t, f i) := by
    rw [Finset.mul_sum]
  rw [hsum, Finset.sum_const, smul_eq_mul] at h
  have hfinal := h.trans (Nat.mul_le_mul_left s.card hle)
  have hn : 0 < N := ht
  apply (Nat.le_of_mul_le_mul_right _ hn)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hfinal

/-- The residue projection retains substantial norm away from the case
that the exterior itself has at least one quarter of the norm. -/
theorem light_mass (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x^2+y^2=1) (hys : y ≤ 1/4)
    (h : 2*x/3-y ≤ z) : 1/3 ≤ z := by
  have hk : 7/8 ≤ x := by nlinarith
  linarith

/-- Relation of the heavy-fiber scale to the Weyl exponent. -/
theorem weyl_fibers (m p r : ℕ) (hr : 1 ≤ r) :
    m^(2*p+1) * m^(r-1) = m^(r+2*p) := by
  rw [← pow_add]
  congr 1
  omega

/-- Weighted fiber cost from the good half of the points. -/
theorem fiber_cost {I : Type*} (s : Finset I) (w : I → ℝ)
    (m l : ℝ) (hm : m/2 ≤ (s.card : ℝ)) (hl : 0 ≤ l)
    (hw : ∀ i ∈ s, l ≤ w i) :
    m*l/2 ≤ ∑ i ∈ s, w i := by
  have ha : ∑ _i ∈ s, l ≤ ∑ i ∈ s, w i := Finset.sum_le_sum hw
  simp only [Finset.sum_const, nsmul_eq_mul] at ha
  nlinarith [mul_le_mul_of_nonneg_right hm hl]

/-- Lower L² mass of a retained block family, stated with the weighted
Cauchy input. -/
theorem retained_mass (R a p : ℝ) (hr : 0 < R)
    (hp : 1/2 ≤ p) (hc : p^2 ≤ R*a) : 1/(4*R) ≤ a := by
  rw [div_le_iff₀ (by positivity : 0 < 4*R)]
  nlinarith

/-- In a central density the discarded squared masses can be controlled
by a supremum on individual eigenvalues times the total tail. -/
theorem discarded_mass {I : Type*} (s : Finset I) (p v : I → ℝ)
    (a : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hv : ∀ i ∈ s, v i ≤ a) :
    (∑ i ∈ s, p i*v i) ≤ a*(∑ i ∈ s, p i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hv i hi) (hp i hi)

/-- The two alternatives in the comparison of a local effect with
an exponential plaquette mark. -/
theorem effect (a b ν u : ℝ) (hn : 0 ≤ ν) (hb : 0 ≤ u*b)
    (ha : a ≤ 1) (hl : u*b < 1 → a ≤ 1-ν) :
    a ≤ (1-ν) + ν*u*b := by
  by_cases h : u*b < 1
  · nlinarith [hl h, mul_nonneg hn hb]
  · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) hn]

/-- A bound on the trace of a twirled projection controls the total
dimension of blocks with coefficient at least one half. -/
theorem effect_count {I : Type*} (s : Finset I) (a d : I → ℝ)
    (r : ℝ) (hp : ∀ i ∈ s, 1/2 ≤ a i)
    (ht : ∑ i ∈ s, a i * (d i)^2 ≤ r) :
    (∑ i ∈ s, (d i)^2) ≤ 2*r := by
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [mul_le_mul_of_nonneg_right (hp i hi) (sq_nonneg (d i))]

/-- The shifted plaquette forces a discrepancy in at least one of the
two factors appearing in the overlap. -/
theorem overlap_chord (x y z : ℝ) (hz : 0 ≤ z) (h : z ≤ x+y) :
    z^2/2 ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x-y), mul_le_mul_of_nonneg_right h hz,
    mul_le_mul_of_nonneg_right h (hz.trans h)]

/-- The binomial factor after scalar moment comparison is strictly
below one even when the original local mark is unbounded. -/
theorem subset_cost (ν u C : ℝ) (hn : 0 ≤ ν)
    (h : C*u ≤ 1/2) : 1-ν + C*ν*u ≤ 1-ν/2 := by
  nlinarith [mul_le_mul_of_nonneg_right h hn]

/-- Adding the omitted constant restores pointwise majorization. -/
theorem positive_majorant (k j δ : ℝ) (h : |k-j| ≤ δ) :
    k ≤ j+δ ∧ j+δ ≤ k+2*δ := by
  rw [abs_le] at h
  constructor <;> linarith

/-- Conversion of integrated kernel error on a bounded test pair. -/
theorem kernel_error {I : Type*} (s : Finset I) (w f g : I → ℝ)
    (n δ : ℝ) (hn : 0 ≤ n)
    (h : ∀ i ∈ s, |f i * g i| ≤ n)
    (hw : ∑ i ∈ s, |w i| ≤ δ) :
    |∑ i ∈ s, (f i * g i)*w i| ≤ n*δ := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hw hn)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)

/-- Comparing the spatial half-weights by their squared products. -/
theorem half_weight (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    (y-x)^2 ≤ y^2-x^2 := by
  nlinarith [mul_le_mul_of_nonneg_left hy hx]

/-- Endpoints need be changed only once in a comparison of heat powers. -/
theorem endpoints {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (X : Matrix I J ℝ) (Y : Matrix J I ℝ) (n : ℕ) :
    (X*Y)^(n+1) = X*(Y*X)^n*Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

/-- Amount lost when converting from a common normalization to each
transfer's own top eigenvalue. -/
theorem renormalize (a b c r : ℝ)
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : |a-b| ≤ c) : |a/r-b| ≤ c+(r-1) := by
  have hpos : 0 < r := by linarith
  have hcp : 0 ≤ c := (abs_nonneg _).trans hc
  rw [abs_le] at hc ⊢
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hcp,
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hr)]
  · have hdiv : a/r ≤ a :=
      (div_le_iff₀ hpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hr ha])
    linarith

end CenterCutoff

#print axioms CenterCutoff.magnetic_tail
#print axioms CenterCutoff.union_bound
#print axioms CenterCutoff.heavy_residues
#print axioms CenterCutoff.light_mass
#print axioms CenterCutoff.weyl_fibers
#print axioms CenterCutoff.fiber_cost
#print axioms CenterCutoff.retained_mass
#print axioms CenterCutoff.discarded_mass
#print axioms CenterCutoff.effect
#print axioms CenterCutoff.effect_count
#print axioms CenterCutoff.overlap_chord
#print axioms CenterCutoff.subset_cost
#print axioms CenterCutoff.positive_majorant
#print axioms CenterCutoff.kernel_error
#print axioms CenterCutoff.half_weight
#print axioms CenterCutoff.endpoints
#print axioms CenterCutoff.renormalize
