import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite scalar steps for Pairs of Fourier modes and levels at zero spatial momentum.
The trace interpolation, analytic limits and rank theorem are not formalized here.
-/
namespace PairedMomenta

theorem assignedHeat (g f w N : ℝ) (hN : N ≠ 0) :
    (g-w)/2 + (f-w)/2 = N*((g+f)/(2*N))-w := by
  field_simp
  ring

theorem endpointFits (p q w n : ℝ) (hw : 0 ≤ w) (hq : q ≤ 2*p)
    (hp : p*w ≤ n/2) : 0 ≤ n-q*w := by
  nlinarith [mul_le_mul_of_nonneg_right hq hw]

theorem intervalExponent (g f w n : ℝ) (h : g+f ≤ n)
    (hp : 0 < g+f) (hg : 2*w ≤ g) (hf : 2*w ≤ f) :
    2 ≤ 2*n/(g+f) ∧ (2*n/(g+f))*w ≤ n/2 := by
  constructor
  · rw [le_div_iff₀ hp]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left (show 4*w ≤ g+f by linarith) (hp.le.trans h)]

theorem dyadicGains (s b : ℤ) (h : 3*s < b) :
    3*s-b < 0 ∧ 3*(2*s+1)-6*(s+1) = -3 := by
  constructor
  · linarith
  · ring

section Sum
variable {ι : Type*} (s : Finset ι)

/-- Jensen on a real coordinate of the diagonal Q term. -/
theorem meanSquare (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * x i)^2 ≤ ∑ i ∈ s, w i * (x i)^2 := by
  let μ := ∑ i ∈ s, w i * x i
  have h : ∀ i ∈ s, 2*μ*(w i*x i) ≤ w i*(x i)^2 + μ^2*w i := by
    intro i hi
    nlinarith [mul_nonneg (hw i hi) (sq_nonneg (x i-μ))]
  have hu := Finset.sum_le_sum h
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ht] at hu
  dsimp [μ] at hu
  nlinarith

/-- The real and imaginary coordinates of the modulus square. -/
theorem expectedModulus (w x y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * x i)^2 + (∑ i ∈ s, w i * y i)^2 ≤
      ∑ i ∈ s, w i * ((x i)^2 + (y i)^2) := by
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (meanSquare s w x hw ht) (meanSquare s w y hw ht)

/-- Form comparison after the within-pair matrix and mixed diagonals are retained. -/
theorem reflectionForm (d q m z : ι → ℝ) (P err G : ℝ)
    (hd : ∀ i ∈ s, (d i)^2 ≤ q i)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hP : 0 ≤ P)
    (hG : P + ∑ i ∈ s, (q i + m i)*(z i)^2 ≤ G+err) :
    ∑ i ∈ s, (d i)^2*(z i)^2 ≤ G+err := by
  have h : ∀ i ∈ s, (d i)^2*(z i)^2 ≤ (q i + m i)*(z i)^2 := by
    intro i hi
    exact mul_le_mul_of_nonneg_right ((hd i hi).trans (le_add_of_nonneg_right (hm i hi)))
      (sq_nonneg _)
  linarith [Finset.sum_le_sum h]

theorem signedAverage (d : ι → ℝ) (C : ℝ)
    (h : ∀ σ : ι → ℝ, (∀ i ∈ s, |σ i| ≤ 1) →
      ∑ i ∈ s, σ i * d i ≤ C) : ∑ i ∈ s, |d i| ≤ C := by
  let σ (i : ι) : ℝ := if 0 ≤ d i then 1 else -1
  have hh : ∀ i ∈ s, |σ i| ≤ 1 := by
    intro i _
    unfold σ
    split <;> simp
  refine le_trans ?_ (h σ hh)
  refine Finset.sum_le_sum ?_
  intro i _
  unfold σ
  split
  next hi => simp [abs_of_nonneg hi]
  next hi => simp [abs_of_neg (lt_of_not_ge hi)]

end Sum

theorem spectralMargin (C c t u e : ℝ) (hc : 0 ≤ c) (ht : c ≤ t)
    (h : 4*C*u < c^2) (he : e ≤ c^2/4) :
    C*u < t^2-e := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hc (hc.trans ht))]

theorem firstGeometricCost (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (n : ℕ) :
    1-z^n ≤ (n : ℝ)*(1-z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hzn := pow_le_one₀ hz hu (n := n)
    nlinarith [mul_nonneg (sub_nonneg.mpr hzn) (sub_nonneg.mpr hu)]

theorem weightedGeometricCost (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (n : ℕ) :
    ((n : ℝ)+1)*(1-z)*z^n ≤ 1-z^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih hz
    rw [Nat.cast_succ, pow_succ z (n+1), pow_succ z n]
    rw [pow_succ] at h
    have hp := pow_le_one₀ hz hu (n := n+1)
    rw [pow_succ] at hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu)]

theorem transitionClipping (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (a b : ℕ) :
    z^a*(1-z^b) ≤ (b : ℝ)/((a : ℝ)+1) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ)<(a : ℝ)+1)]
  have h := mul_le_mul_of_nonneg_left (firstGeometricCost z hz hu b)
    (pow_nonneg hz a)
  have hs := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ)≤(a : ℝ)+1)
  have ht := mul_le_mul_of_nonneg_left (weightedGeometricCost z hz hu a)
    (Nat.cast_nonneg (α := ℝ) b)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (pow_nonneg hz (a+1))]

theorem gapFactor (m g : ℝ) (h : 2*m < g) :
    ∃ b : ℝ, m < b ∧ 2*b < g := by
  exact ⟨(2*m+g)/4, by linarith, by linarith⟩

/-- Collision count for representations of a momentum sum. -/
theorem balancedTuples {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  have h : ∀ i ∈ s, 2*f i*(∑ j ∈ s, f j) ≤
      (s.card : ℝ)*(f i)^2 + ∑ j ∈ s, (f j)^2 := by
    intro i _
    have h' : ∀ j ∈ s, 2*f i*f j ≤ (f i)^2 + (f j)^2 := by
      intro j _
      nlinarith [sq_nonneg (f i-f j)]
    have hs := Finset.sum_le_sum h'
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    exact hs
  have hu := Finset.sum_le_sum h
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hu
  nlinarith

/-- A trace estimate for the part perpendicular to the low projection. -/
theorem volumeOccupation (mass low high err1 err2 a k C n : ℝ)
    (hak : 0 ≤ a*k) (hc : 0 < C) (hm : a*k ≤ mass)
    (hl : low ≤ C*n) (hp : mass ≤ low + high + err1 + err2)
    (hh : high ≤ a*k/8) (he : err1 ≤ a*k/8) (hf : err2 ≤ a*k/8) :
    a*k/(2*C) ≤ n := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2*C)]
  linarith

/-- In the thermal restriction the loss enters only after fixing q. -/
theorem restrictedOccupation (mass err a k C n q : ℝ)
    (hc : 0 < C) (hq : 0 < q) (hm : a*k/2 ≤ mass)
    (hu : mass ≤ (C*n + err)/q) (he : err ≤ q*a*k/4) :
    q*a*k/(4*C) ≤ n := by
  have hw := (le_div_iff₀ hq).mp (hm.trans hu)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4*C)]
  linarith

theorem multiGapFactor (s m g : ℝ) (hs : 0 < s) (h : s*m < g) :
    ∃ b : ℝ, m < b ∧ s*b < g := by
  have h' : m < g/s := (lt_div_iff₀ hs).mpr (by linarith)
  exact ⟨(m+g/s)/2, by linarith, by
    rw [mul_comm, ← lt_div_iff₀ hs]
    linarith⟩

end PairedMomenta

#print axioms PairedMomenta.assignedHeat
#print axioms PairedMomenta.endpointFits
#print axioms PairedMomenta.intervalExponent
#print axioms PairedMomenta.dyadicGains
#print axioms PairedMomenta.meanSquare
#print axioms PairedMomenta.expectedModulus
#print axioms PairedMomenta.reflectionForm
#print axioms PairedMomenta.signedAverage
#print axioms PairedMomenta.spectralMargin
#print axioms PairedMomenta.firstGeometricCost
#print axioms PairedMomenta.weightedGeometricCost
#print axioms PairedMomenta.transitionClipping
#print axioms PairedMomenta.gapFactor

#print axioms PairedMomenta.balancedTuples
#print axioms PairedMomenta.volumeOccupation
#print axioms PairedMomenta.restrictedOccupation
#print axioms PairedMomenta.multiGapFactor
