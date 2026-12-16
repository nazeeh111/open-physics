import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite algebra for the transverse spectral calculation and mixed Fourier
comparison. The transfer operators, forms, regularity, Lie-theoretic
identifications and convergence arguments are analytic in the paper.
-/

namespace TransverseEdge

theorem skewHessian {ι : Type*} (s : Finset ι) (A B : ι → ι → ℝ)
    (hA : ∀ i j, A i j = -A j i) (hB : ∀ i j, B i j = B j i) :
    (∑ i ∈ s, ∑ j ∈ s, A i j * B i j) = 0 := by
  have h : (∑ i ∈ s, ∑ j ∈ s, A i j * B i j) =
      -(∑ i ∈ s, ∑ j ∈ s, A i j * B i j) := by
    apply (Finset.sum_comm (s := s) (t := s) (f := fun i j => A i j * B i j)).trans
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hA i j, hB i j]
    ring
  linarith

theorem mixedSquare {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, (a i - b i)^2)/2 =
      ((∑ i ∈ s, (a i)^2)+(∑ i ∈ s, (b i)^2))/2 -
       ∑ i ∈ s, a i * b i := by
  have hh (i : ι) : (a i - b i)^2 = (a i)^2 + (b i)^2 - 2*(a i*b i) := by
    ring
  simp only [hh, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem bracketSign (x y : ℝ) (h : x = -y) :
    -x+y = -2*x := by
  linarith

theorem strictComparison (q q₀ μ d n : ℝ) (hm : 0 ≤ μ) (hd : 0 < d)
    (hu : q₀ ≤ 2*q) (hl : (μ+d)*n ≤ q) :
    d/(2*d+μ)*(q₀-μ*n) ≤ q-μ*n := by
  have h1 := mul_nonneg (le_of_lt hd) (sub_nonneg.mpr hu)
  have h2 := mul_nonneg hm (sub_nonneg.mpr hl)
  rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 2*d+μ by linarith)]
  linarith

theorem velocityIdentity (a b c : ℝ) :
    let s := a+b+c
    s*(1+s) - (a*(1-a)+b*(1-b)+c*(1-c)) =
      s^2 + a^2+b^2+c^2 := by
  dsimp
  ring

theorem velocityStrict (a b c : ℝ) (h : 0 < a+b+c) :
    a*(1-a)+b*(1-b)+c*(1-c) < (a+b+c)*(1+(a+b+c)) := by
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c,
    mul_pos h h]

theorem subadditiveGap (a b t s r : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hc : t ≤ a+b+2*r) (hg : r ≤ s) :
    1+t/2 < (1+a/2)*(1+b/2)+s := by
  nlinarith [mul_pos ha hb]

theorem oscillator (b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : c^2-b^2=1) : c - 1/(c+b) = b := by
  have hp : 0 < c+b := by linarith
  field_simp
  nlinarith

theorem pairedTraceGap (a m b : ℝ) (hm : 0 < m)
    (hs : a^2 ≤ 3*m^2) (hb : 9*m ≤ 10*b) :
    20*a < 39*b := by
  apply lt_of_not_ge
  intro h
  have hf : 0 < b := by linarith
  have h1 := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 20*a+39*b by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ 10*b+9*m by linarith)
  nlinarith [mul_pos hm hm]

theorem polarization (x y z a b c : ℝ) :
    3*(x^2+y^2+z^2)*(a^2+b^2+c^2) -
    3*(x*a+y*b+z*c)^2 =
    3*((x*b-y*a)^2+(x*c-z*a)^2+(y*c-z*b)^2) := by
  ring

theorem wick (A s : ℝ) (hs : 0 < s) :
    (2*s)*(1/(2*s))*(-2*A)*(1/(2*s))= -A/s := by
  field_simp
  ring

theorem dilation (v t : ℝ) (ht : 0 < t) :
    (t^4*v)/(t^2)^3 = v/t^2 ∧ t*v/t^3 = v/t^2 := by
  constructor <;> field_simp
  all_goals ring

theorem scale (h : ℝ) (hh : 0 < h) :
    h^6/(h^2)^2=h^2 ∧ (h^2)^4/h^6=h^2 ∧ (h^3)^2/h^6=1 := by
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem localizationPair (a b c d : ℝ)
    (ha : a^2+b^2=1) (hc : c^2+d^2=1) :
    1-a*c-b*d=((a-c)^2+(b-d)^2)/2 := by
  linarith

end TransverseEdge

#print axioms TransverseEdge.skewHessian
#print axioms TransverseEdge.mixedSquare
#print axioms TransverseEdge.bracketSign
#print axioms TransverseEdge.strictComparison
#print axioms TransverseEdge.velocityIdentity
#print axioms TransverseEdge.velocityStrict
#print axioms TransverseEdge.subadditiveGap
#print axioms TransverseEdge.oscillator
#print axioms TransverseEdge.pairedTraceGap
#print axioms TransverseEdge.polarization
#print axioms TransverseEdge.wick
#print axioms TransverseEdge.dilation
#print axioms TransverseEdge.scale
#print axioms TransverseEdge.localizationPair
