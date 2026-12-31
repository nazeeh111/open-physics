import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic parts of the fixed spatial lattice calculation. The
infinite-volume construction and the source of the moment identities
are separate analytic and representation-theoretic arguments. -/
namespace YangMills.Band
noncomputable section
open Finset

variable {I : Type*} [Fintype I]

/-- Block-norm estimate on a nonvacuum eigenvector. x and y are the
norms of the vector and its free Hamiltonian image in each support.
v is the error after the change of basis. -/
theorem physical (x y v : I → ℝ) {k t r : ℝ}
    (hne : 0 < ∑ i, x i)
    (hr : r ≤ 1)
    (free : ∀ i, 4*k*x i ≤ y i)
    (eqn : ∀ i, y i ≤ t*x i + v i)
    (rel : (∑ i, v i) ≤ r * ∑ i, y i) :
    4*k*(1-r) ≤ t := by
  apply le_of_mul_le_mul_right _ hne
  have h := sum_le_sum (s := univ) (fun i _ => free i)
  have g := sum_le_sum (s := univ) (fun i _ => eqn i)
  rw [← mul_sum] at h
  rw [sum_add_distrib, ← mul_sum] at g
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr),g,rel]

/-- The exact second-order correction is a weighted square. -/
theorem fluctuation (w c : I → ℝ) {k : ℝ}
    (hk : 0 < k) (hc : ∀ i, 0 ≤ c i)
    (mass : ∑ i, w i = 1) (mean : ∑ i, w i*c i = 2*k) :
    16*k^2*((∑ i, w i/(2*k+c i))-1/(4*k)) =
      ∑ i, w i * (c i-2*k)^2 / (2*k+c i) := by
  have term (i : I) :
      w i * (c i-2*k)^2 / (2*k+c i) =
      16*k^2*(w i/(2*k+c i)) + w i*c i - 6*k*w i := by
    have hp : 0 < 2*k+c i := by linarith [hc i]
    field_simp
    ring
  simp_rw [term]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, mean, mass]
  field_simp
  ring

/-- d is the real dimension of the simple Lie algebra. c ranges over
the constituents of the tensor product on the shared link. -/
theorem enhancement (w c : I → ℝ) {k d : ℝ}
    (hk : 0 < k) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, 0 ≤ c i) (hu : ∀ i, c i ≤ 4*k)
    (mass : ∑ i, w i = 1) (mean : ∑ i, w i*c i = 2*k)
    (var : d * (∑ i, w i*(c i-2*k)^2) = 4*k^2) :
    1/(4*k)+1/(24*k*d) ≤ ∑ i, w i/(2*k+c i) := by
  have term (i : I) :
      w i*(c i-2*k)^2 ≤ 6*k * (w i*(c i-2*k)^2 / (2*k+c i)) := by
    have hp : 0 < 2*k+c i := by linarith [hc i]
    rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm (6*k)]
    exact mul_le_mul_of_nonneg_left (by linarith [hu i])
      (mul_nonneg (hw i) (sq_nonneg _))
  have bound := sum_le_sum (s := univ) (fun i _ => term i)
  rw [← mul_sum, ← fluctuation w c hk hc mass mean] at bound
  have h := mul_le_mul_of_nonneg_left bound hd.le
  rw [var] at h
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity : 0 < 24*k*d)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*k^2 by positivity)
  linarith only [h]

/-- Real part of the edge to face incidence estimate. The same
bound applies to the imaginary part. -/
theorem incidence (a b c x y z : ℝ) :
    3*((a*y+b*x)^2+(a*z+c*x)^2+(b*z+c*y)^2) ≤
        4*(a^2+b^2+c^2)*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (a*y-b*x), sq_nonneg (a*z-c*x),
    sq_nonneg (b*z-c*y), sq_nonneg (a*x-b*y),
    sq_nonneg (a*x-c*z), sq_nonneg (b*y-c*z)]

lemma pair (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ua : a ≤ 2) (ub : b ≤ 2) :
    a^2+b^2 ≤ 4+a*b := by
  rcases le_total a b with h|h
  · linarith only [mul_le_mul_of_nonneg_left h ha,
      mul_nonneg (sub_nonneg.mpr ub) (show 0 ≤ b+2 by linarith)]
  · linarith only [mul_le_mul_of_nonneg_left h hb,
      mul_nonneg (sub_nonneg.mpr ua) (show 0 ≤ a+2 by linarith)]

/-- Trial on the constant edge vector. On the momentum cube the
coordinates twice the half-angle cosines lie in the required interval. -/
theorem trial (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ua : a ≤ 2) (ub : b ≤ 2) (uc : c ≤ 2) :
    3*(2*(a^2+b^2+c^2)-8) ≤ (a+b)^2+(a+c)^2+(b+c)^2 := by
  linarith only [pair a b ha hb ua ub, pair a c ha hc ua uc, pair b c hb hc ub uc]

theorem diagonal (a : ℝ) :
    3*((a*1+a*1)^2+(a*1+a*1)^2+(a*1+a*1)^2) =
        4*(a^2+a^2+a^2)*(1^2+1^2+1^2) := by ring

theorem dispersion (u v w x y z : ℝ) :
    let a := 2*Real.cos (u/2)
    let b := 2*Real.cos (v/2)
    let c := 2*Real.cos (w/2)
    3*((a*y+b*x)^2+(a*z+c*x)^2+(b*z+c*y)^2 - 4*(x^2+y^2+z^2)) ≤
      (36-8*((1-Real.cos u)+(1-Real.cos v)+(1-Real.cos w)))*(x^2+y^2+z^2) := by
  have double (t : ℝ) : (2*Real.cos (t/2))^2 = 2+2*Real.cos t := by
    have h := Real.cos_two_mul (t/2)
    rw [show 2*(t/2) = t by ring] at h
    linarith
  dsimp only
  have h := incidence (2*Real.cos (u/2)) (2*Real.cos (v/2)) (2*Real.cos (w/2)) x y z
  rw [double u, double v, double w] at h
  linarith only [h]

/-- Second-order values for the defining doublet. -/
theorem doublet :
    let shared : ℝ := 1/4/3 + 3/4/7
    let hop := (1/6-shared)/4
    let diag := (1/6-1/10)/4+1/24+12*hop
    shared = 4/21 ∧ hop = -1/168 ∧ diag = -11/840 ∧
      diag+12*hop = -71/840 ∧ -8/3*hop = 1/63 := by norm_num

end
end YangMills.Band
#print axioms YangMills.Band.physical
#print axioms YangMills.Band.fluctuation
#print axioms YangMills.Band.enhancement
#print axioms YangMills.Band.incidence
#print axioms YangMills.Band.trial
#print axioms YangMills.Band.diagonal
#print axioms YangMills.Band.dispersion
#print axioms YangMills.Band.doublet
