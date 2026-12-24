import Q733.Bound
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
A four-dimensional parent that omits one single-qubit test.
The weighted physical inequality below is independent of the finite
certificate used for the stronger numerical gap.
-/
namespace Q733.Binary.Extension
noncomputable section
open Finset Matrix
open scoped Matrix
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] doubles symbols

lemma weighted_lower (U : Frame 4) :
    3 * alpha U 0 + 3 * (∑ p ∈ symbols, alpha U p) + (∑ p ∈ doubles, alpha U p) ≤
      massAll U := by
  let f := fun p => (coeffWeight p:ℝ)*alpha U p
  have ha (p : Label) : 0 ≤ f p :=
    mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
  have hu : (0:Label) ∉ symbols ∪ doubles := by
    exact fun t => (mem_union.mp t).elim symbol_not_zero double_not_zero
  have h0 : f 0 = 3 * alpha U 0 := by
    simp [f,coeffWeight,(wt_zero 0).mpr rfl]
  have h1 : ∑ p ∈ symbols, f p = 3*(∑ p ∈ symbols, alpha U p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by simp [f,coeffWeight,symbols_wt hp]
  have h2 : ∑ p ∈ doubles, f p = ∑ p ∈ doubles, alpha U p := by
    exact Finset.sum_congr rfl fun p hp => by simp [f,coeffWeight,doubles_wt hp]
  have ht := sum_le_sum_of_subset_of_nonneg (f:=f)
    (subset_univ (insert (0:Label) (symbols ∪ doubles))) (fun p _ _ => ha p)
  rw [sum_insert hu,sum_union disjoint_low,h0,h1,h2,← add_assoc] at ht
  exact ht

lemma weighted_upper (U : Frame 4) :
    massAll U ≤ 10*beta U 0 + 4*(∑ p ∈ symbols, beta U p) +
      2*(∑ p ∈ doubles, beta U p) := by
  have e : mean U (proj U) = beta U 0 := by
    rw [← mean_sand]
    change _ = mean U (W 0 * proj U * (W 0)ᴴ)
    rw [W_zero,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  exact upper_scalar (expanded_balance U) e (full_shadow_pos U)
    (beta_single U) (beta_pair U)

def m (a b c d : ℝ) : Square 4 :=
  diagonal (fun i : Fin 4 => ((![a,b,c,d] i : ℝ) : ℂ))

lemma values {U : Frame 4} {p : Label} {a b c d : ℝ} {z : ℂ}
    (h : cut U (W p) = z • m a b c d) :
    alpha U p = Complex.normSq z * (a+b+c+d)^2 ∧
    beta U p = Complex.normSq z * (a^2+b^2+c^2+d^2) := by
  unfold alpha beta
  rw [h]
  simp only [m, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    trace_diagonal, Fin.sum_univ_succ, smul_eq_mul, Complex.normSq_mul]
  simp [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.normSq_apply]
  constructor <;> ring_nf
  simp

def D : Square 4 := m (Real.sqrt 3) 2 2 (Real.sqrt 3)

lemma weight_matrix (a b c d : ℝ) :
    Dᴴ * m a b c d * D = m (3*a) (4*b) (4*c) (3*d) := by
  unfold D m
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine congrArg (fun x : Fin 4 → ℂ => Matrix.diagonal x) ?_
  funext i
  have h : (↑(Real.sqrt 3) : ℂ)^2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  fin_cases i <;> simp [Complex.star_def] <;> ring_nf <;> simp [h] <;> ring

lemma scale_cut (V : Frame 4) (A : Op) :
    cut (V * D) A = Dᴴ * cut V A * D := by
  simp only [cut,Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma detects_scaled (V : Frame 4) (p : Label) (z : ℂ) (h : cut V (W p) = z • 1) :
    alpha (V * D) p = 196 * Complex.normSq z ∧
    beta (V * D) p = 50 * Complex.normSq z := by
  have hi : (1 : Square 4) = m 1 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m, Matrix.diagonal_apply]
  have hd : cut (V * D) (W p) = z • m (3*1) (4*1) (4*1) (3*1) := by
    rw [scale_cut,h,hi,Matrix.mul_smul,Matrix.smul_mul,weight_matrix]
  obtain ⟨r,s⟩ := values hd
  rw [r,s]
  constructor <;> ring

lemma energy (V : Frame 4) (h : Vᴴ * V = 1) {e : Label}
    (he : e ∈ symbols) (other : Almost V e) :
    88 ≤ loss (V * D) 4 3 e := by
  have h0 : cut V (W 0) = (1:ℂ) • (1 : Square 4) := by
    rw [cut,W_zero,Matrix.mul_one,h,one_smul]
  obtain ⟨a,b⟩ := detects_scaled V 0 1 h0
  rw [Complex.normSq_one, mul_one] at a b
  have x : (∑ p ∈ symbols, loss (V * D) 4 3 p) ≤
      ∑ p ∈ symbols, if p=e then loss (V * D) 4 3 e else 0 := by
    apply sum_le_sum
    intro p hp
    by_cases k : p = e
    · simp [k]
    obtain ⟨z,hz⟩ := other p (by rw [symbols_wt hp]) (by rw [symbols_wt hp]; decide) k
    obtain ⟨ha,hb⟩ := detects_scaled V p z hz
    rw [if_neg k,loss,ha,hb]
    linarith only [Complex.normSq_nonneg z]
  have y : (∑ p ∈ doubles, loss (V * D) 2 1 p) ≤ 0 := by
    apply sum_nonpos
    intro p hp
    have k : p ≠ e := fun hpe => disjoint_left.mp disjoint_low (hpe ▸ he) hp
    obtain ⟨z,hz⟩ := other p (by rw [doubles_wt hp]; decide) (by rw [doubles_wt hp]) k
    obtain ⟨ha,hb⟩ := detects_scaled V p z hz
    rw [loss,ha,hb]
    linarith only [Complex.normSq_nonneg z]
  simp only [Finset.sum_ite_eq', if_pos he] at x
  unfold loss at x y ⊢
  simp only [sum_sub_distrib, ← Finset.mul_sum] at x y
  linarith only [a,b,x,y,weighted_lower (V*D),weighted_upper (V*D)]

lemma quadratic (c d b g : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : c+d ≤ 1) (hl : c-d ≤ b)
    (h : 88 ≤
      4*((3*(c+d))^2+(4*(b+g))^2+(4*(b-g))^2+(3*(c-d))^2) -
      3*(3*(c+d)+4*(b+g)+4*(b-g)+3*(c-d))^2) :
    1 ≤ 8*g^2 := by
  have e : 0 ≤ (1-c)^2-d^2 := by
    nlinarith only [hd, hu, mul_nonneg (sub_nonneg.mpr hu) hd]
  have y := mul_nonneg hc (show 0 ≤ 1-2*c+b by linarith only [hu,hl])
  linarith only [h,e,y,hc,sq_nonneg c,sq_nonneg (8*b+12*c)]

theorem middle_gap (V : Frame 4) (h : Vᴴ * V = 1) {e : Label}
    (he : e ∈ symbols) (other : Almost V e) (c d b g : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : c+d ≤ 1) (hl : c-d ≤ b)
    (z : ℂ) (hz : Complex.normSq z = 1)
    (diagV : cut V (W e) = z • m (c+d) (b+g) (b-g) (c-d)) :
    1 ≤ 8*g^2 := by
  have hdg : cut (V * D) (W e) =
      z • m (3*(c+d)) (4*(b+g)) (4*(b-g)) (3*(c-d)) := by
    rw [scale_cut,diagV,Matrix.mul_smul,Matrix.smul_mul,weight_matrix]
  obtain ⟨a,t⟩ := values hdg
  have H := energy V h he other
  rw [loss,a,t,hz,one_mul,one_mul] at H
  exact quadratic c d b g hc hd hu hl H

/-- Changing the sign and reversing the eigenvalues leaves the quadratic test
unchanged. No sign assumption is needed in this version. -/
theorem ordered_gap (V : Frame 4) (h : Vᴴ * V = 1) {e : Label}
    (he : e ∈ symbols) (other : Almost V e) (c d b g : ℝ)
    (hd : 0 ≤ d) (hu : c+d ≤ 1) (hl : c-d ≤ b) (hl' : b ≤ c+d)
    (hu' : -1 ≤ c-d) (z : ℂ) (hz : Complex.normSq z = 1)
    (diagV : cut V (W e) = z • m (c+d) (b+g) (b-g) (c-d)) :
    1 ≤ 8*g^2 := by
  rcases le_total 0 c with hc|hc
  · exact middle_gap V h he other c d b g hc hd hu hl z hz diagV
  have hdg : cut (V * D) (W e) =
      z • m (3*(c+d)) (4*(b+g)) (4*(b-g)) (3*(c-d)) := by
    rw [scale_cut,diagV,Matrix.mul_smul,Matrix.smul_mul,weight_matrix]
  obtain ⟨a,t⟩ := values hdg
  have H := energy V h he other
  rw [loss,a,t,hz,one_mul,one_mul] at H
  apply quadratic (-c) d (-b) g (by linarith) hd (by linarith) (by linarith)
  linarith only [H]

end
end Q733.Binary.Extension
