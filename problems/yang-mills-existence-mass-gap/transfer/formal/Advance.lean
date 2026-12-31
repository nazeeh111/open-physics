import Variance
import Ratios
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Posterior contraction with one remote endpoint fixed. All numbers
refer to a single real mark, or a real sum of the separate bounds for
its two components. A row uses one and the same far boundary. -/
namespace YangMills.Advance
noncomputable section
open YangMills.Ratios Finset Real

variable {J : Type*} [Fintype J]

/-- a and b are conditional variances at each endpoint pair. Applying
the correlation test to a variable and its own prediction gives the
bound in this form. The defect is averaged after this step. -/
theorem regression (w a b e : J → ℝ) (c : ℝ)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (test : ∀ j, b j ≤ c * √(a j) * √(b j) + e j) :
    (∑ j, w j * b j) ≤ c^2 * (∑ j, w j * a j) + 2 * ∑ j, w j * e j := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have h := sq_nonneg (c*√(a j)-√(b j))
  rw [sub_sq,mul_pow,Real.sq_sqrt (ha j),Real.sq_sqrt (hb j)] at h
  have h' : b j ≤ c^2*a j+2*e j := by linarith only [h,test j]
  linarith only [mul_le_mul_of_nonneg_left h' (hw j)]

/-- A row records squared norms of successive predictions. The final
opposite wall is farther away in the old row. Its replacement has a
favorable sign. -/
def Row (n : ℕ) (A : ℕ → ℝ) (p e B : ℝ) : Prop :=
  A 0 - A 1 ≤ B ∧
    ∀ j < n, A (j+1)-A (j+2) ≤ p*(A j-A (j+2))+e

theorem propagate (n : ℕ) (A : ℕ → ℝ) (p e B q D : ℝ)
    (hp : 0 ≤ p) (hp1 : p < 1) (hrow : Row n A p e B)
    (law : (1-p)*q = p) (hd : 0 ≤ D) (cost : e ≤ (1-2*p)*D) :
    A n-A (n+1) ≤ q^n*B+D := by
  have aux (i : ℕ) (hi : i ≤ n) : A i-A (i+1) ≤ q^i*B+D := by
    induction i with
    | zero =>
      rw [pow_zero,one_mul]
      exact hrow.1.trans (le_add_of_nonneg_right hd)
    | succ j ih =>
      have hx := hrow.2 j (by omega)
      have hy := mul_le_mul_of_nonneg_left (ih (by omega)) hp
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hp1)
      rw [pow_succ',mul_add (1-p),← mul_assoc (1-p),← mul_assoc (1-p),law]
      linarith only [hx,hy,cost]
  exact aux n le_rfl

def Samples (x : ℕ → ℝ) (p B : ℝ) : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ A : ℕ → ℝ,
    Row n A p ((1-2*p)*ε) B ∧
      x n ≤ A n+ε ∧ A (n+1) ≤ x (n+1)+ε

theorem loss (x : ℕ → ℝ) (p B q : ℝ) (hp : 0 ≤ p) (hp1 : 2*p < 1)
    (law : (1-p)*q = p) (obs : Samples x p B) (n : ℕ) :
    Dec x n ≤ q^n*B := by
  by_contra! h
  let ε := (Dec x n-q^n*B)/4
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨A,hr,hx,hy⟩ := obs n ε he
  have hb := propagate n A p _ B q ε hp (by linarith) hr law he.le le_rfl
  unfold ε Dec at *
  linarith

/-- Only moment shape and finite row estimates with arbitrary precision
are assumed. The limiting observation need not have a bounded mass at
a single common rate of convergence. -/
theorem raw (x : ℕ → ℝ) (p B q : ℝ) (hp : 0 < p) (hp1 : 2*p < 1)
    (hq : 0 < q) (law : (1-p)*q=p) (obs : Samples x p B)
    (shape : LogConvex (Dec x)) : 0 ≤ Raw x q 0 := by
  exact (sign_iff x q 0).mpr (ratio_of_bound shape hq
    (loss x p B q hp.le hp1 law obs))

/-- Coefficient calculation for the entropy alternative. The input
is a chain-rule identity and a one-step data-processing inequality. -/
theorem information {a b q p err support cost : ℝ}
    (hp : 0 ≤ p) (hp' : p < 1) (hq : (1-p)*q=p)
    (chain : support ≤ a + b) (localTest : b ≤ p * support + err)
    (hc : err ≤ (1-p)*cost) : b ≤ q*a + cost := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp')
  rw [mul_add,← mul_assoc,hq]
  linarith only [localTest,hc,mul_le_mul_of_nonneg_left chain hp]

end
end YangMills.Advance

#print axioms YangMills.Advance.regression
#print axioms YangMills.Advance.propagate
#print axioms YangMills.Advance.loss
#print axioms YangMills.Advance.raw
#print axioms YangMills.Advance.information

namespace YangMills.Advance
noncomputable section
open scoped InnerProductSpace
open YangMills.Variance

/-- One sequential experiment with a fixed far endpoint. Conditional
expectation onto the moving endpoint and the far one is represented
by each of the orthogonal projections W. The class K can encode the
ordinary uniform bound. The correlation input after averaging is only
tested on functions of the two indicated pairs of walls. -/
structure Experiment (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) (c err B : ℝ) where
  Y : F
  W : ℕ → Obs F
  K : F → Prop
  size : ‖Y‖^2 ≤ B
  ready : ∀ j ≤ n+1, K ((W j).act Y)
  next : ∀ j ≤ n, (W (j+1)).act ((W j).act Y) = (W (j+1)).act Y
  skip : ∀ j < n, (W (j+2)).act ((W j).act Y) = (W (j+2)).act Y
  test : ∀ j < n, ∀ x y, K x → K y → (W j).act x = x → (W (j+1)).act y = y →
    ⟪x - (W (j+2)).act x, y - (W (j+2)).act y⟫_ℝ ≤
      c * ‖x - (W (j+2)).act x‖ * ‖y - (W (j+2)).act y‖ + err

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {n : ℕ} {c err B : ℝ}

lemma orth_residual (P W : Obs F) (x y z : F)
    (hy : P.act x = y) (hxz : W.act x = z) (hyz : W.act y = z) :
    ⟪x-z,y-z⟫_ℝ = ‖y-z‖^2 := by
  have hxy : ⟪x,y⟫_ℝ = ‖y‖^2 := by
    rw [← hy]
    have aux := P.symm x (P.act x)
    rw [P.fixes, real_inner_self_eq_norm_sq] at aux
    exact aux.symm
  have hx : ⟪x,z⟫_ℝ = ‖z‖^2 := by
    rw [← hxz]
    have aux := W.symm x (W.act x)
    rw [W.fixes, real_inner_self_eq_norm_sq] at aux
    exact aux.symm
  have hz : ⟪y,z⟫_ℝ = ‖z‖^2 := by
    rw [← hyz]
    have aux := W.symm y (W.act y)
    rw [W.fixes, real_inner_self_eq_norm_sq] at aux
    exact aux.symm
  rw [inner_sub_left,inner_sub_right,inner_sub_right, hxy,hx, real_inner_comm y z,
      hz,real_inner_self_eq_norm_sq,norm_sub_sq_real,hz]
  ring

def Experiment.seq (E : Experiment F n c err B) (j : ℕ) := ‖(E.W j).act E.Y‖^2

theorem Experiment.bound (E : Experiment F n c err B) :
    Row n E.seq (c^2) (2*err) B := by
  constructor
  · have h := (E.W 0).pyth E.Y
    unfold Obs.err at h
    unfold Experiment.seq
    linarith only [h,E.size,sq_nonneg ‖E.Y - (E.W 0).act E.Y‖,
      sq_nonneg ‖(E.W 1).act E.Y‖]
  intro j hj
  let x := (E.W j).act E.Y
  let y := (E.W (j+1)).act E.Y
  let z := (E.W (j+2)).act E.Y
  have hxy : (E.W (j+1)).act x = y := E.next j (by omega)
  have hxz : (E.W (j+2)).act x = z := E.skip j hj
  have hyz : (E.W (j+2)).act y = z := E.next (j+1) (by omega)
  have h := E.test j hj x y (E.ready j (by omega)) (E.ready (j+1) (by omega))
    ((E.W j).fixes E.Y) ((E.W (j+1)).fixes E.Y)
  rw [hxz,hyz,orth_residual _ _ _ _ _ hxy hxz hyz] at h
  have a := (E.W (j+2)).pyth x
  have b := (E.W (j+2)).pyth y
  unfold Obs.err at a b
  rw [hxz] at a
  rw [hyz] at b
  have k := sq_nonneg (c*‖x-z‖ - ‖y-z‖)
  rw [sub_sq, mul_pow] at k
  change ‖y‖^2 - ‖z‖^2 ≤ c^2*(‖x‖^2 - ‖z‖^2) + 2*err
  linarith only [h,b,congrArg (fun t : ℝ => c^2*t) a,k]

/-- Each approximation and row can have a different probability space. -/
def Reading {A : Type*} (G : A → Type*) [∀ a, NormedAddCommGroup (G a)]
    [∀ a, InnerProductSpace ℝ (G a)] (x : ℕ → ℝ) (c B : ℝ) : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ a : A,
    ∃ E : Experiment (G a) n c ((1-2*c^2)*ε/2) B,
      x n ≤ E.seq n + ε ∧ E.seq (n+1) ≤ x (n+1) + ε

theorem samples {A : Type*} (G : A → Type*) [∀ a, NormedAddCommGroup (G a)]
    [∀ a, InnerProductSpace ℝ (G a)] (x : ℕ → ℝ) (h : Reading G x c B) :
    Samples x (c^2) B := by
  intro n ε he
  obtain ⟨a,E,hu,hl⟩ := h n ε he
  refine ⟨E.seq, ?_, hu, hl⟩
  have hr := E.bound
  rw [show 2*((1-2*c^2)*ε/2) = (1-2*c^2)*ε by ring] at hr
  exact hr

end
end YangMills.Advance
#print axioms YangMills.Advance.Experiment.bound
#print axioms YangMills.Advance.samples
