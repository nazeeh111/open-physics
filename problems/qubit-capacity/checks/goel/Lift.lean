import Joint

/-!
A compression test. The output of a physical channel on two chosen
matrix units may be tested on several disjoint copies of a small space.
No assumption is needed on matrix elements outside those subspaces.
The pole need not be normalized.
-/
open DepolarizingCriterion Matrix
open scoped Matrix ComplexOrder ENNReal
noncomputable section
namespace QubitCapacity.Lift

theorem necessary {a b : ℕ} (C : QuantumChannel a b) (h : SatisfiesQuadCriterion C)
    (u v : Fin a → ℂ) (hv : normSq v = 1) (Z : Mat b) :
    2 * Complex.normSq ((Z * C.apply (ketBra v u)).trace) ≤
      (C.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re := by
  have hs := ((posSemidef_iff_innerC _).mp (h Z)).2 u
  rw [← trace_ketBra_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    ← C.trace_apply_mul, trace_ketBra_mul, ← Matrix.mulVec_mulVec, innerC_mulVec_conjTranspose,
    innerC_self_eq_normSq] at hs
  rw [C.trace_mul_apply, trace_mul_ketBra, innerC_mulVec_conjTranspose]
  have hcs := innerC_cauchy_schwarz ((C.adjoint Z)ᴴ *ᵥ u) v
  rw [hv, mul_one] at hcs
  simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hs
  linarith only [hs, hcs]

variable {ι σ : Type} [Fintype ι] [Fintype σ] {d : ℕ}

def inc (f : ι → Fin d) : Matrix (Fin d) ι ℂ :=
  Matrix.of fun i j => if f j = i then 1 else 0

def cut (f : ι → Fin d) (A : Mat d) : Matrix ι ι ℂ :=
  Matrix.of fun i j => A (f i) (f j)

omit [Fintype ι] in
lemma cut_eq (f : ι → Fin d) (A : Mat d) :
    (inc f)ᴴ * A * inc f = cut f A := by
  ext i j
  simp [inc, cut, Matrix.mul_apply, ite_mul, mul_ite]

omit [Fintype ι] [Fintype σ] in
lemma orth [DecidableEq ι] [DecidableEq σ] (f : σ × ι → Fin d) (hf : Function.Injective f)
    (s t : σ) :
    (inc (fun i => f (s,i)))ᴴ * inc (fun i => f (t,i)) =
      if s = t then (1 : Matrix ι ι ℂ) else 0 := by
  ext i j
  simp [inc, Matrix.mul_apply, mul_ite, hf.eq_iff]
  split_ifs <;> simp_all [Matrix.one_apply]

def spread (f : σ × ι → Fin d) (Z : Matrix ι ι ℂ) : Mat d :=
  ∑ s : σ, inc (fun i => f (s,i)) * Z * (inc (fun i => f (s,i)))ᴴ

lemma spread_mul (f : σ × ι → Fin d) (hf : Function.Injective f) (X Y : Matrix ι ι ℂ) :
    spread f X * spread f Y = spread f (X*Y) := by
  classical
  unfold spread
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single s]
  · let B := inc (fun i => f (s,i))
    have iso : Bᴴ * B = 1 := (orth f hf s s).trans (ite_eq_left rfl)
    change B * X * Bᴴ * (B * Y * Bᴴ) = B * (X * Y) * Bᴴ
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bᴴ B, iso, Matrix.one_mul]
  · intro t _ hne
    let B := inc (fun i => f (s,i))
    let D := inc (fun i => f (t,i))
    have van : Bᴴ * D = 0 := (orth f hf s t).trans (ite_eq_right (Ne.symm hne))
    change B * X * Bᴴ * (D * Y * Dᴴ) = 0
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bᴴ D, van, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  · intro h
    exact (h (Finset.mem_univ s)).elim

lemma spread_add (f : σ × ι → Fin d) (X Y : Matrix ι ι ℂ) :
    spread f X + spread f Y = spread f (X+Y) := by
  simp [spread, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma spread_adj (f : σ × ι → Fin d) (Z : Matrix ι ι ℂ) :
    (spread f Z)ᴴ = spread f Zᴴ := by
  simp [spread, Matrix.conjTranspose_sum, Matrix.mul_assoc]

lemma trace_spread (f : σ × ι → Fin d) (A : Mat d) (Z R : Matrix ι ι ℂ)
    (w : σ → ℂ) (sum : ∑ s, w s = 1)
    (h : ∀ s, cut (fun i => f (s,i)) A = w s • R) :
    (A * spread f Z).trace = (R * Z).trace := by
  unfold spread
  rw [Matrix.mul_sum, Matrix.trace_sum]
  calc
    _ = ∑ s, w s * (R * Z).trace := by
      refine Finset.sum_congr rfl fun s _ => ?_
      let B := inc (fun i => f (s,i))
      change (A * (B * Z * Bᴴ)).trace = _
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [show Bᴴ * A * B = w s • R by rw [cut_eq, h], Matrix.smul_mul, Matrix.trace_smul]
      rfl
    _ = _ := by rw [← Finset.sum_mul, sum, one_mul]

theorem criterion {a : ℕ} (C : QuantumChannel a d)
    (u v : Fin a → ℂ) (hv : normSq v = 1)
    (f : σ × ι → Fin d) (hf : Function.Injective f)
    (w : σ → ℂ) (sum : ∑ s, w s = 1)
    (R K X : Matrix ι ι ℂ)
    (pole : ∀ s, cut (fun i => f (s,i)) (C.apply (ketBra u u)) = w s • R)
    (tangent : ∀ s, cut (fun i => f (s,i)) (C.apply (ketBra v u)) = w s • K)
    (equation : R * X + X * R = K)
    (strict : 1/2 < (K * Xᴴ).trace.re) : ¬ SatisfiesQuadCriterion C := by
  intro good
  have h := necessary C good u v hv (spread f Xᴴ)
  rw [Matrix.trace_mul_comm (spread f Xᴴ), trace_spread f _ _ K w sum tangent,
    spread_adj, Matrix.conjTranspose_conjTranspose, spread_mul _ hf, spread_mul _ hf,
    spread_add, trace_spread f _ _ R w sum pole] at h
  have he : (R * (Xᴴ * X + X * Xᴴ)).trace = (K * Xᴴ).trace := by
    rw [← equation, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      ← Matrix.mul_assoc R Xᴴ X, Matrix.trace_mul_comm (R * Xᴴ) X]
    simp only [Matrix.mul_assoc]
    ring
  rw [he,Complex.normSq_apply] at h
  nlinarith only [h,strict,sq_nonneg (K*Xᴴ).trace.im]

end QubitCapacity.Lift
