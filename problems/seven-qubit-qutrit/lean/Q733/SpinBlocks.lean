import Q733.Physical

/-! Polarized spin trace formula on three logical blocks. The block
expression is the input obtained by contracting two alternating tensors.
The identity uses complex symmetric coefficient matrices of any size. -/
namespace Q733.SpinBlocks
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1100000

variable {n : Type*} [Fintype n]

abbrev Mat (n : Type*) := Matrix n n ℂ
abbrev Triple (n : Type*) := Fin 3 → Mat n

def R (A D : Triple n) : Mat n := ∑ i, (A i)ᴴ * D i

def B (a : ℂ) (A D : Triple n) (i j : Fin 3) : Mat n :=
  (if i = j then a • R A D else 0) - (A j)ᴴ * D i

theorem rotate (X Y Z : Mat n)
    (hx : Xᵀ = X) (hy : Yᵀ = Y) (hz : Zᵀ = Z) :
    trace ((Yᴴ * X) * (Xᴴ * Z)) = trace ((Xᴴ * X) * (Yᴴ * Z)) := by
  have f (A : Mat n) (h : Aᵀ = A) : (Aᴴ)ᵀ = Aᴴ := by
    ext i j
    have hi : A j i = A i j := congrFun (congrFun h i) j
    simp only [transpose_apply,conjTranspose_apply,hi]
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul,
      f X hx, f Y hy, hx, hz]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Z]
  simp only [Matrix.mul_assoc]

theorem polarized (A D : Triple n) (a b : ℂ)
    (ha : ∀ i, (A i)ᵀ = A i) (hd : ∀ i, (D i)ᵀ = D i) :
    ∑ i, ∑ j, trace (B a A A i j * B b A D j i) =
      (3*a*b-a-b+1) * trace (R A A * R A D) := by
  have exp (i j : Fin 3) :
      trace (B a A A i j * B b A D j i) =
        (if i=j then a*b*trace (R A A * R A D)
                        - a*trace (R A A * ((A i)ᴴ * D i))
                        - b*trace (((A i)ᴴ * A i) * R A D) else 0) +
          trace (((A i)ᴴ * A i) * ((A j)ᴴ * D j)) := by
    by_cases h : i = j
    · subst j
      simp only [B, if_true, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, trace_sub, trace_smul,smul_eq_mul]
      ring
    · simp only [B, if_neg h, if_neg (Ne.symm h), zero_sub, neg_mul_neg, zero_add]
      exact rotate _ _ _ (ha i) (ha j) (hd j)
  simp only [exp, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [← Finset.mul_sum, ← trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul]
  unfold R
  ring

theorem variance (A : Triple n) (ha : ∀ i, (A i)ᵀ = A i) :
    ∑ i, ∑ j, trace (B (1/3) A A i j * B (1/3) A A j i) =
      (2/3) * trace (R A A * R A A) := by
  rw [polarized A A _ _ ha ha]
  ring

theorem first_variation (A D : Triple n)
    (ha : ∀ i, (A i)ᵀ = A i) (hd : ∀ i, (D i)ᵀ = D i) :
    ∑ i, ∑ j, trace (B (1/3) A A i j * B 1 A D j i) =
      (2/3) * trace (R A A * R A D) := by
  rw [polarized A D _ _ ha hd]
  ring

end
end Q733.SpinBlocks
