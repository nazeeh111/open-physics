import MQSP.Corners

/-!
The norm identity in the counterexample is a finite computation over Gaussian
integers. Every list operation below has a proof relating it to Laurent
arithmetic. The closed integer computation is reduced by the Lean kernel.
-/
namespace MQSP
namespace GaussianTerms

abbrev Term := ℤ × ℤ × ℤ × ℤ

def product (x y : Term) : Term :=
  (x.1+y.1, x.2.1+y.2.1, x.2.2.1*y.2.2.1 - x.2.2.2*y.2.2.2,
    x.2.2.1*y.2.2.2 + x.2.2.2*y.2.2.1)

def flip (x : Term) : Term := (-x.1,-x.2.1,x.2.2.1,-x.2.2.2)

def convolution (xs ys : List Term) : List Term :=
  xs.flatMap fun x => ys.map (product x)

def collect (x : Term) : List Term → List Term
  | [] => [x]
  | y :: ys =>
    if x.1 = y.1 ∧ x.2.1 = y.2.1 then
      (x.1,x.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2) :: ys
    else y :: collect x ys

def simplifyTerms (xs : List Term) : List Term :=
  (xs.foldr collect []).filter fun x => !(x.2.2.1 == 0 && x.2.2.2 == 0)

noncomputable section
open ComplexConjugate

def value (x : Term) : Laurent 2 :=
  AddMonoidAlgebra.single (lattice2 x.1 x.2.1)
    ((x.2.2.1 : ℂ) + (x.2.2.2 : ℂ)*Complex.I)

def evaluate (xs : List Term) : Laurent 2 := (xs.map value).sum

theorem prod_eval (x y : Term) : value (product x y) = value x * value y := by
  obtain ⟨a,b,i,j⟩ := x
  obtain ⟨c,d,k,l⟩ := y
  have hv : lattice2 (a+c) (b+d) = lattice2 a b + lattice2 c d := by
    funext u
    simp only [lattice2,Pi.add_apply]
    split <;> rfl
  simp only [product,value,AddMonoidAlgebra.single_mul_single,hv,Int.cast_add,
    Int.cast_sub,Int.cast_mul]
  congr 1
  conv => rhs; rw [add_mul, mul_add, mul_add,
    mul_mul_mul_comm (j : ℂ) Complex.I (l : ℂ), Complex.I_mul_I]
  ring

theorem flip_eval (x : Term) : value (flip x) = adjoint (value x) := by
  have hv : lattice2 (-x.1) (-x.2.1) = -lattice2 x.1 x.2.1 := by
    funext u
    simp only [lattice2,Pi.neg_apply]
    split <;> rfl
  simp [value,flip,hv,adjoint_single,Complex.conj_I]

@[simp] theorem eval_nil : evaluate [] = 0 := rfl
@[simp] theorem eval_cons (x : Term) (xs : List Term) :
    evaluate (x :: xs) = value x + evaluate xs := by simp [evaluate]

theorem eval_append (xs ys : List Term) :
    evaluate (xs++ys) = evaluate xs + evaluate ys := by simp [evaluate]

theorem eval_flip (xs : List Term) :
    evaluate (xs.map flip) = adjoint (evaluate xs) := by
  induction xs with
  | nil => simp
  | cons a l h => simp [h,flip_eval]

theorem eval_left (x : Term) (xs : List Term) :
    evaluate (xs.map (product x)) = value x * evaluate xs := by
  induction xs with
  | nil => simp
  | cons a l h => simp [h,prod_eval,mul_add]

theorem eval_product (xs ys : List Term) :
    evaluate (convolution xs ys) = evaluate xs * evaluate ys := by
  unfold convolution
  induction xs with
  | nil => simp
  | cons a l h => rw [List.flatMap_cons,eval_append,eval_left,h,eval_cons,add_mul]

theorem eval_collect (x : Term) (xs : List Term) :
    evaluate (collect x xs) = value x + evaluate xs := by
  induction xs with
  | nil => simp [collect]
  | cons a l ih =>
    rw [collect]
    split
    · rename_i he
      rw [eval_cons,eval_cons,← add_assoc]
      congr 1
      simp only [value,he.1,he.2,Int.cast_add]
      rw [← AddMonoidAlgebra.single_add]
      congr 1
      ring
    · rw [eval_cons,ih,eval_cons,add_left_comm]

theorem eval_compact (xs : List Term) : evaluate (simplifyTerms xs) = evaluate xs := by
  have prune (l : List Term) :
      evaluate (l.filter fun x => !(x.2.2.1 == 0 && x.2.2.2 == 0)) = evaluate l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.filter_cons]
      split
      · rw [eval_cons,ih,eval_cons]
      · rename_i he
        simp at he
        rw [ih,eval_cons]
        simp [value,he.1,he.2]
  unfold simplifyTerms
  rw [prune]
  induction xs with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,eval_collect,ih,eval_cons]

/-- Equations (11) and (12) after the same common rescaling. -/
def pTerms : List Term :=
  [(-2,-2,222,0),(-2,0,724,-496),(-2,2,684,336),
   (0,-2,-732,-48),(0,0,1384,-719),(0,2,-732,-48),
   (2,-2,684,336),(2,0,724,-496),(2,2,222,0)]

def qTerms : List Term :=
  [(-2,-2,-222,0),(-2,0,-724,836),(-2,2,336,684),
   (0,-2,732,396),(0,2,-732,-396),
   (2,-2,-336,-684),(2,0,724,-836),(2,2,222,0)]

set_option maxHeartbeats 800000 in
theorem integer_identity :
    simplifyTerms (convolution pTerms (pTerms.map flip) ++
      convolution qTerms (qTerms.map flip)) = [(0,0,11400625,0)] := by
  decide +kernel

theorem norm_raw : evaluate pTerms * adjoint (evaluate pTerms) +
    evaluate qTerms * adjoint (evaluate qTerms) = scalar 11400625 := by
  have h := congrArg evaluate integer_identity
  rw [eval_compact,eval_append,eval_product,eval_product,eval_flip,eval_flip] at h
  have he : lattice2 0 0 = 0 := by funext j; simp [lattice2]
  simpa [value,he,scalar] using h

theorem scaled_first (t : ℂ) : scalar t⁻¹ * evaluate pTerms = nemethP t := by
  simp only [pTerms,eval_cons,eval_nil,add_zero,mul_add,value,scalar,
    AddMonoidAlgebra.single_mul_single,zero_add,nemethP]
  norm_num [div_eq_mul_inv,sub_eq_add_neg,add_assoc,mul_comm,mul_left_comm,mul_assoc,
    mul_add,add_mul]

end
end GaussianTerms

noncomputable section
open ComplexConjugate GaussianTerms

def nemethQ (t : ℂ) : Laurent 2 := scalar t⁻¹ * evaluate qTerms

theorem nemeth_norm (t : ℂ) (ht : t * conj t = 11400625) :
    nemethP t * adjoint (nemethP t) + nemethQ t * adjoint (nemethQ t) = 1 := by
  rw [← scaled_first, nemethQ,map_mul,map_mul,adjoint_scalar,
    mul_mul_mul_comm (scalar t⁻¹) _ (scalar (conj t⁻¹)),
    mul_mul_mul_comm (scalar t⁻¹) _ (scalar (conj t⁻¹)),← mul_add,
    norm_raw,scalar_mul,scalar_mul,map_inv₀,← mul_inv,ht]
  rw [inv_mul_cancel₀ (by norm_num : (11400625 : ℂ) ≠ 0),scalar_one]

/-- The very same target passes the norm test but fails at every length. -/
theorem nemeth_obstruction :
    let t : ℂ := 25 * (Real.sqrt (37*493) : ℂ)
    nemethP t * adjoint (nemethP t) + nemethQ t * adjoint (nemethQ t) = 1 ∧
      ∀ n : ℕ, ¬ ∃ a : Angles 2, a.word.steps = n ∧ a.word.matrix 0 0 = nemethP t := by
  let t : ℂ := 25 * (Real.sqrt (37*493) : ℂ)
  have ht : t * conj t = 11400625 := by
    have hs : (Real.sqrt (37*493) : ℂ) * (Real.sqrt (37*493) : ℂ) = 37*493 := by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
      norm_num
    unfold t
    rw [map_mul,Complex.conj_ofReal,map_ofNat,mul_mul_mul_comm,hs]
    norm_num
  exact ⟨nemeth_norm t ht,nemeth_all_lengths⟩

theorem norm_without_synthesis :
    ∃ P Q : Laurent 2, P * adjoint P + Q * adjoint Q = 1 ∧
      ∀ n : ℕ, ¬ ∃ a : Angles 2, a.word.steps = n ∧ a.word.matrix 0 0 = P := by
  let t : ℂ := 25 * (Real.sqrt (37*493) : ℂ)
  exact ⟨nemethP t,nemethQ t,nemeth_obstruction⟩

end
end MQSP
