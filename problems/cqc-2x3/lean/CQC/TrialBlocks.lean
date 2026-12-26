import CQC.TestReflection
import CQC.MatrixSimpson

/-! Two-by-two blocks with qutrit entries. The matrix in the reverse
off-diagonal block of the trial will be evaluated at the reflected
integration parameter. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing
open scoped Matrix ComplexOrder ComplexConjugate

def part (M : Mat AB) (i j : A) : Mat B :=
  M.submatrix (fun k => (i,k)) (fun k => (j,k))

def pack (U V : Mat B) : Mat AB := fun i j =>
  if i.1 = j.1 then 0 else if i.1 = 0 then U i.2 j.2 else (star V) i.2 j.2

theorem part_times (X Y : Mat AB) (i j : A) :
    part (X*Y) i j = part X i 0 * part Y 0 j + part X i 1 * part Y 1 j := by
  ext k l : 1
  simp only [part,submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    Matrix.add_apply]

theorem part_star (X : Mat AB) (i j : A) : part (star X) i j = star (part X j i) := by
  ext k l : 1
  rfl

theorem part_minus (X Y : Mat AB) (i j : A) : part (X-Y) i j = part X i j - part Y i j := rfl

theorem part_erase (X : Mat AB) (i j : A) :
    part (Testing.erase Prod.fst X) i j = if i = j then part X i j else 0 := by
  ext k l : 1
  by_cases h : i = j <;> simp [part,Testing.erase,h]

theorem part_equal (U V : Mat B) (i : A) : part (pack U V) i i = 0 := by
  ext k l : 1
  simp [part,pack]

theorem part_forward (U V : Mat B) : part (pack U V) 0 1 = U := by
  ext k l : 1
  simp [part,pack]

theorem part_backward (U V : Mat B) : part (pack U V) 1 0 = star V := by
  ext k l : 1
  simp [part,pack]

theorem trace_parts (X : Mat AB) :
    trace X = trace (part X 0 0) + trace (part X 1 1) := by
  rw [trace,Fintype.sum_prod_type,Fin.sum_univ_two]
  rfl

theorem weighted_parts (X Y : Mat AB) :
    expect (Testing.erase Prod.fst X) Y =
    expect (part X 0 0) (part Y 0 0) + expect (part X 1 1) (part Y 1 1) := by
  unfold expect
  rw [trace_parts]
  simp [part_times,part_erase]

theorem pack_left (X : Mat AB) (U V : Mat B) :
    expect (Testing.erase Prod.fst X) (pack U V * star (pack U V)) =
    expect (part X 0 0) (U*star U) + expect (part X 1 1) (star V*V) := by
  rw [weighted_parts]
  simp [part_times,part_star,part_equal,part_forward,part_backward]

theorem pack_right (X : Mat AB) (U V : Mat B) :
    expect (Testing.erase Prod.fst X) (star (pack U V) * pack U V) =
    expect (part X 0 0) (V*star V) + expect (part X 1 1) (star U*U) := by
  rw [weighted_parts]
  simp [part_times,part_star,part_equal,part_forward,part_backward]

theorem real_star_swap (L V : Mat B) : expect L (star V) = expect (star L) V := by
  have he : trace (star (L*star V)) = star (trace (L*star V)) := by
    simp only [star_eq_conjTranspose,trace_conjTranspose]
  rw [Matrix.star_mul,star_star,trace_mul_comm] at he
  rw [expect,expect,he,Complex.star_def,Complex.conj_re]

theorem pack_pair {X : Mat AB} (hx : X.IsHermitian) (U V : Mat B) :
    expect (X-Testing.erase Prod.fst X) (pack U V) =
    expect (star (part X 0 1)) U + expect (star (part X 0 1)) V := by
  have he : part X 1 0 = star (part X 0 1) := by
    rw [← part_star,show star X = X from hx]
  unfold expect
  rw [trace_parts]
  simp only [part_times,part_minus,part_erase,part_equal,part_forward,part_backward,
    if_true,show (0:A) ≠ 1 by decide, show (1:A) ≠ 0 by decide,if_false,sub_zero,
    sub_self,Matrix.mul_zero,zero_add,add_zero,Complex.add_re,he]
  rw [add_comm]
  exact congrArg (_ + ·) (real_star_swap (part X 0 1) V)

end CQC.Cover.Physical.Bloch
