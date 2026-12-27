import CQC.BorderedMatrix
import CQC.JetMatrix

/-! Exact zero rows may be removed before using interval
arithmetic. On the retained coordinates an arbitrary nonzero
diagonal rescaling is allowed, including x on the second row. -/
noncomputable section
namespace CQC.Cover.Boxes.TestMatrix
open CQC.Cover.Elimination CQC.Cover.Grid CQC.Rotation Finset

variable {ι κ : Type}

structure Selection (ι κ : Type) where
  keep : ι → Bool
  forward : ι → κ
  back : κ → ι
  read : ∀ i, keep i = true → back (forward i) = i

def Quiet (A : Form ι) (s : Selection ι κ) :=
  ∀ i, s.keep i = false → ∀ j, A i j = 0

def compress (s : Selection ι κ) (d : κ → ℝ) (A : Form ι) : Form κ :=
  fun i j => d i*d j*A (s.back i) (s.back j)

theorem compress_sym {A : Form ι} (ha : Elimination.Symmetric A)
    (s : Selection ι κ) (d : κ → ℝ) : Elimination.Symmetric (compress s d A) := by
  intro i j
  rw [compress,compress,mul_comm (d i),ha (s.back i) (s.back j)]

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

def transport (f : ι → κ) (v : ι → ℝ) (j : κ) :=
  ∑ i, if f i = j then v i else 0

theorem transport_sum (f : ι → κ) (v : ι → ℝ) (a : κ → ℝ) :
    ∑ j, a j*transport f v j = ∑ i, a (f i)*v i := by
  simp only [transport,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite]

theorem transport_quadratic (A : Form κ) (f : ι → κ) (v : ι → ℝ) :
    quadratic A (transport f v) = quadratic (fun i j => A (f i) (f j)) v := by
  unfold quadratic
  have he (i : κ) :
      (∑ j, A i j*transport f v i*transport f v j) = ∑ j, A i (f j)*transport f v i*v j :=
    transport_sum f v (fun j => A i j*transport f v i)
  simp only [he]
  rw [sum_comm,sum_comm (f := fun i j => A (f i) (f j)*v i*v j)]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,← sum_mul,transport_sum f v (fun i => A i (f j))]

variable {s : Selection ι κ} {A : Form ι} {d : κ → ℝ}

theorem decompress (ha : Elimination.Symmetric A) (hz : Quiet A s)
    (hd : ∀ i, d i ≠ 0) (hp : positive (compress s d A)) : positive A := by
  intro v
  let w : ι → ℝ := fun i => if s.keep i then v i/d (s.forward i) else 0
  have hi := hp (transport s.forward w)
  rw [transport_quadratic] at hi
  refine hi.trans_eq ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases he : s.keep i with
  | false => simp [w,he,hz i he]
  | true =>
    cases hf : s.keep j with
    | false =>
      rw [ha i j,hz j hf]
      simp [w,hf]
    | true =>
      simp only [w,he,hf,if_true,compress,s.read i he,s.read j hf]
      have h₁ := hd (s.forward i)
      have h₂ := hd (s.forward j)
      field_simp
      ring

omit [DecidableEq κ] in
theorem from_controls [LinearOrder κ] {w : Point} {p : Table κ} {order : Schedule κ}
    (hw : w.Inside) (ha : Elimination.Symmetric A) (hz : Quiet A s)
    (hd : ∀ i, d i ≠ 0) (he : Realizes p (compress s d A) w) (hp : passes p order = true) :
    positive A :=
  decompress ha hz hd (positive_form hw (compress_sym ha s d) he hp)

end CQC.Cover.Boxes.TestMatrix
