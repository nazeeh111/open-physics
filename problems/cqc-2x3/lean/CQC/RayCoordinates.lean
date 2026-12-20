import CQC.RayFrame

/-! The passage from a bilinear square to the gaps of the raw
and normalized Gram matrices in real coordinates. -/

noncomputable section
namespace CQC.Ray
open Finset

variable {ι I : Type*} [Fintype ι] [Fintype I]

def vec (x y : ι → ℝ) : ι → ℂ := fun i => ⟨x i,y i⟩

def joint (x y : ι → ℝ) : Form where
  a := ∑ i, (x i)^2
  b := ∑ i, (y i)^2
  c := ∑ i, x i*y i

def bil (A : ι → ι → ℝ) (x y : ι → ℝ) :=
  ∑ i, ∑ j, x i * A i j * y j

def subform (A : ι → ι → ℝ) (x y : ι → ℝ) : Form where
  a := bil A x x
  b := bil A y y
  c := (bil A x y + bil A y x)/2

theorem vec_pow (x y : ι → ℝ) :
    pow2 (vec x y) = (joint x y).a + (joint x y).b := by
  simp only [pow2, vec, Complex.sq_norm, Complex.normSq_apply, joint, sum_add_distrib]
  simp only [pow_two]

theorem vec_sq (x y : ι → ℝ) :
    ∑ i, (vec x y i)^2 = (joint x y).diff := by
  apply Complex.ext
  · simp only [pow_two,Complex.re_sum,Complex.mul_re,vec,Form.diff,joint,sum_sub_distrib]
  · simp only [pow_two,Complex.im_sum,Complex.mul_im,vec,Form.diff,joint,mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

theorem vec_sub (A : ι → ι → ℝ) (x y : ι → ℝ) :
    sq A (vec x y) = (subform A x y).diff := by
  apply Complex.ext
  · simp only [sq,subform,bil,Form.diff,Complex.re_sum,Complex.mul_re,Complex.mul_im,
      vec,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,add_zero,
      sum_sub_distrib]
  · simp only [sq,subform,bil,Form.diff,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      vec,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,add_zero,
      sum_add_distrib]
    ring

def combine (p r : ℝ) (x y : ι → ℝ) : ι → ℝ := fun i => p*x i+r*y i

theorem bil_change (A : ι → ι → ℝ) (x y : ι → ℝ) (p q r s : ℝ) :
    bil A (combine p r x y) (combine q s x y) =
      p*q*bil A x x+p*s*bil A x y+r*q*bil A y x+r*s*bil A y y := by
  simp only [bil,combine,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem subform_val (A : ι → ι → ℝ) (x y : ι → ℝ) (u v : ℝ) :
    (subform A x y).val u v = bil A (combine u v x y) (combine u v x y) := by
  rw [bil_change]
  simp only [subform,Form.val]
  ring

theorem subform_change (A : ι → ι → ℝ) (x y : ι → ℝ) (p q r s : ℝ) :
    subform A (combine p r x y) (combine q s x y) =
      (subform A x y).change p q r s := by
  simp only [subform,Form.change,Form.val,bil_change]
  congr 1 <;> ring

theorem joint_change (x y : ι → ℝ) (p q r s : ℝ) :
    joint (combine p r x y) (combine q s x y) =
      (joint x y).change p q r s := by
  simp only [joint,Form.change,Form.val,combine,mul_sum,sum_mul,← sum_add_distrib]
  congr 1 <;> exact sum_congr rfl fun i _ => by ring

/-- A family of real forms resolving the identity. Neither the
positivity nor the sum conditions require rank assumptions. -/
structure Resolution (A : I → ι → ι → ℝ) : Prop where
  pos : ∀ i x, 0 ≤ bil (A i) x x
  total : ∀ x, (∑ i, bil (A i) x x) = ∑ j, (x j)^2

variable {A B : I → ι → ι → ℝ}

theorem Resolution.mass (R : Resolution A) (x y : ι → ℝ)
    (h : joint x y = Form.idForm) :
    (∑ i, ((subform (A i) x y).a + (subform (A i) x y).b)) = 2 := by
  simp only [subform,sum_add_distrib,R.total]
  change (joint x y).a + (joint x y).b = 2
  rw [h]
  norm_num [Form.idForm]

def weighted (A B : I → ι → ι → ℝ) (β : ℝ) : I ⊕ I → ι → ι → ℝ :=
  Sum.elim A (fun i j k => β * B i j k)

def realize (ha : Resolution A) (hb : Resolution B)
    (x y : ι → ℝ) (h : joint x y = Form.idForm) (β : ℝ) :
    Realization (fun i => subform (A i) x y) (fun i => subform (B i) x y)
      (weighted A B β) β where
  v := vec x y
  trace0 := by rw [vec_sq,h]; apply Complex.ext <;> norm_num [Form.idForm,Form.diff]
  energy := by rw [vec_pow,h]; norm_num [Form.idForm]
  left i := vec_sub (A i) x y
  right i := by
    rw [← vec_sub]
    simp only [weighted,Sum.elim_inr,sq,Complex.ofReal_mul,mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  massQ := ha.mass x y h
  massR := hb.mass x y h
  posQ i s t := by rw [subform_val]; exact ha.pos i _
  posR i s t := by rw [subform_val]; exact hb.pos i _

end CQC.Ray
