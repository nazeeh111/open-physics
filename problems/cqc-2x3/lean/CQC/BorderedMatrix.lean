import CQC.BoxCertificate
import CQC.DyadicSchur

/-! Matrix form of a list of scalar border tests. Symmetrization
of the seven by seven core avoids any convention for storing
off-diagonal coefficients. -/
noncomputable section
namespace CQC.Cover.Boxes.TestMatrix
open CQC.Cover.Elimination CQC.Rotation Finset

variable {ι κ : Type}

def positive [Fintype ι] (A : Form ι) := ∀ v, 0 ≤ quadratic A v

def sym (A : Form ι) : Form ι := fun i j => (A i j+A j i)/2

theorem symmetric (A : Form ι) : Elimination.Symmetric (sym A) := by
  intro i j
  rw [sym,sym,add_comm]

def expand [DecidableEq κ] (A : Form ι) (m : κ → ι → ℝ) (h : κ → ℝ) :
    Form (ι ⊕ κ)
  | .inl i, .inl j => A i j
  | .inl i, .inr j => m j i
  | .inr i, .inl j => m i j
  | .inr i, .inr j => if i = j then h i else 0

theorem expand_symmetric [DecidableEq κ] {A : Form ι} (ha : Elimination.Symmetric A)
    (m : κ → ι → ℝ) (h : κ → ℝ) : Elimination.Symmetric (expand A m h) := by
  rintro (i|i) (j|j)
  · exact ha i j
  · rfl
  · rfl
  by_cases e : i = j
  · subst j; rfl
  simp only [expand,if_neg e,if_neg (Ne.symm e)]

variable [Fintype ι]

theorem quadratic_sym (A : Form ι) (v : ι → ℝ) : quadratic (sym A) v = quadratic A v := by
  have swap : (∑ i, ∑ j, A j i*v i*v j) = quadratic A v := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have step (i j : ι) :
      sym A i j*v i*v j = (A i j*v i*v j + A j i*v i*v j)/2 := by rw [sym]; ring
  simp only [quadratic,step,← Finset.sum_div,Finset.sum_add_distrib]
  rw [swap,quadratic]
  ring

theorem quadratic_plus (A B : Form ι) (v : ι → ℝ) :
    quadratic (A+B) v = quadratic A v+quadratic B v := by
  simp only [quadratic,Pi.add_apply,add_mul,sum_add_distrib]

theorem quadratic_minus (A B : Form ι) (v : ι → ℝ) :
    quadratic (A-B) v = quadratic A v-quadratic B v := by
  simp only [quadratic,Pi.sub_apply,sub_mul,sum_sub_distrib]

variable [Fintype κ] [DecidableEq κ]

theorem quadratic_expand (A : Form ι) (m : κ → ι → ℝ) (h : κ → ℝ)
    (v : ι → ℝ) (y : κ → ℝ) :
    quadratic (expand A m h) (Sum.elim v y) = quadratic A v + border m h v y := by
  have hz (i : κ) :
      (∑ j, (if i = j then h i else 0)*y i*y j) = h i*(y i)^2 := by
    rw [sum_eq_single i]
    · simp [sq,mul_assoc]
    · intro j _ hn
      simp [Ne.symm hn]
    simp
  simp only [quadratic,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,expand,
    hz,sum_add_distrib,border,row,mul_sum]
  rw [sum_comm (f := fun i j => m j i*v i*y j)]
  have he : (∑ i, ∑ j, m i j*v j*y i) + (∑ i, ∑ j, m i j*y i*v j) =
      ∑ i, ∑ j, 2*y i*(m i j*v j) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  linarith only [he]

theorem expand_positive {A : Form ι} {m : κ → ι → ℝ} {h : κ → ℝ}
    (hp : positive (expand A m h)) (v : ι → ℝ) (y : κ → ℝ) :
    0 ≤ quadratic A v + border m h v y := by
  rw [← quadratic_expand]
  exact hp _

end CQC.Cover.Boxes.TestMatrix
