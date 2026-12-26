import CQC.JetMatrix
import CQC.PriceSchur

/-! The two signed five-dimensional matrices for one trial.
The bottom block is multiplied by the trial weight. Only the
three-dimensional data are divided by it at the conclusion. -/
namespace CQC.Cover.MomentBlock
open CQC.Cover.Grid CQC.Cover.Elimination CQC.Rotation Finset

abbrev Triple (α : Type) := Fin 3 → α
abbrev Three (α : Type) := Fin 3 → Fin 3 → α

def extend {α : Type} (V : Three α) (j l : Triple α) (a b c : α) : Fin 5 → Fin 5 → α :=
  ![![V 0 0,V 0 1,V 0 2,j 0,l 0],
    ![V 1 0,V 1 1,V 1 2,j 1,l 1],
    ![V 2 0,V 2 1,V 2 2,j 2,l 2],
    ![j 0,j 1,j 2,a,b],
    ![l 0,l 1,l 2,b,c]]

noncomputable section

def block (h s : ℝ) (U V : Three ℝ) (j l : Triple ℝ) :=
  extend (fun i k => U i k+s*V i k) j l (h*(45/11)) (h*(-s*45/11)) (h*(675/44))

def atVector (v : Triple ℝ) (a b : ℝ) : Fin 5 → ℝ := ![v 0,v 1,v 2,a,b]

theorem block_symmetric {U V : Three ℝ} (hu : Symmetric U) (hv : Symmetric V)
    (h s : ℝ) (j l : Triple ℝ) : Symmetric (block h s U V j l) := by
  have he (i k : Fin 3) : U i k+s*V i k = U k i+s*V k i := by rw [hu i k,hv i k]
  intro i k
  fin_cases i <;> fin_cases k <;> first
  | rfl
  | exact he 0 1
  | exact he 0 2
  | exact he 1 0
  | exact he 1 2
  | exact he 2 0
  | exact he 2 1

theorem value (h s : ℝ) (U V : Three ℝ) (j l v : Triple ℝ) (a b : ℝ) :
    quadratic (block h s U V j l) (atVector v a b) =
      quadratic U v + s*quadratic V v + (2*a*row j v+2*b*row l v+h*Price.bottom s a b) := by
  simp only [quadratic,Fin.sum_univ_five,Fin.sum_univ_three,row,Price.bottom]
  change ((U 0 0+s*V 0 0)*v 0*v 0 + (U 0 1+s*V 0 1)*v 0*v 1 + (U 0 2+s*V 0 2)*v 0*v 2 + j 0*v 0*a + l 0*v 0*b) +
    ((U 1 0+s*V 1 0)*v 1*v 0 + (U 1 1+s*V 1 1)*v 1*v 1 + (U 1 2+s*V 1 2)*v 1*v 2 + j 1*v 1*a + l 1*v 1*b) +
    ((U 2 0+s*V 2 0)*v 2*v 0 + (U 2 1+s*V 2 1)*v 2*v 1 + (U 2 2+s*V 2 2)*v 2*v 2 + j 2*v 2*a + l 2*v 2*b) +
    (j 0*a*v 0 + j 1*a*v 1 + j 2*a*v 2 + (h*(45/11))*a*a + (h*(-s*45/11))*a*b) +
    (l 0*b*v 0 + l 1*b*v 1 + l 2*b*v 2 + (h*(-s*45/11))*b*a + (h*(675/44))*b*b) = _
  ring

theorem qscale (U : Three ℝ) (v : Triple ℝ) (h : ℝ) :
    quadratic (fun i k => U i k / h) v = quadratic U v / h := by
  simp only [quadratic,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

theorem rscale (j v : Triple ℝ) (h : ℝ) :
    row (fun i => j i/h) v = row j v/h := by
  simp only [row,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem signed {h : ℝ} {U V : Three ℝ} {j l : Triple ℝ} (hh : 0 < h)
    (positive : ∀ v, 0 ≤ quadratic (block h 1 U V j l) v)
    (negative : ∀ v, 0 ≤ quadratic (block h (-1) U V j l) v) :
    Price.Moments (fun i k => U i k/h) (fun i k => V i k/h)
      (fun i => j i/h) (fun i => l i/h) := by
  intro s hs v a b
  have he : s = 1 ∨ s = -1 := by
    have hv : (s-1)*(s+1) = 0 := by linarith only [hs]
    rcases mul_eq_zero.mp hv with hx|hx
    · left; linarith
    right; linarith
  have hn : 0 ≤ quadratic (block h s U V j l) (atVector v a b) := by
    rcases he with rfl|rfl
    · exact positive _
    exact negative _
  rw [value] at hn
  rw [qscale,qscale,rscale,rscale]
  refine (div_nonneg hn hh.le).trans_eq ?_
  field_simp
  ring

end
end CQC.Cover.MomentBlock
