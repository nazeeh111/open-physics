import CQC.CoverRecord
import Mathlib.Tactic.LinearCombination

/-! A dimension-three fact for the zero-gap argument.
If a Hermitian matrix is diagonal in an unbiased basis, both its
diagonal and that of its square are constant. Its three off-diagonal
magnitudes are therefore equal. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix Finset
open scoped Matrix ComplexOrder

def view (U : Frame B) (M : Mat B) :=
  star (U : Mat B) * M * (U : Mat B)

theorem view_mul (U : Frame B) (M N : Mat B) :
    view U (M * N) = view U M * view U N := by
  unfold view
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Mat B), onto, one_mul]

theorem view_add (U : Frame B) (M N : Mat B) :
    view U (M + N) = view U M + view U N := by
  rw [view,Matrix.mul_add,Matrix.add_mul,view,view]

theorem view_zero (U : Frame B) (M : Mat B) : view U M = 0 ↔ M = 0 := by
  refine ⟨fun h => ?_,fun e => by simp [view,e]⟩
  have a := congrArg (fun X : Mat B => (U : Mat B) * X * star (U : Mat B)) h
  simp only [view, Matrix.mul_assoc, mul_zero, zero_mul] at a
  rw [← Matrix.mul_assoc (U : Mat B), onto, one_mul, Matrix.mul_one] at a
  exact a

theorem view_trace (U : Frame B) (M : Mat B) : trace (view U M) = trace M := by
  rw [view,trace_mul_cycle,onto,one_mul]

theorem view_hermitian {V : Frame B} {M : Mat B} {d : B → ℝ}
    (h : Resolves M V d) (U : Frame B) : (view U M).IsHermitian := by
  let W := star (U : Mat B) * (V : Mat B)
  have a : view U M = W * diagR d * star W := by
    unfold Resolves at h
    unfold W view
    rw [← h, Matrix.star_mul, star_star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Mat B), onto, one_mul,
      ← Matrix.mul_assoc (V : Mat B), onto, one_mul]
  rw [a]
  simp only [Matrix.IsHermitian, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, (real_diagonal_hermitian d).eq, Matrix.mul_assoc]

def Flat (N : Mat B) : Prop := ∀ i j, N i i = N j j

theorem view_flat {U V : Frame B} {M : Mat B} {d : B → ℝ}
    (h : Resolves M V d) (hp : unbiased U V) : Flat (view U M) := by
  have a i : ((view U M) i i).im = 0 := by
    have e := congrArg Complex.im ((view_hermitian h U).apply i i)
    simp only [Complex.star_def, Complex.conj_im] at e
    linarith
  intro i j
  apply Complex.ext
  · unfold view
    rw [spectral_prob h U i,spectral_prob h U j]
    apply sum_congr rfl
    intro k _
    rw [hp i k,hp j k]
  · rw [a,a]

theorem view_square_flat {U V : Frame B} {M : Mat B} {d : B → ℝ}
    (h : Resolves M V d) (hp : unbiased U V) : Flat (view U M * view U M) := by
  rw [← view_mul]
  have a : Resolves (M * M) V (fun i => d i * d i) := by
    show view V (M * M) = _
    rw [view_mul, show view V M = _ from h]
    ext i j : 1
    by_cases e : i = j
    · simp [diagR,e,mul_diagonal]
    · simp [diagR,e,diagonal_apply,mul_diagonal]
  exact view_flat a hp

theorem three_edges {N : Mat B} (h : Flat N) (hs : Flat (N*N)) (i j : B)
    (hij : i ≠ j) : N i j * N j i = N 0 1 * N 1 0 := by
  have a := hs 0 1
  have b := hs 1 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three,h 1 0,h 2 0] at a b
  have e1 : N 0 2 * N 2 0 = N 0 1 * N 1 0 := by linear_combination -b
  have e2 : N 1 2 * N 2 1 = N 0 1 * N 1 0 := by linear_combination -a-b
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim (hij rfl)
    | exact e1
    | exact e2
    | exact rfl
    | rw [mul_comm]; first | exact e1 | exact e2 | exact rfl

theorem all_edges {N : Mat B} (hh : N.IsHermitian) (h : Flat N) (hs : Flat (N*N))
    (hn : ∀ c : ℂ, N ≠ c • (1 : Mat B)) (i j : B) (hij : i ≠ j) : N i j ≠ 0 := by
  intro he
  have a := three_edges h hs i j hij
  rw [he,zero_mul] at a
  apply hn (N 0 0)
  ext k l : 1
  rw [smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases v : k = l
  · rw [v, if_pos rfl, mul_one, h l 0]
  · rw [if_neg v,mul_zero]
    have b := (three_edges h hs k l v).trans a.symm
    rcases mul_eq_zero.mp b with hv|hv
    · exact hv
    · have q := hh.apply k l
      simpa only [hv,star_zero] using q.symm

end CQC.Cover.Physical
