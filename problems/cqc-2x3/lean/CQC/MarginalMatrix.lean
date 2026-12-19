import CQC.CentralMatrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
The qutrit commutator calculation in Section 3. In the coordinate
basis the diagonal has real entries w. The other observable has
zero diagonal and may be complex. The cancellation itself only
requires that it have zero diagonal.
-/

noncomputable section
namespace CQC.MarginalMatrix
open Matrix
open scoped Matrix

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ

def det3 (w : Fin 3 → ℝ) := w 0 * w 1 * w 2

def Diag (w : Fin 3 → ℝ) : Mat := diagonal (fun i => (w i : ℂ))

def correction (w : Fin 3 → ℝ) (C : Mat) : Mat :=
  fun i j => (2/3:ℂ) * ((w j:ℂ)^2-(w i:ℂ)^2) * C i j

theorem skew (w : Fin 3 → ℝ) (C : Mat) (hc : Cᴴ = C) :
    (correction w C)ᴴ = -correction w C := by
  ext i j
  have hj : star (C j i) = C i j :=
    congrArg (fun M : Mat => M i j) hc
  simp only [conjTranspose_apply, correction, neg_apply, StarMul.star_mul, star_sub, star_pow, hj]
  norm_num [Complex.star_def]
  ring

theorem entry (a b c : ℝ) (h : a+b+c=0) (e : a^2+b^2+c^2=3) :
    2/3*(b^2-a^2)*(b-a) = a+b+2*a*b*c := by
  have u : a^2+a*b+b^2 = 3/2 := by
    linear_combination e/2 + (a+b-c)*h/2
  linear_combination (2/3*(a+b))*u - (2*a*b)*h

theorem pair (w : Fin 3 → ℝ) (h : w 0+w 1+w 2=0)
    (e : w 0^2+w 1^2+w 2^2=3) (i j : Fin 3) (hij : i ≠ j) :
    2/3*(w j^2-w i^2)*(w j-w i) = w i+w j+2*det3 w := by
  have a := entry (w 0) (w 1) (w 2) h e
  have b := entry (w 1) (w 2) (w 0) (by linarith) (by linarith)
  have c := entry (w 2) (w 0) (w 1) (by linarith) (by linarith)
  unfold det3
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change 2/3*(w 1^2-w 0^2)*(w 1-w 0) = w 0+w 1+2*(w 0*w 1*w 2)
    linear_combination a
  · change 2/3*(w 2^2-w 0^2)*(w 2-w 0) = w 0+w 2+2*(w 0*w 1*w 2)
    linear_combination c
  · change 2/3*(w 0^2-w 1^2)*(w 0-w 1) = w 1+w 0+2*(w 0*w 1*w 2)
    linear_combination a
  · exact (hij rfl).elim
  · change 2/3*(w 2^2-w 1^2)*(w 2-w 1) = w 1+w 2+2*(w 0*w 1*w 2)
    linear_combination b
  · change 2/3*(w 0^2-w 2^2)*(w 0-w 2) = w 2+w 0+2*(w 0*w 1*w 2)
    linear_combination c
  · change 2/3*(w 1^2-w 2^2)*(w 1-w 2) = w 2+w 1+2*(w 0*w 1*w 2)
    linear_combination b
  · exact (hij rfl).elim

/-- The exact off-diagonal commutator that cancels the mixed quadratic pairing. -/
theorem cancel (w : Fin 3 → ℝ) (C : Mat) (hc : ∀ i, C i i = 0)
    (h : w 0+w 1+w 2=0) (e : w 0^2+w 1^2+w 2^2=3) :
    correction w C * Diag w - Diag w * correction w C =
      Diag w * C + C * Diag w + ((2:ℂ) * (det3 w:ℂ)) • C := by
  ext i j
  simp only [Diag, sub_apply, mul_diagonal, diagonal_mul, add_apply,
    smul_apply, smul_eq_mul, correction]
  by_cases hij : i = j
  · subst j
    rw [hc]
    ring
  have he := congrArg (fun r : ℝ => (r:ℂ)) (pair w h e i j hij)
  push_cast at he
  linear_combination C i j * he

theorem cubic (a b c : ℝ) (h : a+b+c=0) (e : a^2+b^2+c^2=3) :
    a^3 = 3/2*a + a*b*c := by
  linear_combination a/2*e + (a/2*(a-b-c))*h

def mark (p x : ℝ) := 4*(1-x^2+p*x)
def diagMark (p x : ℝ) := 1+x^2+2*p*x

theorem marked (a b c : ℝ) (h : a+b+c=0) (e : a^2+b^2+c^2=3) :
    let r := 2/3*a*(b-c)
    let u := 2/3*b*(c-a)
    let v := 2/3*c*(a-b)
    3*(1-r^2) + v-u = 1+mark (a*b*c) a ∧
    3*(2-r^2)/2 - (v-u) = diagMark (a*b*c) a := by
  have h1 : (b-c)^2 = 6-3*a^2 := by
    linear_combination 2*e + (a-b-c)*h
  have h2 : 2/3*c*(a-b)-2/3*b*(c-a)=2*(1-a^2) := by
    linear_combination (2/3)*e + (2/3*(2*a-b-c))*h
  have h3 := cubic a b c h e
  dsimp [mark, diagMark]
  constructor
  · linear_combination h2 - (4/3*a^2)*h1 + (4*a)*h3
  · linear_combination -h2 - (2/3*a^2)*h1 + (2*a)*h3

theorem fourth (a b c : ℝ) (h : a+b+c=0) (e : a^2+b^2+c^2=3) :
    a^4+b^4+c^4=9/2 := by
  have a1 := cubic a b c h e
  have b1 := cubic b c a (by linarith) (by linarith)
  have c1 := cubic c a b (by linarith) (by linarith)
  linear_combination a*a1 + b*b1 + c*c1 + (3/2)*e + (a*b*c)*h

/-- The marker is orthogonal to the zero-sum diagonal and the constant vector. -/
theorem orthogonal (a b c : ℝ) (h : a+b+c=0) (e : a^2+b^2+c^2=3) :
    let p := a*b*c
    mark p a+mark p b+mark p c=0 ∧
    a*mark p a+b*mark p b+c*mark p c=0 ∧
    mark p a^2+mark p b^2+mark p c^2=24*(1-2*p^2) ∧
    (diagMark p a-2)^2+(diagMark p b-2)^2+(diagMark p c-2)^2=3/2+24*p^2 := by
  have w : a^3+b^3+c^3=3*a*b*c := by
    linear_combination (a^2+b^2+c^2-a*b-b*c-c*a)*h
  have f := fourth a b c h e
  dsimp [mark, diagMark]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -4*e + 4*a*b*c*h
  · linear_combination 4*h - 4*w + (4*a*b*c)*e
  · linear_combination 16*f - 32*a*b*c*w + 32*a*b*c*h + (16*(a*b*c)^2-32)*e
  · linear_combination f + 4*a*b*c*w - 4*a*b*c*h + (4*(a*b*c)^2-2)*e

/-- Weighted norms and orthogonality after removing the constant Fourier coefficient. -/
theorem weighted (a b c : ℝ) (h : a+b+c=0) (e : a^2+b^2+c^2=3) :
    (2-a^2)*a^2+(2-b^2)*b^2+(2-c^2)*c^2=3/2 ∧
    (2-a^2)*(b-c)^2+(2-b^2)*(c-a)^2+(2-c^2)*(a-b)^2=27/2 ∧
    (2-a^2)*a*(b-c)+(2-b^2)*b*(c-a)+(2-c^2)*c*(a-b)=0 := by
  have f := fourth a b c h e
  have w (x y z : ℝ) (m : x+y+z=0) (v : x^2+y^2+z^2=3) :
      (y-z)^2 = 6-3*x^2 := by
    linear_combination 2*v+(x-y-z)*m
  have p := w a b c h e
  have q := w b c a (by linarith) (by linarith)
  have r := w c a b (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 2*e-f
  · linear_combination (2-a^2)*p + (2-b^2)*q + (2-c^2)*r + 3*f - 12*e
  · linear_combination (a-b)*(b-c)*(c-a)*h

end CQC.MarginalMatrix
