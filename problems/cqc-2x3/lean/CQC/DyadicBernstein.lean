import CQC.DyadicEliminate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Quadratic Bernstein weights on [-1,1] in each of two variables.
Every scalar and every matrix entry uses the same nine weights. -/
noncomputable section
namespace CQC.Cover.Bernstein
open Finset CQC.Cover.Elimination CQC.Cover.Grid

def weight (x : ℝ) : Fin 3 → ℝ :=
  ![(1-x)^2/4,(1-x^2)/2,(1+x)^2/4]

def node : Fin 3 → ℝ := ![-1,0,1]
def second : Fin 3 → ℝ := ![1,-1,1]

def mix (x y : ℝ) (f : Fin 3 → Fin 3 → ℝ) :=
  ∑ i, ∑ j, weight x i * weight y j * f i j

theorem weights_nonneg {x : ℝ} (hx : |x| ≤ 1) (i : Fin 3) : 0 ≤ weight x i := by
  have hh : x^2 ≤ 1 := by
    have he := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rwa [sq_abs,one_pow] at he
  fin_cases i <;> simp [weight] <;> nlinarith only [hh,sq_nonneg (1-x),sq_nonneg (1+x)]

theorem partition (x : ℝ) : ∑ i, weight x i = 1 := by
  simp [Fin.sum_univ_three,weight]
  ring

theorem moments (x : ℝ) :
    (∑ i, weight x i*node i) = x ∧ (∑ i, weight x i*second i) = x^2 := by
  constructor <;> simp [Fin.sum_univ_three,weight,node,second] <;> ring

theorem mix_nonneg {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    {f : Fin 3 → Fin 3 → ℝ} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ mix x y f :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (weights_nonneg hx i) (weights_nonneg hy j)) (h i j)

theorem mix_const (x y a : ℝ) : mix x y (fun _ _ => a) = a := by
  simp only [mix,← sum_mul,← mul_sum,partition,mul_one,one_mul]

theorem mix_add (x y : ℝ) (f g : Fin 3 → Fin 3 → ℝ) :
    mix x y (fun i j => f i j+g i j) = mix x y f + mix x y g := by
  simp only [mix,mul_add,sum_add_distrib]

theorem separable (x y a : ℝ) (f g : Fin 3 → ℝ) :
    mix x y (fun i j => a*f i*g j) = a*(∑ i, weight x i*f i)*(∑ j, weight y j*g j) := by
  have he : a*(∑ i, weight x i*f i) = ∑ i, a*(weight x i*f i) := by rw [mul_sum]
  rw [mix,he,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem mixture (x y a b c d e f : ℝ) :
    mix x y (fun i j => a+b*node i+c*node j+d*second i+e*node i*node j+f*second j) =
      a+b*x+c*y+d*x^2+e*x*y+f*y^2 := by
  have hl (z : ℝ) (g : Fin 3 → ℝ) :
      mix x y (fun i _ => z*g i) = z*(∑ i, weight x i*g i) := by
    simpa only [mul_one,partition] using separable x y z g (fun _ => 1)
  have hr (z : ℝ) (g : Fin 3 → ℝ) :
      mix x y (fun _ j => z*g j) = z*(∑ j, weight y j*g j) := by
    simpa only [mul_one,partition] using separable x y z (fun _ => 1) g
  simp only [mix_add,mix_const,hl,hr,separable,(moments x).1,(moments x).2,
    (moments y).1,(moments y).2]

theorem distribute {ι : Type} [Fintype ι] (x y : ℝ) (f : ι → Fin 3 → Fin 3 → ℝ) :
    (∑ k, mix x y (f k)) = mix x y (fun i j => ∑ k, f k i j) := by
  simp only [mix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem mix_mul (x y z : ℝ) (f : Fin 3 → Fin 3 → ℝ) :
    mix x y f*z = mix x y (fun i j => f i j*z) := by
  simp only [mix,sum_mul,mul_assoc]

theorem quadratic_mix {ι : Type} [Fintype ι] (x y : ℝ) (A : Form ι)
    (B : Fin 3 → Fin 3 → Form ι)
    (h : ∀ i j, A i j = mix x y (fun k l => B k l i j)) (v : ι → ℝ) :
    CQC.Rotation.quadratic A v = mix x y (fun k l => CQC.Rotation.quadratic (B k l) v) := by
  simp only [CQC.Rotation.quadratic,h,mix_mul,distribute]

theorem certify {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (A : Form ι) (B : Fin 3 → Fin 3 → Form ι)
    (M : Fin 3 → Fin 3 → Enclosure ι) (p : Fin 3 → Fin 3 → List (Pivot ι))
    (h : ∀ i j, A i j = mix x y (fun k l => B k l i j))
    (hs : ∀ k l, Elimination.Symmetric (B k l)) (hc : ∀ k l, Covers (M k l) (B k l))
    (ho : ∀ k l, indices (p k l) = univ)
    (ht : ∀ k l, check (M k l) (p k l) = true) (v : ι → ℝ) :
    0 ≤ CQC.Rotation.quadratic A v := by
  rw [quadratic_mix x y A B h]
  exact mix_nonneg hx hy fun k l => all_entries _ (hs k l) (hc k l) (ho k l) (ht k l) v

end CQC.Cover.Bernstein
