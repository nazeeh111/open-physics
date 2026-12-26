import CQC.WeylSymbols
import CQC.MatrixSimpson
import Mathlib.Tactic.Module
import CQC.EdgeCap

/-! The quadratic qutrit comparison as a sum of trace words with explicit real weights. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing Letter

def piece : Fin 4 → List Letter := ![[U], [V], [U,V], [V,U]]
def weight : Fin 4 → ℝ := ![1,-1,-7/200,-7/200]

def eval (P F G : Mat B) (v : List Letter) := (v.map (triple P F G)).prod

def mix (P F G : Mat B) := ∑ i, weight i • eval P F G (piece i)

theorem mix_eq (P F G : Mat B) :
    mix P F G = F - ((7/100:ℝ)/2) • (F*G+G*F) - G := by
  rw [mix,Fin.sum_univ_succ,Fin.sum_univ_three]
  change (1:ℝ) • (F*1) + ((-1:ℝ) • (G*1) + (-7/200:ℝ) • (F*(G*1)) +
    (-7/200:ℝ) • (G*(F*1))) = _
  simp only [Matrix.mul_one]
  module

def termCost (w : Coeffs) (a b : List Letter) :=
  w.value ([T,T] ++ a ++ b)/3 + 2*w.value ([T] ++ a ++ [T] ++ b)/3

def cost (w : Coeffs) :=
  ∑ i : Fin 4, ∑ j : Fin 4, ((weight i*weight j:ℝ):ℂ) * termCost w (piece i) (piece j)

def halfCost (P M N : Mat B) :=
  (trace (P*P*(M*N))).re / 3 + 2*(trace (P*M*P*N)).re / 3

theorem termCost_eq {w : Coeffs} {P F G : Mat B} (h : w.represents P F G)
    (a b : List Letter) :
    3 * termCost w a b = 2 * ((halfCost P (eval P F G a) (eval P F G b)):ℂ) := by
  have hb := h ([T,T] ++ a ++ b)
  have hc := h ([T] ++ a ++ [T] ++ b)
  have hh : ∀ t, (t.map (triple P F G)).prod = eval P F G t := fun _ => rfl
  simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,triple,Matrix.mul_one,Matrix.mul_assoc,hh] at hb hc
  simp only [halfCost,termCost,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Matrix.mul_assoc]
  linear_combination hb/3 + (2/3:ℂ)*hc

theorem gamma_sum {n : ℕ} (P : Mat B) (k : Fin n → ℝ) (M : Fin n → Mat B) :
    gamma (P*P) P (∑ i, k i • M i) =
      ∑ i, ∑ j, (k i*k j) * halfCost P (M i) (M j) := by
  simp only [gamma,skew,CQC.Testing.expect,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    trace_sum,trace_smul,Complex.smul_re,Complex.re_sum,smul_eq_mul,
    ← sum_sub_distrib,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold halfCost
  ring

theorem cost_eq {w : Coeffs} {P F G : Mat B} (h : w.represents P F G) :
    3 * cost w = 2 * ((gamma (P*P) P (mix P F G)):ℂ) := by
  simp only [cost,mix,gamma_sum,Complex.ofReal_sum,mul_sum,Complex.ofReal_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  linear_combination ((weight i:ℂ)*(weight j:ℂ))*(termCost_eq h (piece i) (piece j))

end CQC.Cover.Weyl
end

/-! A single homogeneous real polynomial, with all trace and scale factors fixed. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing Letter

def polynomial (d : ℝ) (w : Coeffs) : ℂ :=
  w.value [T,T] * (1114/1000 * w.value [T,T,U,U] + 30*w.value [T,T,V,V] +
    (d:ℂ)*(w.value [T,T,U,V]+w.value [T,T,V,U]) +
    15/2000*w.value [U,U]*(w.value [T,T,V,V]-w.value [T,V,T,V]) - cost w)

def difference (d : ℝ) (P F G : Mat B) : ℝ :=
  1114/1000*CQC.Testing.expect (P*P) (F*F) + 30*CQC.Testing.expect (P*P) (G*G) +
    d*CQC.Testing.expect (P*P) (F*G+G*F) +
    15/1000*((trace (F*F)).re/3)*skew (P*P) P G - gamma (P*P) P (mix P F G)

variable {w : Coeffs} {P F G : Mat B}

theorem valuation (h : w.represents P F G) (t : List Letter) :
    w.value t = 2/3*((trace (t.map (triple P F G)).prod).re : ℂ) := by
  linear_combination (1/3:ℂ)*(h t)

theorem cost_scale (h : w.represents P F G) :
    cost w = 2/3*((gamma (P*P) P (mix P F G)):ℂ) := by
  linear_combination (1/3:ℂ)*(cost_eq h)

theorem polynomial_eq (h : w.represents P F G) (ht : (trace (P*P)).re = 1) (d : ℝ) :
    polynomial d w = 4/9*(difference d P F G:ℂ) := by
  simp only [polynomial,valuation h,cost_scale h,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Matrix.mul_one,triple,ht,Complex.ofReal_one,difference,skew,
    CQC.Testing.expect,Matrix.mul_add,trace_add,Complex.add_re,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    Matrix.mul_assoc]
  ring

theorem center_coeff (h : w.represents P F G)
    (hf : CQC.Testing.expect (P*P) F = 0) (hg : CQC.Testing.expect (P*P) G = 0) :
    w.value [T,T,U] = 0 ∧ w.value [T,T,V] = 0 := by
  simp only [CQC.Testing.expect,Matrix.mul_assoc] at hf hg
  simp only [valuation h,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Matrix.mul_one,triple,hf,hg,Complex.ofReal_zero,mul_zero,and_self]

def Hypotheses (w : Coeffs) : Prop :=
  w.symmetric ∧ inside (-2) (1/100) w.g ∧
    w.value [T,T,U] = 0 ∧ w.value [T,T,V] = 0

def Test (d : ℝ) := ∀ w, Hypotheses w → 0 ≤ (polynomial d w).re

theorem Test.applies {d : ℝ} (h : Test d)
    {X Y : Frame B} {a b : B → ℝ} (hp : unbiased X Y) (hh : P.IsHermitian)
    (ht : (trace (P*P)).re = 1) (hu : Resolves F X a) (hv : Resolves G Y b)
    (hf : CQC.Testing.expect (P*P) F = 0) (hg : CQC.Testing.expect (P*P) G = 0)
    (hb : ∀ i, -2 ≤ b i ∧ b i ≤ 1/100) :
    0 ≤ difference d P F G := by
  obtain ⟨r,w,hr,hs,he,_,hv'⟩ := expansion hp hh hu hv
  have hb' : inside (-2) (1/100) w.g := by rw [hv']; exact fourier_inside hr hb
  have hx := h w ⟨hs,hb',center_coeff he hf hg⟩
  rw [polynomial_eq he ht] at hx
  have e : (4/9:ℂ) = ((4/9:ℝ):ℂ) := by norm_num
  rw [e,← Complex.ofReal_mul,Complex.ofReal_re] at hx
  linarith only [hx]

end CQC.Cover.Weyl
end

/-! The 36 evaluations used in the certificate all have the same real trace polynomial. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open Letter

theorem polynomial_agrees {w v : Coeffs} (d : ℝ)
    (h : ∀ t, w.value t = v.value t) : polynomial d w = polynomial d v := by
  simp only [polynomial,cost,termCost,h]

theorem move_ok (s : Signs) (u : Index) {w : Coeffs} (h : Hypotheses w) :
    Hypotheses ((s.act w).rotate u) := by
  refine ⟨Coeffs.rotate_symmetric (s.act_symmetric h.1) u,?_,?_,?_⟩
  · exact (h.2.1.flip s.right).shift u.2
  · rw [Coeffs.rotate_value,s.act_value,h.2.2.1]
  · rw [Coeffs.rotate_value,s.act_value,h.2.2.2]

def signs (i j : Bool) : Signs :=
  ⟨if i then -1 else 1,if j then -1 else 1,by cases i <;> simp,by cases j <;> simp⟩

def orbitSum (f : Coeffs → ℂ) (w : Coeffs) :=
  ∑ i : Bool, ∑ j : Bool, ∑ u : Index, f (((signs i j).act w).rotate u)

theorem orbit_value (d : ℝ) (w : Coeffs) :
    orbitSum (polynomial d) w = 36 * polynomial d w := by
  have e (s : Signs) (u : Index) : polynomial d ((s.act w).rotate u) = polynomial d w :=
    polynomial_agrees d (fun t => (Coeffs.rotate_value _ u t).trans (s.act_value w t))
  simp only [orbitSum,e,sum_const,card_univ,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_fin,Index,B,nsmul_eq_mul]
  norm_num
  ring

theorem from_orbit (d : ℝ) (h : ∀ w, Hypotheses w → 0 ≤ (orbitSum (polynomial d) w).re) :
    Test d := by
  intro w hw
  have hx := h w hw
  rw [orbit_value] at hx
  norm_num [Complex.mul_re] at hx
  linarith only [hx]

end CQC.Cover.Weyl
end

/-! From the two polynomials to the original physical region, retaining the two hypotheses. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch

theorem Test.endpoint {d : ℝ} (h : Test d) : Bloch.endpoint d := by
  intro P F G ha
  obtain ⟨hh,ht,hf,hg,X,Y,a,b,hp,hu,hv,hb⟩ := ha
  have e := h.applies hp hh ht hu hv hf hg hb
  rw [difference,mix_eq,sub_nonneg] at e
  exact e

/-- Polynomial tests give the cap field in the all-rank reduction. -/
theorem physical_cap (h0 : Test 0) (h1 : Test (1/20)) :
    ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → 1999/2000 ≤ z →
      Application.Regional (1/500) x z :=
  (show CapTests from ⟨h1.endpoint,h0.endpoint⟩).region

end CQC.Cover.Weyl
end
