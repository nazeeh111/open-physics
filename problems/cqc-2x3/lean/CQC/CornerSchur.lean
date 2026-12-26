import CQC.JetBlock

/-! Tests for the moment blocks whose unnormalized entries are
affine in the trial parameters. Multiplication by the positive
weight and two completed squares reduce each sign to three pivots.
The final pivot is allowed to vanish. -/
namespace CQC.Cover.MomentBlock.Corner
open CQC.Rotation Finset

def small {K : Type} [CommRing K] (m : Data K) (s : K) : Three K :=
  fun i k => 45*m.h*(m.U i k+s*m.V i k) - 11*(m.j i*m.j k) -
    4*((m.l i+s*m.j i)*(m.l k+s*m.j k))

def good (a b c d e f : ℤ) : Bool :=
  let r := a*d-b*b
  let t := a*e-b*c
  let u := a*f-c*c
  decide (0 < a ∧ 0 < r ∧ t*t ≤ r*u)

def test (N : Three ℤ) :=
  good (N 0 0) (N 0 1) (N 0 2) (N 1 1) (N 1 2) (N 2 2)

def both (m : Data ℤ) :=
  decide (0 < m.h) && test (small m 1) && test (small m (-1))

noncomputable section

def Raw (m : Data ℝ) :=
  0 < m.h ∧ ∀ (s : ℝ), s^2 = 1 → ∀ (v : Triple ℝ) (a b : ℝ),
    0 ≤ quadratic m.U v + s*quadratic m.V v +
      (2*a*row m.j v + 2*b*row m.l v + m.h*Price.bottom s a b)

theorem Raw.moments {m : Data ℝ} (h : Raw m) : m.Moments := by
  intro s hs v a b
  rw [qscale,qscale,rscale,rscale]
  refine (div_nonneg (h.2 s hs v a b) h.1.le).trans_eq ?_
  have hm := h.1.ne'
  field_simp
  ring

theorem two {a b c : ℝ} (ha : 0 < a) (hb : b*b ≤ a*c) (x y : ℝ) :
    0 ≤ a*x*x+2*b*x*y+c*y*y := by
  apply nonneg_of_mul_nonneg_right _ ha
  rw [show a*(a*x*x+2*b*x*y+c*y*y) = (a*x+b*y)^2+(a*c-b*b)*y^2 by ring]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _))

theorem three {a b c d e f : ℝ} (ha : 0 < a) (hr : 0 < a*d-b*b)
    (ht : (a*e-b*c)*(a*e-b*c) ≤ (a*d-b*b)*(a*f-c*c)) (x y z : ℝ) :
    0 ≤ a*x*x+2*b*x*y+2*c*x*z+d*y*y+2*e*y*z+f*z*z := by
  apply nonneg_of_mul_nonneg_right _ ha
  refine le_trans (add_nonneg (sq_nonneg (a*x+b*y+c*z)) (two hr ht y z)) ?_
  exact le_of_eq (by ring)

theorem symmetric {m : Data ℤ} (hu : ∀ i k, m.U i k = m.U k i)
    (hv : ∀ i k, m.V i k = m.V k i) (s : ℤ) (i k : Fin 3) :
    small m s i k = small m s k i := by
  rw [small,small,hu i k,hv i k,mul_comm (m.j i) (m.j k),
    mul_comm (m.l i+s*m.j i) (m.l k+s*m.j k)]

theorem matrix_ok {N : Three ℤ} (hn : ∀ i k, N i k = N k i) (h : test N = true)
    (v : Triple ℝ) : 0 ≤ quadratic (fun i k => (N i k : ℝ)) v := by
  simp only [test,good,decide_eq_true_eq] at h
  have hex := three (a := N 0 0) (b := N 0 1) (c := N 0 2)
    (d := N 1 1) (e := N 1 2) (f := N 2 2)
    (by exact_mod_cast h.1) (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2)
    (v 0) (v 1) (v 2)
  refine hex.trans_eq ?_
  simp only [quadratic,Fin.sum_univ_three,hn 1 0,hn 2 0,hn 2 1]
  ring

theorem value_small (m : Data ℝ) (s : ℝ) (v : Triple ℝ) :
    quadratic (small m s) v =
      45*m.h*(quadratic m.U v + s*quadratic m.V v) -
       11*(row m.j v)^2 - 4*(row m.l v+s*row m.j v)^2 := by
  simp only [small,quadratic,row,Fin.sum_univ_three]
  ring

theorem squares (h j l a b s : ℝ) (hs : s^2 = 1) :
    45*h*(2*a*j+2*b*l+h*Price.bottom s a b) + 11*j^2+4*(l+s*j)^2 =
      (45*h*(a-s*b)+11*j)^2/11+(45*h*b+4*(l+s*j))^2/4 := by
  have e : (s-1)*(s+1) = 0 := by linarith only [hs]
  have k : s = 1 ∨ s = -1 := by
    rcases mul_eq_zero.mp e with q|q
    · exact Or.inl (sub_eq_zero.mp q)
    exact Or.inr (eq_neg_of_add_eq_zero_left q)
  rcases k with rfl|rfl <;> unfold Price.bottom <;> ring

theorem raw_of_signs {m : Data ℝ} (hh : 0 < m.h)
    (h : ∀ s : ℝ, s^2 = 1 → ∀ v, 0 ≤ quadratic (small m s) v) : Raw m := by
  refine ⟨hh,?_⟩
  intro s hs v a b
  have hi := h s hs v
  rw [value_small] at hi
  have he := squares m.h (row m.j v) (row m.l v) a b s hs
  have hn : 0 ≤ 45*m.h*(2*a*row m.j v+2*b*row m.l v+m.h*Price.bottom s a b) +
      11*(row m.j v)^2+4*(row m.l v+s*row m.j v)^2 := by
    rw [he]; positivity
  apply nonneg_of_mul_nonneg_right _ (show 0 < 45*m.h by positivity)
  linarith only [hn,hi]

end
end CQC.Cover.MomentBlock.Corner
