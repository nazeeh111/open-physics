import CQC.OrbitFrame

/-! A score has mean zero in the output law. In the law at the
origin it may have a different mean. Recenter it before invoking
either endpoint estimate. -/
noncomputable section
namespace CQC.Orbit
open Finset
set_option maxHeartbeats 2200000

variable {ι : Type*} [Fintype ι] {w c s : ι → ℝ} {d r : ℝ}

def signal (c s : ι → ℝ) (a b : ℝ) (i : ι) := c i*a+s i*b

def fisher (w c s : ι → ℝ) (r a b : ℝ) : ℝ :=
  avg w (fun i => signal c s a b i ^ 2 / (1+r*c i))

def variance (w c f : ι → ℝ) (r : ℝ) : ℝ :=
  (1-r)*cost w f+r*shifted w c f-r^2*first w c f ^ 2

theorem View.denominator (m : View w c s d) (hr : 0 ≤ r) (hs : r < 1) (i : ι) :
    0 < 1+r*c i := by
  have h : -1 ≤ c i := by nlinarith only [m.norm i,sq_nonneg (s i),sq_nonneg (c i+1)]
  linarith only [hs,mul_le_mul_of_nonneg_left h hr]

theorem View.recenter (m : View w c s d) (g : ι → ℝ) :
    avg w (fun i => g i - avg w g) = 0 := by
  simp only [avg, mul_sub, sum_sub_distrib, ← sum_mul, m.total, one_mul,sub_self]

theorem View.score_mean (m : View w c s d) {a b u : ℝ} {f : ι → ℝ}
    (hf : avg w f = 0) (h : ∀ i, (1+r*c i)*(f i+u) = signal c s a b i) :
    u + r*first w c f = 0 := by
  have e : avg w f + u*(∑ i, w i) + r*first w c f + r*u*avg w c =
      a*avg w c + b*avg w s := by
    unfold first avg
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have k := congrArg (fun x : ℝ => w i*x) (h i)
    dsimp only [signal] at k
    linarith only [k]
  rw [hf,m.total,m.zeroC,m.zeroS] at e
  linarith only [e]

theorem View.represent (m : View w c s d) (hr : 0 ≤ r) (hs : r < 1) (a b : ℝ) :
    ∃ f : ι → ℝ, avg w f = 0 ∧
      fisher w c s r a b = a*first w c f + b*first w s f ∧
      fisher w c s r a b = variance w c f r := by
  let g (i : ι) := signal c s a b i/(1+r*c i)
  let u := avg w g
  let f (i : ι) := g i - u
  have hf : avg w f = 0 := m.recenter g
  have h (i : ι) : (1+r*c i)*(f i+u) = signal c s a b i := by
    dsimp only [f,g]
    rw [sub_add_cancel, ← mul_div_assoc, mul_comm (1+r*c i), mul_div_cancel_right₀ _ (m.denominator hr hs i).ne']
  have hu := m.score_mean hf h
  have k : fisher w c s r a b = a*first w c f + b*first w s f + a*u*avg w c + b*u*avg w s := by
    unfold fisher first avg
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sq, mul_div_assoc (signal c s a b i)]
    change w i * (signal c s a b i*g i) = _
    rw [show g i = f i+u from (sub_add_cancel _ _).symm, signal]
    ring
  rw [m.zeroC,m.zeroS,mul_zero,mul_zero,add_zero,add_zero] at k
  refine ⟨f,hf,k,?_⟩
  rw [k,variance]
  have e : a*first w c f + b*first w s f =
      (1-r)*cost w f+r*shifted w c f+u*avg w f+r*u*first w c f := by
    unfold first cost shifted avg
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have y := congrArg (fun v : ℝ => w i*f i*v) (h i)
    dsimp only [signal] at y
    linarith only [y]
  rw [e,hf,show u = -(r*first w c f) by linarith only [hu]]
  ring

theorem dual_pair {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (u*x^2+y^2/v)*(a^2/u+v*b^2) := by
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  rw [show u*v*((u*x^2+y^2/v)*(a^2/u+v*b^2)) =
    u*v*(a*x+b*y)^2+(u*v*x*b-a*y)^2 from by field_simp; ring]
  exact le_add_of_nonneg_right (sq_nonneg _)

end CQC.Orbit
#print axioms CQC.Orbit.View.denominator
#print axioms CQC.Orbit.View.recenter
#print axioms CQC.Orbit.View.score_mean
#print axioms CQC.Orbit.View.represent
#print axioms CQC.Orbit.dual_pair
