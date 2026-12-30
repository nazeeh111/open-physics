import CQC.OrbitEndpoint

/-! Finite qubit measurements in real coordinates. The outcome weights
are the probabilities at the maximally mixed state. Two projections of
each Bloch vector suffice for a directional derivative. -/
noncomputable section
namespace CQC.Orbit
open Finset
set_option maxHeartbeats 2000000

variable {ι : Type*} [Fintype ι]

def avg (w f : ι → ℝ) := ∑ i, w i * f i

structure View (w c s : ι → ℝ) (d : ℝ) : Prop where
  positive : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  zeroC : avg w c = 0
  zeroS : avg w s = 0
  norm : ∀ i, c i ^ 2 + s i ^ 2 ≤ 1
  moment : ∀ a b : ℝ, avg w (fun i => (a*c i+b*s i)^2) ≤ d*(a^2+b^2)

variable {w c s : ι → ℝ} {d : ℝ}

def first (w c f : ι → ℝ) := avg w (fun i => c i * f i)
def cost (w f : ι → ℝ) := avg w (fun i => f i ^ 2)
def shifted (w c f : ι → ℝ) := avg w (fun i => (1+c i)*f i ^ 2)

theorem avg_mono (hw : ∀ i, 0 ≤ w i) {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem View.axes (m : View w c s d) :
    cost w c ≤ d ∧ cost w s ≤ d := by
  constructor
  · simpa [cost] using m.moment 1 0
  · simpa [cost] using m.moment 0 1

theorem View.isotropic (m : View w c s d) (hd : 0 < d) (f : ι → ℝ) :
    first w c f ^ 2 + first w s f ^ 2 ≤ d * cost w f := by
  let a := first w c f
  let b := first w s f
  have u : 2*d*(a*first w c f+b*first w s f) ≤
      d^2 * cost w f + avg w (fun i => (a*c i+b*s i)^2) := by
    unfold first cost avg
    rw [mul_add]
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [mul_nonneg (m.positive i) (sq_nonneg (d*f i-(a*c i+b*s i)))]
  change a^2+b^2 ≤ d * cost w f
  change 2*d*(a*a+b*b) ≤ _ at u
  apply le_of_mul_le_mul_left _ hd
  linarith only [u,m.moment a b]

def pad (t d : ℝ) := (1-t)^2 + d*(4*t-t^2/2)

theorem View.average_quadratic (m : View w c s d) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    avg w (fun i => quadratic t (c i) (s i)) ≤ pad t d := by
  have ident : avg w (fun i => quadratic t (c i) (s i)) =
      (1-t)^2 * (∑ i, w i) + (t^2-1)*avg w c +
      (2*t+t^2/4)*cost w c + (2*t-3*t^2/4)*cost w s := by
    unfold quadratic cost avg
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [ident,m.total,m.zeroC,pad]
  obtain ⟨h,k⟩ := coefficients ht hu
  linarith only [mul_le_mul_of_nonneg_left m.axes.1 h, mul_le_mul_of_nonneg_left m.axes.2 k]

theorem View.endpoint (m : View w c s d) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    {f : ι → ℝ} (hf : avg w f = 0) (b : ℝ) :
    first w c f ^ 2 + 2*b*first w s f - b^2*pad t d ≤ shifted w c f := by
  let x := first w c f
  let g (i : ι) := 2*x*((1+c i)*f i) + 2*b*(s i*f i) - x^2*(1+c i) -
    2*b*x*s i - b^2*quadratic t (c i) (s i)
  have h : avg w g ≤ shifted w c f :=
    avg_mono m.positive fun i => weighted_effect (m.norm i) t b (f i) x
  have ident : avg w g =
      2*x*(avg w f+first w c f) + 2*b*first w s f - x^2*((∑ i, w i)+avg w c) -
       2*b*x*avg w s - b^2*avg w (fun i => quadratic t (c i) (s i)) := by
    unfold first avg
    simp only [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [g]
    ring
  rw [ident,hf,m.total,m.zeroC,m.zeroS] at h
  dsimp [x] at h
  linarith only [h,mul_le_mul_of_nonneg_left (m.average_quadratic ht hu) (sq_nonneg b)]

end CQC.Orbit
#print axioms CQC.Orbit.avg_mono
#print axioms CQC.Orbit.View.axes
#print axioms CQC.Orbit.View.isotropic
#print axioms CQC.Orbit.View.average_quadratic
#print axioms CQC.Orbit.View.endpoint
