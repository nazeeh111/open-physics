import CQC.OrbitFisher
import CQC.PlaneHessian

/-! Rotating the two projected coordinates at a point on a line. A
diameter is treated separately to include the maximally mixed state. -/
noncomputable section
namespace CQC.Orbit
open Finset CQC.MomentLift CQC.Hidden
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι] {w c s : ι → ℝ} {d r x z : ℝ}

def mix (c s : ι → ℝ) (a b : ℝ) (i : ι) := a*c i+b*s i

theorem View.balance (m : View w c s d) (a b : ℝ) : avg w (mix c s a b) = 0 := by
  calc
    _ = a*avg w c + b*avg w s := by
      unfold avg
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold mix
      ring
    _ = 0 := by rw [m.zeroC,m.zeroS];ring

theorem View.turn (m : View w c s d) {a b : ℝ} (h : a^2+b^2 = 1) :
    View w (mix c s a b) (mix c s b (-a)) d := by
  refine ⟨m.positive,m.total,m.balance _ _,m.balance _ _,?_,?_⟩
  · intro i
    rw [show mix c s a b i ^ 2 + mix c s b (-a) i ^ 2 =
      (a^2+b^2)*(c i^2+s i^2) from by unfold mix;ring,h,one_mul]
    exact m.norm i
  intro u v
  have e : (fun i => (u * mix c s a b i+v * mix c s b (-a) i)^2) =
      (fun i => ((u*a+v*b)*c i+(u*b-v*a)*s i)^2) := by
    funext i
    unfold mix
    ring
  rw [e]
  have p := m.moment (u*a+v*b) (u*b-v*a)
  rwa [show (u*a+v*b)^2+(u*b-v*a)^2=(a^2+b^2)*(u^2+v^2) by ring,h,one_mul] at p

def along (w c s : ι → ℝ) (x z : ℝ) :=
  avg w (fun i => c i ^ 2 / (1+x*c i+z*s i))

def curve (x z : ℝ) :=
  if z = 0 then 1/(1-x^2) else f (x^2+z^2)+2*x^2*fp (x^2+z^2)

theorem View.line_bound (m : View w c s d) (hd : 0 ≤ d) (he : d ≤ 1)
    (h : x^2+z^2 < 1) :
    (1+d)*along w c s x z ≤ 2*d*curve x z := by
  by_cases hz : z = 0
  · subst z
    have hx : |x| < 1 := by rw [abs_lt]; constructor <;> nlinarith
    rcases le_total 0 x with h0|h0
    · simpa [along,curve,entropyMetric,fisher,signal] using
        m.fisher_bound hd he h0 (by exact lt_of_le_of_lt (le_abs_self x) hx) 1 0
    have t := m.turn (a := -1) (b := 0) (by norm_num)
    have b := t.fisher_bound hd he (neg_nonneg.mpr h0) ((neg_le_abs x).trans_lt hx) (-1) 0
    simpa [along,curve,entropyMetric,fisher,signal,mix] using b
  have v : 0 < x^2+z^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
  let r := Real.sqrt (x^2+z^2)
  have hr : 0 < r := Real.sqrt_pos.mpr v
  have e : r^2 = x^2+z^2 := Real.sq_sqrt v.le
  have hr1 : r < 1 := by nlinarith only [e,h,hr]
  have u : (x/r)^2+(z/r)^2 = 1 := by rw [div_pow,div_pow,←add_div,e,div_self v.ne']
  have t := (m.turn u).fisher_bound hd he hr.le hr1 (x/r) (z/r)
  have ec : entropyMetric r (x/r) (z/r) = curve x z := by
    rw [entropyMetric,curve,if_neg hz]
    have p := Cover.Plane.radial_identity v h
    have hs : 0 < 1-r^2 := by linarith only [e,h]
    change 2*(x^2+z^2)*fp (x^2+z^2) = _ at p
    rw [show f (x^2+z^2) = H r from rfl, ← e] at p
    rw [show f (x^2+z^2) = H r from rfl, ← e]
    rw [div_pow,div_pow,show z^2 = r^2-x^2 by linarith only [e]]
    apply mul_left_cancel₀ (sq_pos_of_pos hr).ne'
    rw [show r^2*(x^2/r^2/(1-r^2)+H r*((r^2-x^2)/r^2)) =
      x^2*(1/(1-r^2))+H r*(r^2-x^2) by field_simp;ring]
    have v₁ := congrArg (fun u : ℝ => x^2*u) p
    dsimp only at v₁
    linarith only [v₁]
  rw [ec] at t
  refine le_trans (le_of_eq ?_) t
  congr 1
  unfold along fisher
  congr 1
  funext i
  have ha : signal (mix c s (x/r) (z/r)) (mix c s (z/r) (-(x/r))) (x/r) (z/r) i =
      c i * ((x/r)^2+(z/r)^2) := by unfold signal mix; ring
  rw [ha,u,mul_one]
  congr 1
  unfold mix
  field_simp
  ring

end CQC.Orbit
#print axioms CQC.Orbit.View.balance
#print axioms CQC.Orbit.View.turn
#print axioms CQC.Orbit.View.line_bound
