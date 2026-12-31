import Angle
import Mathlib.Data.Real.Sqrt

/-! Contraction through a sequence of matching layers. A layer is a
Hilbert sum of its orthogonal increments, with idle coordinates retained.
The proof pays the sum of the covariance errors in squared units. -/

noncomputable section
open scoped InnerProductSpace

namespace YangMills.Angle
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If material is reserved in both squared inputs, the unused part
survives in each squared output. -/
theorem reserve (x y u v w a t s e r q : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hs : 0 < s) (scale : s^2=1-t^2)
    (hr : 0 ≤ r) (cost : 2*e ≤ s^2*(r-q))
    (xu : u^2+r ≤ x^2) (yv : v^2+r ≤ y^2)
    (next : s*w=x+t*y) (step : (1-t^2)*a^2 ≤ (u+t*v)^2+2*e) :
    a^2+q ≤ w^2 := by
  have ux : u ≤ x := (sq_le_sq₀ hu hx).mp (by linarith only [hr,xu])
  have vy : v ≤ y := (sq_le_sq₀ hv hy).mp (by linarith only [hr,yv])
  have xy := mul_le_mul ux vy hv hx
  have h : (u+t*v)^2+r ≤ (x+t*y)^2 := by
    linarith only [xu,mul_le_mul_of_nonneg_left xy ht,
      mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right hr) yv) (sq_nonneg t)]
  have low : s^2*r ≤ r := by
    rw [scale]
    linarith only [mul_nonneg (sq_nonneg t) hr]
  rw [← scale] at step
  have hi : s^2*w^2 = (x+t*y)^2 := by rw [← mul_pow,next]
  apply le_of_mul_le_mul_left _ (pow_pos hs 2)
  linarith only [h,low,hi,step,cost]

/-- A crossing with measured boundary amplitudes. The sum of a matching
of crossings satisfies the same hypotheses using the largest coefficient
and the sum of the exceptional costs, by Cauchy--Schwarz. -/
structure Cell (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v a d t e : ℝ) : Prop where
  pos : 0 ≤ t
  budget : 0 ≤ e
  projections : ∃ z x y : H, ⟪x,z⟫_ℝ = ‖x‖^2 ∧ ⟪y,z⟫_ℝ = ‖y‖^2 ∧
    ⟪x,y⟫_ℝ ≤ t*‖x‖*‖y‖+e ∧ u=‖z-y‖ ∧ v=‖z-x‖ ∧ a=‖x‖ ∧ d=‖y‖

theorem Cell.bounds {u v a d t e : ℝ} (cell : Cell H u v a d t e) :
    (1-t^2)*a^2 ≤ (u+t*v)^2+2*e ∧ (1-t^2)*d^2 ≤ (v+t*u)^2+2*e := by
  obtain ⟨z,x,y,hx,hy,hb,hu,hv,ha,hd⟩ := cell.projections
  rw [hu,hv,ha,hd]
  exact Angle.projections z x y t e cell.budget hx hy hb

/-- C and S are the two entries of a product of hyperbolic rotations.
R is the remaining budget before each crossing. -/
structure Strip (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (u v t s C S e R : ℕ → ℝ) : Prop where
  cell : ∀ i < n, Cell H (u i) (v i) (u (i+1)) (v (i+1)) (t i) (e i)
  positive : ∀ i < n, 0 < s i
  unit : ∀ i < n, (s i)^2 = 1-(t i)^2
  price : ∀ i < n, 2*e i ≤ (s i)^2*(R i-R (i+1))
  budget : ∀ i ≤ n, 0 ≤ R i
  up : ∀ i ≤ n, 0 ≤ u i
  vp : ∀ i ≤ n, 0 ≤ v i
  init : v 0 = 0
  cp : ∀ i ≤ n, 0 ≤ C i
  sp : ∀ i ≤ n, 0 ≤ S i
  c0 : C 0 = 1
  s0 : S 0 = 0
  cstep : ∀ i < n, s i*C (i+1) = C i+t i*S i
  sstep : ∀ i < n, s i*S (i+1) = S i+t i*C i

namespace Strip
variable {n : ℕ} {u v t s C S e R : ℕ → ℝ}
variable (D : Strip H n u v t s C S e R)
include D

theorem identity (i : ℕ) (hi : i ≤ n) : (C i)^2-(S i)^2=1 := by
  induction i with
  | zero => rw [D.c0,D.s0]; norm_num
  | succ j ih =>
    have hj : j<n := by omega
    apply mul_left_cancel₀ (ne_of_gt (pow_pos (D.positive j hj) 2))
    rw [mul_sub,← mul_pow,← mul_pow,D.cstep j hj,D.sstep j hj,mul_one,D.unit j hj]
    linear_combination (1-(t j)^2)*(ih (by omega))

theorem major (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (init1 : (u 0)^2+R 0 ≤ A^2) (init2 : R 0 ≤ B^2)
    (i : ℕ) (hi : i ≤ n) :
    (u i)^2+R i ≤ (C i*A+S i*B)^2 ∧ (v i)^2+R i ≤ (S i*A+C i*B)^2 := by
  induction i with
  | zero =>
    simpa [D.c0,D.s0,D.init] using And.intro init1 init2
  | succ j ih =>
    have hj : j<n := by omega
    obtain ⟨hu,hv⟩ := ih hj.le
    have cp := D.cp j hj.le
    have sp := D.sp j hj.le
    have xp : 0 ≤ C j*A+S j*B := by positivity
    have yp : 0 ≤ S j*A+C j*B := by positivity
    have L := D.cell j hj
    have bp := D.budget j hj.le
    constructor
    · refine reserve _ _ _ _ _ _ _ _ _ _ _ xp yp (D.up j hj.le) (D.vp j hj.le)
        L.pos (D.positive j hj) (D.unit j hj) bp (D.price j hj) hu hv ?_ L.bounds.1
      rw [mul_add,← mul_assoc,← mul_assoc,D.cstep j hj,D.sstep j hj]
      ring
    · refine reserve _ _ _ _ _ _ _ _ _ _ _ yp xp (D.vp j hj.le) (D.up j hj.le)
        L.pos (D.positive j hj) (D.unit j hj) bp (D.price j hj) hv hu ?_ L.bounds.2
      rw [mul_add,← mul_assoc,← mul_assoc,D.cstep j hj,D.sstep j hj]
      ring

theorem ordered :
    v n ≤ S n*u 0+(S n+C n)*Real.sqrt (R 0) := by
  have br := D.budget 0 (Nat.zero_le n)
  have up := D.up 0 (Nat.zero_le n)
  have bp := Real.sqrt_nonneg (R 0)
  have zz := Real.sq_sqrt br
  have start : (u 0)^2+R 0 ≤ (u 0+Real.sqrt (R 0))^2 := by
    linarith only [zz,mul_nonneg up bp]
  have h := (D.major _ _ (add_nonneg up bp) bp start zz.ge n le_rfl).2
  have sp := D.sp n le_rfl
  have cp := D.cp n le_rfl
  apply (sq_le_sq₀ (D.vp n le_rfl) (by positivity)).mp
  linarith only [h,D.budget n le_rfl]

theorem regression (p : ℝ) (hp : p < 1) (margin : 0 < p-(1-p)*(S n)^2) :
    (p-(1-p)*(S n)^2)*((v n)^2-p*((u 0)^2+(v n)^2)) ≤
            p*(1-p)*(S n+C n)^2*R 0 := by
  have h := excess _ _ _ _ _ (D.vp n le_rfl) hp margin D.ordered
  rw [mul_pow (S n+C n),Real.sq_sqrt (D.budget 0 (Nat.zero_le n))] at h
  linarith only [h]
end Strip
end YangMills.Angle
#print axioms YangMills.Angle.reserve
#print axioms YangMills.Angle.Cell.bounds
#print axioms YangMills.Angle.Strip.identity
#print axioms YangMills.Angle.Strip.major
#print axioms YangMills.Angle.Strip.ordered
#print axioms YangMills.Angle.Strip.regression

