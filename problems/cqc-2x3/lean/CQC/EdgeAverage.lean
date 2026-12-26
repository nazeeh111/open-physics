import CQC.EdgeMoment

/-! Averages along affine lines in squared Bloch coordinates. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

def arg (s t : ℝ) (θ : UnitParam) := s + θ.val*t
def term (n : ℕ) (s t a b : ℝ) (θ : UnitParam) :=
  moment 0 n (arg s t θ) * (arg a b θ)^n
def av (n : ℕ) (s t a b : ℝ) := ∫ θ, term n s t a b θ ∂law

theorem arg_bound (a b : ℝ) (θ : UnitParam) : |arg a b θ| ≤ |a|+|b| := by
  unfold arg
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg θ.property.1]
  exact mul_le_of_le_one_left (abs_nonneg b) θ.property.2

theorem arg_up {s t : ℝ} (ht : 0 ≤ t) (θ : UnitParam) : arg s t θ ≤ s+t :=
  add_le_add le_rfl (mul_le_of_le_one_left ht θ.property.2)

theorem arg_down {s t : ℝ} (ht : 0 ≤ t) (θ : UnitParam) : s ≤ arg s t θ :=
  le_add_of_nonneg_right (mul_nonneg θ.property.1 ht)

theorem arg_cont (a b : ℝ) : Continuous (arg a b) := by unfold arg;fun_prop

theorem term_cont (n : ℕ) {s t : ℝ} (h : |s|+|t| < 1) (a b : ℝ) :
    Continuous (term n s t a b) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  have hr := (le_abs_self _).trans (arg_bound s t θ)
  exact ((moment_cont 0 n (hr.trans_lt h)).comp (f := arg s t)
    (arg_cont s t).continuousAt).mul ((arg_cont a b).continuousAt.pow n)

theorem term_int (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t < 1) (a b : ℝ) :
    Integrable (term n s t a b) law :=
  compact_int (term_cont n (by rwa [abs_of_nonneg hs,abs_of_nonneg ht]) a b)

theorem term_bound (n : ℕ) {s t r : ℝ} (hs : |s|+|t| ≤ r) (hr : 0 ≤ r) (hr' : r < 1)
    (a b : ℝ) (θ : UnitParam) :
    ‖term n s t a b θ‖ ≤ (1/(((0+2*n : ℕ) : ℝ)+1))/(1-r)^(n+1) * (|a|+|b|)^n := by
  have hj := ((le_abs_self _).trans (arg_bound s t θ)).trans hs
  have hp : 0 ≤ moment 0 n (arg s t θ) :=
    integral_nonneg (value_nonneg 0 n (hj.trans_lt hr'))
  rw [term,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,abs_pow]
  exact mul_le_mul (moment_upper 0 n hj hr hr') (pow_le_pow_left₀ (abs_nonneg _)
    (arg_bound a b θ) n) (by positivity) (by have := sub_pos.mpr hr';positivity)

variable {S T : ℝ → ℝ} {a b x : ℝ}

theorem term_deriv (n : ℕ) (hs : HasDerivAt S a x) (ht : HasDerivAt T b x)
    (h : |S x|+|T x| < 1) (θ : UnitParam) :
    HasDerivAt (fun t => term n (S t) (T t) a b θ) (((n:ℝ)+1)*term (n+1) (S x) (T x) a b θ) x := by
  have he : HasDerivAt (fun t => arg (S t) (T t) θ) (arg a b θ) x :=
    hs.add (ht.const_mul _)
  have hj := ((le_abs_self _).trans (arg_bound (S x) (T x) θ)).trans_lt h
  apply (((moment_deriv 0 n hj).comp x he).mul_const ((arg a b θ)^n)).congr_deriv
  rw [term,pow_succ]
  ring

theorem av_deriv (n : ℕ) (hs : ∀ t, HasDerivAt S a t) (ht : ∀ t, HasDerivAt T b t)
    (h : |S x|+|T x| < 1) : HasDerivAt (fun t => av n (S t) (T t) a b)
      (((n:ℝ)+1)*av (n+1) (S x) (T x) a b) x := by
  obtain ⟨r,hr,hr'⟩ := exists_between h
  have hr0 : 0 ≤ r := le_trans (by positivity) hr.le
  let d := ((n:ℝ)+1)*((1/(((0+2*(n+1) : ℕ):ℝ)+1))/(1-r)^((n+1)+1) * (|a|+|b|)^(n+1))
  have hc : ContinuousAt (fun t => |S t|+|T t|) x :=
    (hs x).continuousAt.abs.add (ht x).continuousAt.abs
  unfold av
  rw [← integral_const_mul]
  apply average_deriv (b := d) (F := fun y => term n (S y) (T y) a b)
    (G := fun y q => ((n:ℝ)+1)*term (n+1) (S y) (T y) a b q)
  filter_upwards [hc.eventually_lt continuousAt_const hr] with y hy
  have he := hy.trans hr'
  refine ⟨term_cont n he a b,continuous_const.mul (term_cont (n+1) he a b),
    fun q => ⟨?_,term_deriv n (hs y) (ht y) he q⟩⟩
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left (term_bound _ hy.le hr0 hr' a b q) (by positivity)

end CQC.Cover.Edge
