import CQC.EdgeSize

/-! Directional derivatives of the quotient on an affine segment. All averages are extended across the horizontal axis. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

def High (s t : ℝ) := 49/50 ≤ s ∧ 0 ≤ t ∧ s+t < 1

variable {s t : ℝ}

theorem High.pos (p : High s t) : 0 < s := lt_of_lt_of_le (by norm_num) p.1
theorem High.small (p : High s t) : t ≤ 1/50 := by linarith only [p.1,p.2.2]
theorem High.lt (p : High s t) : s < 1 := by linarith only [p.2.1,p.2.2]
theorem High.tight (p : High s t) : |s|+|t| < 1 := by
  rw [abs_of_pos p.pos,abs_of_nonneg p.2.1]
  exact p.2.2
theorem High.pos_base (p : High s t) : 0 < base s t :=
  lt_of_lt_of_le (by norm_num) (coef_edge p.1 p.2.1 p.2.2).2
theorem High.pos_coef (p : High s t) : 0 < coef s t :=
  div_pos p.pos_base p.pos

def variation (s t X Y : ℝ) :=
  av 1 s t X Y - av 1 0 t 0 Y - c*(X*h t + s*h₁ t*Y)
def second (s t X Y : ℝ) :=
  av 2 s t X Y - av 2 0 t 0 Y - c*(X*Y*h₁ t + s*Y^2*h₂ t)
def velocity (s t X Y : ℝ) :=
  (X*base s t-s*variation s t X Y)/(base s t)^2
def accel (s t X Y : ℝ) :=
  (-2*s)*(base s t*second s t X Y - variation s t X Y ^ 2 +
    coef s t*X*variation s t X Y)/(base s t)^3

variable {S T : ℝ → ℝ} {X Y r : ℝ}

theorem along_J (hs : ∀ y, HasDerivAt S X y) (ht : ∀ y, HasDerivAt T Y y)
    (p : |S r|+|T r| < 1) :
    HasDerivAt (fun y => J (S y) (T y)) (av 1 (S r) (T r) X Y) r ∧
    HasDerivAt (fun y => av 1 (S y) (T y) X Y) (2*av 2 (S r) (T r) X Y) r := by
  constructor
  · simpa only [av_zero,Nat.cast_zero,zero_add,one_mul] using av_deriv 0 hs ht p
  simpa only [Nat.cast_one,one_add_one_eq_two] using av_deriv 1 hs ht p

theorem along_base (hs : ∀ y, HasDerivAt S X y) (ht : ∀ y, HasDerivAt T Y y)
    (p : High (S r) (T r)) :
    HasDerivAt (fun y => base (S y) (T y)) (variation (S r) (T r) X Y) r ∧
    HasDerivAt (fun y => variation (S y) (T y) X Y) (2*second (S r) (T r) X Y) r := by
  obtain ⟨a,b⟩ := along_J hs ht p.tight
  have tt : T r < 1 := by linarith only [p.small]
  have t0 : |(0:ℝ)|+|T r| < 1 := by rwa [abs_zero,zero_add,abs_of_nonneg p.2.1]
  obtain ⟨d,e⟩ := along_J (fun y => hasDerivAt_const y (0:ℝ)) ht t0
  have h1 := (h_deriv tt).comp r (ht r)
  have h2 := (h₁_deriv tt).comp r (ht r)
  constructor
  · apply ((a.sub d).sub (((hs r).const_mul c).mul h1)).congr_deriv
    simp only [Function.comp_apply,variation]
    ring
  apply ((b.sub e).sub (((h1.const_mul X).add
    (((hs r).mul h2).mul_const Y)).const_mul c)).congr_deriv
  simp only [Function.comp_apply,second]
  ring

theorem along_reciprocal (hs : ∀ y, HasDerivAt S X y) (ht : ∀ y, HasDerivAt T Y y)
    (p : High (S r) (T r)) :
    HasDerivAt (fun y => reciprocal (S y) (T y)) (velocity (S r) (T r) X Y) r ∧
    HasDerivAt (fun y => velocity (S y) (T y) X Y) (accel (S r) (T r) X Y) r := by
  obtain ⟨a,b⟩ := along_base hs ht p
  have h0 := p.pos_base
  have h1 := p.pos
  refine ⟨(hs r).div a h0.ne',?_⟩
  apply (((a.const_mul X).sub ((hs r).mul b)).div (a.pow 2)
    (sq_pos_of_pos h0).ne').congr_deriv
  unfold accel coef
  norm_num
  field_simp
  ring

end CQC.Cover.Edge
