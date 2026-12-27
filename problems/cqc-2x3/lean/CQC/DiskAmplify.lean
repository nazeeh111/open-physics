import CQC.DiskScale
import CQC.DiskSeed

/-! An elementary bound at small horizontal arguments and a positive
rescaling of the entire trial. The latter permits a finer absolute
rounding scale in a determinant without changing the analytic question. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid CQC.Cover.Boxes.Recorded.Sweep

def elementary (f : Frame) (i : I) :=
  let u := J.zVar i
  let b := f.Z*f.rhs u
  let t := two*f.target u
  decide (0 < f.h.range.lo) && certified (b-t) && certified (b+t)

private theorem axis_value {v b t : ℝ} (h : |v| ≤ 1)
    (hx : 0 ≤ b-2*t) (hy : 0 ≤ b+2*t) : 2*t*v ≤ b := by
  have ht : |2*t| ≤ b := abs_le.mpr ⟨by linarith only [hy],by linarith only [hx]⟩
  calc
    _ ≤ |2*t*v| := le_abs_self _
    _ = |2*t| * |v| := abs_mul _ _
    _ ≤ |2*t| := mul_le_of_le_one_right (abs_nonneg _) h
    _ ≤ b := ht

theorem elementary_ok : Correct elementary := by
  intro f i h w S x y e _ hu hz hd
  simp only [elementary,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw := e.inside
  have t := (two_ok w).mul hw (e.target hu)
  have b := e.Z.mul hw (e.rhs hu)
  have h₁ := nn hw (b.sub t) h.1.2
  have h₂ := nn hw (b.add t) h.2
  have v : |S.Z*y| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,mul_pow,one_pow]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hd.le
  have h₃ := axis_value v h₁ h₂
  have hk : 0 ≤ K (x^2) (S.Z^2*y^2) := le_trans (by norm_num)
    (K_positive (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hd)
  have h₄ := mul_nonneg (mul_nonneg (mul_nonneg (e.positive h.1.1).le
    (sq_nonneg x)) (sq_nonneg y)) hk
  apply nonneg_of_mul_nonneg_right _ hz
  rw [Shape.E,CQC.Cover.vertical]
  linarith only [h₃,mul_nonneg hz.le h₄]

def amplify (k : ℤ) (f : Frame) : Frame :=
  let a := J.integer k
  ⟨f.X,f.Z,a*f.h,a*f.q,a*f.mismatch,fun u => a*f.pi u,f.costs,f.forced⟩

theorem amplify_ok {f : Frame} {w : Point} {S : Shape} (e : f.Has w S) (k : ℤ) :
    (amplify k f).Has w (rescale S k) := by
  have a := J.integer_ok w k
  have hw := e.inside
  refine ⟨hw,e.X,e.Z,a.mul hw e.h,a.mul hw e.q,?_,?_,e.costs,?_⟩
  · rw [delta_rescale]
    exact a.mul hw e.mismatch
  · intro b x h
    exact a.mul hw (e.pi h)
  intro h
  rw [delta_rescale,e.forced h,mul_zero]

def scaled (k : ℤ) (p : Frame → I → Bool) (f : Frame) (i : I) :=
  decide (0 < k) && p (amplify k f) i

theorem scaled_ok {p : Frame → I → Bool} (hp : Correct p) (k : ℤ) : Correct (scaled k p) := by
  intro f i h w S x y e hi hu hz hd
  simp only [scaled,Bool.and_eq_true,decide_eq_true_eq] at h
  have hk : 0 < (k : ℝ) := by exact_mod_cast h.1
  have hs := hp _ _ h.2 w _ x y (amplify_ok e k) hi hu hz hd
  rw [energy_rescale] at hs
  exact nonneg_of_mul_nonneg_right hs hk

end CQC.Cover.Vertical.Arithmetic
