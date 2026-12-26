import CQC.CornerLayout
import CQC.FifthCombine
import CQC.TileRead

/-! The upper right entry of the odd block is the only
non-affine entry of the first unrestricted moment test. -/
namespace CQC.Cover.Boxes.Recorded.Fifth
open CQC.Cover.MomentBlock CQC.Cover.MomentBlock.Corner Finset

def matrix {K : Type} (p : ℕ → K) (w z : K) : Data K where
  h := p 0
  j := ![p 8,p 9,p 10]
  l := ![p 11,p 12,p 13]
  U := Mode.triangle (p 14) (p 15) (p 16) (p 17) (p 18) (p 19)
  V := Mode.triangle (p 20) (p 21) w (p 22) z z

theorem map_matrix {K L : Type} (g : K → L) (p : ℕ → K) (w z : K) :
    (matrix p w z).map g = matrix (fun i => g (p i)) (g w) (g z) := by
  dsimp only [matrix,Data.map]
  rw [Mode.map_triple,Mode.map_triple,Mode.map_triangle,Mode.map_triangle]

noncomputable section

theorem blend_matrix (t : ℝ) (f g : ℕ → ℝ) (a b : ℝ) :
    blend t (matrix f a 0) (matrix g b 0) =
      matrix (fun i => join t (f i) (g i)) (join t a b) 0 := by
  dsimp only [matrix,blend]
  rw [Mode.join_triple,Mode.join_triple,Mode.join_triangle,Mode.join_triangle,
    show join t 0 0 = 0 by simp [join]]

theorem sum_matrix {ι : Type} [Fintype ι] (w : ι → ℝ) (f : ι → ℕ → ℝ) (a : ι → ℝ) :
    aggregate w (fun j => matrix (f j) (a j) 0) =
      matrix (fun i => ∑ j, w j*f j i) (∑ j, w j*a j) 0 := by
  have he : (∑ j, w j*(0:ℝ)) = 0 := by simp
  dsimp only [aggregate,matrix]
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · funext i j; fin_cases i <;> fin_cases j <;> rfl
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact he

theorem integer_matrix {p : ℕ → ℤ} {w : ℤ} (h : both (matrix p w 0) = true) :
    Raw (matrix (fun i => (p i:ℝ)) (w:ℝ) 0) := by
  have hi := accepted (m := matrix p w 0) (Mode.triangle_eq _ _ _ _ _ _)
    (Mode.triangle_eq _ _ _ _ _ _) h (by norm_num : (0:ℝ) < 1)
  simpa only [scaled,map_matrix,div_one,Int.cast_zero] using hi

theorem raw_divide {p : ℕ → ℝ} {w d : ℝ} (hd : 0 < d) (h : Raw (matrix p w 0)) :
    Raw (matrix (fun i => p i/d) (w/d) 0) := by
  simpa only [map_matrix,zero_div] using divide h hd

def odd (p : Params) (d : ℝ) := d/Vertical.c - p 10/3

theorem real_matrix (p : Params) (m : Atom) :
    firstMoment p m = matrix p (odd p (m.D 1 5)) 0 := rfl

theorem blend_raw {p q : Params} {d e u : ℝ}
    (hp : Raw (matrix p (odd p d) 0)) (hq : Raw (matrix q (odd q e) 0))
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    let f := fun i => join u (p i) (q i)
    Raw (matrix f (odd f (join u d e)) 0) := by
  have h := hp.blend hq hu
  rw [blend_matrix] at h
  rw [show join u (odd p d) (odd q e) = odd (fun i => join u (p i) (q i)) (join u d e) by
    dsimp only [odd,join]; ring] at h
  exact h

end
end CQC.Cover.Boxes.Recorded.Fifth
