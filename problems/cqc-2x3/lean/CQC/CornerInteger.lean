import CQC.CornerSchur

/-! Exact integer rounding-free tests. All storage units cancel
before the affine combinations of trial parameters are taken. -/
namespace CQC.Cover.MomentBlock.Corner
open CQC.Rotation

noncomputable section

def scaled (m : Data ℤ) (d : ℝ) := m.map (fun i => (i : ℝ)/d)

theorem divide {m : Data ℝ} (hm : Raw m) {d : ℝ} (hd : 0 < d) :
    Raw (m.map fun i => i/d) := by
  refine ⟨div_pos hm.1 hd,?_⟩
  intro s hs v a b
  dsimp only [Data.map]
  rw [qscale,qscale,rscale,rscale]
  refine (div_nonneg (hm.2 s hs v a b) hd.le).trans_eq ?_
  ring

theorem cast_small (m : Data ℤ) (s : ℤ) :
    small (m.map (fun a => (a:ℝ))) (s:ℝ) = fun i k => (small m s i k:ℝ) := by
  funext i k
  simp only [small,Data.map,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_ofNat]

theorem accepted {m : Data ℤ} (hu : ∀ i k, m.U i k = m.U k i)
    (hv : ∀ i k, m.V i k = m.V k i) (hm : both m = true) {d : ℝ} (hd : 0 < d) :
    Raw (scaled m d) := by
  rw [both,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hm
  have base (s : ℤ) (h : test (small m s) = true) (v : Triple ℝ) :
      0 ≤ quadratic (small (m.map (fun a => (a:ℝ))) (s:ℝ)) v := by
    rw [cast_small]
    exact matrix_ok (symmetric hu hv s) h v
  apply divide (m := m.map fun a => (a:ℝ)) _ hd
  apply raw_of_signs
  · change 0 < (m.h:ℝ)
    exact_mod_cast hm.1.1
  intro s hs v
  have e : (s-1)*(s+1) = 0 := by linarith only [hs]
  rcases mul_eq_zero.mp e with e | e
  · rw [sub_eq_zero.mp e]
    simpa only [Int.cast_one] using base 1 hm.1.2 v
  rw [eq_neg_of_add_eq_zero_left e]
  simpa only [Int.cast_neg,Int.cast_one] using base (-1) hm.2 v

end

/-- Test two degenerate inputs. A null last direction is harmless,
whereas a nonzero coupling into that null direction is detected. -/
theorem zero_pivot : good 1 0 0 1 0 0 = true ∧ good 1 0 0 1 1 0 = false := by
  decide +kernel

end CQC.Cover.MomentBlock.Corner
