import CQC.CornerConvex
import CQC.CornerInteger
import CQC.CornerTable

/-! The exact correspondence between the four layouts and
the integer tests, before and after interpolation. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Mode
open CQC.Cover.MomentBlock CQC.Cover.MomentBlock.Corner

theorem map_triple {α β : Type} (f : α → β) (a b c : α) :
    (fun i : Fin 3 => f (![a,b,c] i)) = ![f a,f b,f c] := by
  funext i
  fin_cases i <;> rfl

theorem map_triangle {α β : Type} (f : α → β) (a b c d e g : α) :
    (fun i k => f (triangle a b c d e g i k)) =
      triangle (f a) (f b) (f c) (f d) (f e) (f g) := by
  funext i k
  fin_cases i <;> fin_cases k <;> rfl

theorem map_read {α β : Type} (f : α → β) (r : Mode) (h z : α) (p : ℕ → α) :
    (r.read h z p).map f = r.read (f h) (f z) (fun i => f (p i)) := by
  dsimp only [Data.map,read]
  rw [map_triple,map_triple,map_triangle,map_triangle]
  cases r <;> rfl

theorem join_triple (t a b c d e f : ℝ) :
    (fun i : Fin 3 => join t (![a,b,c] i) (![d,e,f] i)) =
      ![join t a d,join t b e,join t c f] := by
  funext i
  fin_cases i <;> rfl

theorem join_triangle (t a b c d e f A B C D E F : ℝ) :
    (fun i k => join t (triangle a b c d e f i k) (triangle A B C D E F i k)) =
      triangle (join t a A) (join t b B) (join t c C) (join t d D) (join t e E) (join t f F) := by
  funext i k
  fin_cases i <;> fin_cases k <;> rfl

theorem join_read (r : Mode) (t a b z : ℝ) (p q : ℕ → ℝ) :
    blend t (r.read a z p) (r.read b z q) =
      r.read (join t a b) z (fun i => join t (p i) (q i)) := by
  dsimp only [blend,read]
  rw [join_triple,join_triple,join_triangle,join_triangle]
  have he : join t z z = z := by unfold join; ring
  cases r <;> simp only [diag,off,he]

theorem height_mix (r : Mode) (p q : ℕ → ℝ) (t : ℝ) :
    join t (r.height 1 p) (r.height 1 q) =
      r.height 1 (fun i => join t (p i) (q i)) := by
  cases r <;> simp only [height,join] <;> ring

theorem combine {r : Mode} {p q : ℕ → ℝ} {t : ℝ}
    (hp : Raw (r.table 1 p)) (hq : Raw (r.table 1 q)) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Raw (r.table 1 (fun i => join t (p i) (q i))) := by
  have h := hp.blend hq ht
  rw [table,table,join_read,height_mix] at h
  exact h

theorem scaled_read (r : Mode) (d : ℤ) (hd : 0 < d) (p : ℕ → ℤ) :
    scaled (r.table d p) d = r.table 1 (fun i => (p i:ℝ)/d) := by
  have he : ((r.height d p : ℤ) : ℝ)/d =
      r.height 1 (fun i => (p i:ℝ)/d) := by
    have hn : (d:ℝ) ≠ 0 := (show (0:ℝ)<d by exact_mod_cast hd).ne'
    cases r <;> simp only [height,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    all_goals field_simp
  rw [scaled,table,map_read,he,Int.cast_zero,zero_div]
  rfl

theorem verified {r : Mode} {d : ℤ} (hd : 0 < d) {p : ℕ → ℤ}
    (h : both (r.table d p) = true) :
    Raw (r.table 1 (fun i => (p i:ℝ)/d)) := by
  rw [← scaled_read r d hd p]
  exact accepted (triangle_eq _ _ _ _ _ _) (triangle_eq _ _ _ _ _ _) h
    (by exact_mod_cast hd)

end CQC.Cover.Boxes.Recorded.Mode
