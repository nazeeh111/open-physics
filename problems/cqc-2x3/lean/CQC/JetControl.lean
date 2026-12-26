import CQC.JetInputs
import CQC.DyadicBernstein

/-! The nine coefficient controls on a two-dimensional tile.
The actual remainder is carried into every control. -/
namespace CQC.Cover.Grid
open CQC.Cover.Bernstein

def nodeZ : Fin 3 → ℤ := ![-1,0,1]
def secondZ : Fin 3 → ℤ := ![1,-1,1]

def Quad.planar (p : Quad) : Bool :=
  decide (p.dz = 0 ∧ p.xz = 0 ∧ p.yz = 0 ∧ p.zz = 0)

def Quad.control (p : Quad) (i j : Fin 3) :=
  p.a+p.dx*nodeZ i+p.dy*nodeZ j+p.xx*secondZ i+
    p.xy*nodeZ i*nodeZ j+p.yy*secondZ j

def J.control (p : J) (i j : Fin 3) := I.point (p.poly.control i j)+p.rem

noncomputable section

theorem val_mul_z (a b : ℤ) : val (a*b) = val a*(b:ℝ) := by
  rw [val,val,Int.cast_mul]
  ring

theorem node_real (i : Fin 3) : (nodeZ i : ℝ) = node i := by
  fin_cases i <;> norm_num [nodeZ,node]

theorem second_real (i : Fin 3) : (secondZ i : ℝ) = second i := by
  fin_cases i <;> norm_num [secondZ,second]

theorem Quad.bernstein (p : Quad) (w : Point) (hp : p.planar = true) :
    p.eval w = mix w.x w.y (fun i j => val (p.control i j)) := by
  rw [planar,decide_eq_true_eq] at hp
  obtain ⟨hd,hx,hy,hz⟩ := hp
  simp only [control,val_add,val_mul_z,node_real,second_real,mixture,eval,linear,square,
    hd,hx,hy,hz,val_zero,zero_mul,add_zero]
  ring

namespace J

def actual (p : J) (w : Point) (x : ℝ) (i j : Fin 3) :=
  val (p.poly.control i j)+(x-p.poly.eval w)

theorem actual_mix {p : J} (w : Point) (x : ℝ) (hp : p.poly.planar = true) :
    x = mix w.x w.y (actual p w x) := by
  unfold actual
  rw [mix_add,mix_const,← p.poly.bernstein w hp,add_sub_cancel]

variable {w : Point} {x : ℝ} {p : J}

theorem Has.control (h : p.Has w x) (i j : Fin 3) :
    (p.control i j).Has (p.actual w x i j) :=
  (I.exact_point _).add h

theorem Has.by_controls (h : p.Has w x) (hw : w.Inside) (hp : p.poly.planar = true)
    (hc : ∀ i j, 0 ≤ (p.control i j).lo) : 0 ≤ x := by
  rw [actual_mix w x hp]
  exact mix_nonneg hw.1 hw.2.1 fun i j => (val_nonneg (hc i j)).trans (h.control i j).1

end J
end
end CQC.Cover.Grid
