import CQC.DyadicInterval

/-! A quadratic in three independent coordinates, with the same
six quadratic monomials as the rectangle checker. Each integer
coefficient is interpreted in units of 2^(-43). -/
namespace CQC.Cover.Grid

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def Point.Inside (w : Point) := |w.x| ≤ 1 ∧ |w.y| ≤ 1 ∧ |w.z| ≤ 1

structure Quad where
  a : ℤ
  dx : ℤ
  dy : ℤ
  dz : ℤ
  xx : ℤ
  xy : ℤ
  yy : ℤ
  xz : ℤ
  yz : ℤ
  zz : ℤ
  deriving DecidableEq, Repr

namespace Quad

def point (a : ℤ) : Quad := ⟨a,0,0,0,0,0,0,0,0,0⟩

def map (p : Quad) (f : ℤ → ℤ) : Quad :=
  ⟨f p.a,f p.dx,f p.dy,f p.dz,f p.xx,f p.xy,f p.yy,f p.xz,f p.yz,f p.zz⟩

def combine (p q : Quad) (f : ℤ → ℤ → ℤ) : Quad :=
  ⟨f p.a q.a,f p.dx q.dx,f p.dy q.dy,f p.dz q.dz,f p.xx q.xx,
    f p.xy q.xy,f p.yy q.yy,f p.xz q.xz,f p.yz q.yz,f p.zz q.zz⟩

instance : Add Quad := ⟨fun p q => p.combine q (· + ·)⟩
instance : Neg Quad := ⟨fun p => p.map (· * (-1))⟩

def linearSize (p : Quad) := |p.dx|+|p.dy|+|p.dz|
def squareSize (p : Quad) := |p.xx|+|p.xy|+|p.yy|+|p.xz|+|p.yz|+|p.zz|
def size (p : Quad) := |p.a| + p.linearSize + p.squareSize

def raw (p q : Quad) : Quad :=
  ⟨p.a*q.a,
   p.a*q.dx+q.a*p.dx, p.a*q.dy+q.a*p.dy, p.a*q.dz+q.a*p.dz,
   p.a*q.xx+q.a*p.xx+p.dx*q.dx,
   p.a*q.xy+q.a*p.xy+p.dy*q.dx+p.dx*q.dy,
   p.a*q.yy+q.a*p.yy+p.dy*q.dy,
   p.a*q.xz+q.a*p.xz+p.dz*q.dx+p.dx*q.dz,
   p.a*q.yz+q.a*p.yz+p.dz*q.dy+p.dy*q.dz,
   p.a*q.zz+q.a*p.zz+p.dz*q.dz⟩

instance : Mul Quad := ⟨fun p q => (p.raw q).map nearest⟩

noncomputable section

def linear (p : Quad) (w : Point) :=
  val p.dx*w.x + val p.dy*w.y + val p.dz*w.z

def square (p : Quad) (w : Point) :=
  val p.xx*(w.x*w.x) + val p.xy*(w.x*w.y) + val p.yy*(w.y*w.y) +
  val p.xz*(w.x*w.z) + val p.yz*(w.y*w.z) + val p.zz*(w.z*w.z)

def eval (p : Quad) (w : Point) := val p.a + p.linear w + p.square w

theorem eval_point (a : ℤ) (w : Point) : (point a).eval w = val a := by
  simp [point,eval,linear,square,val_zero]

theorem eval_add (p q : Quad) (w : Point) : (p+q).eval w = p.eval w + q.eval w := by
  change (p.combine q (· + ·)).eval w = _
  simp only [combine,eval,linear,square,val_add]
  ring

theorem eval_neg (p : Quad) (w : Point) : (-p).eval w = -p.eval w := by
  change (p.map (· * (-1))).eval w = _
  simp only [map,eval,linear,square,mul_neg_one,val_neg]
  ring

theorem unit_mul {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

theorem scaled (a : ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |val a*x| ≤ val |a| := by
  rw [val_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hx

theorem abs_add {x y : ℝ} {a b : ℤ} (hx : |x| ≤ val a) (hy : |y| ≤ val b) :
    |x+y| ≤ val (a+b) := by
  rw [val_add]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

variable {w : Point}

theorem linear_bound (p : Quad) (h : w.Inside) :
    |p.linear w| ≤ val p.linearSize :=
  abs_add (abs_add (scaled p.dx h.1) (scaled p.dy h.2.1)) (scaled p.dz h.2.2)

theorem square_bound (p : Quad) (h : w.Inside) :
    |p.square w| ≤ val p.squareSize := by
  obtain ⟨hx,hy,hz⟩ := h
  exact abs_add (abs_add (abs_add (abs_add
    (abs_add (scaled p.xx (unit_mul hx hx)) (scaled p.xy (unit_mul hx hy)))
      (scaled p.yy (unit_mul hy hy))) (scaled p.xz (unit_mul hx hz)))
      (scaled p.yz (unit_mul hy hz))) (scaled p.zz (unit_mul hz hz))

theorem eval_bound (p : Quad) (h : w.Inside) : |p.eval w| ≤ val p.size :=
  abs_add (abs_add (val_abs p.a).symm.le (linear_bound p h)) (square_bound p h)

end
end Quad
end CQC.Cover.Grid
