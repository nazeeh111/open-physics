import CQC.BoundPlain
import CQC.UnitCredit

/-! For the unrestricted trial, the first table includes the
numerator of the credit on one diagonal entry. The second table
has neither the numerator nor a quotient by the smaller mean. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid TestMatrix

structure Pivoted (V : Zone) extends Plain V 2 where
  k : Line V
  p : Bound V
  numerator : Bound V

variable {V : Zone}

def diagonalAt (x : Bound V) (i : Fin 5) := if i = 1 then x else 1

def offset (a : Bound V) (i j : Fin 5) :=
  if i = 1 ∧ j = 1 then Bound.fraction 3 2*a else 0

def leftU (q : Pivoted V) (x : Bound V) :=
  select us (diagonalAt x) (pivot (average q.A) q.k q.p) + offset q.numerator

def rightU (q : Pivoted V) :=
  fixed ul (extend (pivot (average q.B) q.k q.p) (extra q.m) q.h)

def testU (q : Pivoted V) (x : Bound V) (s : Order 5) (l : Order 8) :=
  ok (leftU q x) s && ok (rightU q) l

structure Pivoted.Agrees (q : Pivoted V) (x : Bound V) (t : V.Domain) (b : Certificate 2)
    (ξ : ℝ) : Prop where
  first : mat t q.A + (3/2*ξ) • squareForm (coord 1) = b.E-b.N
  second : mat t q.B = b.E-b.N+b.F+b.D
  rows : mat t q.m = b.m
  heights : vec t q.h = b.h
  top : vec t q.k = b.k
  pivot : q.p.real t = b.pivot
  credit : q.numerator.real t = x.real t^2*ξ

theorem diagonalAt_eq (t : V.Domain) (x : Bound V) :
    vec t (diagonalAt x) = diagonal (x.real t) := by
  funext i
  simp only [vec,diagonalAt,diagonal,Bound.real_if,Bound.real_one]

theorem leftU_at {q : Pivoted V} {x : Bound V} {t : V.Domain} {b : Certificate 2} {ξ : ℝ}
    (h : q.Agrees x t b ξ) :
    mat t (leftU q x) = uSmall b (x.real t) := by
  rw [leftU,mat_add,select_at,diagonalAt_eq,pivot_at,average_at,h.top,h.pivot]
  change compress us (diagonal (x.real t)) (withK (mat t q.A) b.k b.pivot) +
    mat t (offset q.numerator) = compress us (diagonal (x.real t)) (withK (b.E-b.N) b.k b.pivot)
  rw [← h.first]
  funext i j
  rw [diagonal_credit,Pi.add_apply,Pi.add_apply]
  congr 1
  simp only [mat,vec,offset,Bound.real_if,Bound.real_zero,Bound.real_mul,Bound.real_fraction,
    Int.cast_ofNat,h.credit]

theorem rightU_at {q : Pivoted V} {x : Bound V} {t : V.Domain} {b : Certificate 2} {ξ : ℝ}
    (h : q.Agrees x t b ξ) : mat t (rightU q) = uLarge b := by
  rw [rightU,fixed_at,extend_at,pivot_at,average_at,extra_at,h.second,h.top,h.pivot,
    h.rows,h.heights]
  rfl

theorem passU {q : Pivoted V} {x : Bound V} {t : V.Domain} {b : Certificate 2} {ξ : ℝ}
    {s : Order 5} {l : Order 8} (h : q.Agrees x t b ξ) (ht : testU q x s l = true) :
    TestMatrix.positive (uSmall b (x.real t)) ∧ TestMatrix.positive (uLarge b) := by
  rw [testU,Bool.and_eq_true] at ht
  exact ⟨positive_at t ht.1 (compress_sym (sym_smallP b) us (diagonal (x.real t))) (leftU_at h),
    positive_at t ht.2 (compress_sym (sym_mainP b) ul (fun _ => 1)) (rightU_at h)⟩

end CQC.Cover.Boxes.Enclose
