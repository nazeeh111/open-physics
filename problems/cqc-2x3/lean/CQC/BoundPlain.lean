import CQC.BoundBorder

/-! The two ordinary pairs of matrix tests. The only analytic
information needed here is the pointwise interpretation of the
four arrays in the system. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid TestMatrix

structure Plain (V : Zone) (n : ℕ) where
  A : Block V
  B : Block V
  m : Fin n → Line V
  h : Fin n → Bound V

variable {V : Zone} {n : ℕ}

def Plain.Agrees (q : Plain V n) (t : V.Domain) (b : Certificate n) : Prop :=
  mat t q.A = b.E-b.N ∧ mat t q.B = b.E-b.N+b.F+b.D ∧
  mat t q.m = b.m ∧ vec t q.h = b.h

def leftB (q : Plain V 2) := fixed bs (average q.A)
def rightB (q : Plain V 2) := fixed bl (extend (average q.B) q.m q.h)
def leftT (q : Plain V 1) := fixed ts (average q.A)
def rightT (q : Plain V 1) := fixed tl (extend (average q.B) q.m q.h)

abbrev Order (n : ℕ) := Schedule (Fin n)

def testB (q : Plain V 2) (s : Order 5) (l : Order 9) :=
  ok (leftB q) s && ok (rightB q) l

def testT (q : Plain V 1) (s : Order 4) (l : Order 6) :=
  ok (leftT q) s && ok (rightT q) l

theorem passB {q : Plain V 2} {t : V.Domain} {b : Certificate 2}
    {s : Order 5} {l : Order 9} (e : q.Agrees t b) (h : testB q s l = true) :
    TestMatrix.positive (bSmall b) ∧ TestMatrix.positive (bLarge b) := by
  rcases e with ⟨ha,hb,hm,hh⟩
  rw [testB,Bool.and_eq_true] at h
  constructor
  · apply positive_at t h.1 (compress_sym (sym_small b) bs (fun _ => 1))
    rw [leftB,fixed_at,average_at,ha]
    rfl
  apply positive_at t h.2 (compress_sym (sym_main b) bl (fun _ => 1))
  rw [rightB,fixed_at,extend_at,average_at,hb,hm,hh]
  rfl

theorem passT {q : Plain V 1} {t : V.Domain} {b : Certificate 1}
    {s : Order 4} {l : Order 6} (e : q.Agrees t b) (h : testT q s l = true) :
    TestMatrix.positive (tSmall b) ∧ TestMatrix.positive (tLarge b) := by
  rcases e with ⟨ha,hb,hm,hh⟩
  rw [testT,Bool.and_eq_true] at h
  constructor
  · apply positive_at t h.1 (compress_sym (sym_small b) ts (fun _ => 1))
    rw [leftT,fixed_at,average_at,ha]
    rfl
  apply positive_at t h.2 (compress_sym (sym_main b) tl (fun _ => 1))
  rw [rightT,fixed_at,extend_at,average_at,hb,hm,hh]
  rfl

end CQC.Cover.Boxes.Enclose
