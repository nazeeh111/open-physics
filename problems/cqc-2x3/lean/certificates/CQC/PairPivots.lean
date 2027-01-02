import CQC.PairBox

/-! Exact equality of the cheaper pivot recursion and the public matrix
test. The statement quantifies over every pivot list, including repeated,
incomplete, rejected and asymmetrically ordered inputs. -/
namespace CQC.Cover.Elimination.Natural
open CQC.Cover.Grid

noncomputable def correction (u v w z : Box) (flip : Bool) : Box :=
  if flip then u.minus ((w.quotient z).product v)
  else u.minus ((v.quotient z).product w)

theorem correction_eq (u v w z : Box) (flip : Bool) :
    (correction u v w z flip).put = difference u.put v.put w.put z.put flip := by
  cases flip <;> simp only [correction,difference,Bool.false_eq_true,if_false,if_true,
    Box.put_minus,Box.put_product,Box.put_quotient]

variable {ι : Type}
abbrev Table (ι : Type) := ι → ι → Box

noncomputable def shrink (A : Table ι) (p : Pivot ι) : Table ι :=
  fun i j => correction (A i j) (A i p.key) (A j p.key) (A p.key p.key) (p.reverse i j)

noncomputable def unpack (A : Table ι) : Enclosure ι := fun i j => (A i j).put

noncomputable def step : List (Pivot ι) → Table ι → Bool :=
  List.rec (motive := fun _ => Table ι → Bool) (fun _ => true) fun p _ ih A =>
    (A p.key p.key).positive && ih (shrink A p)

theorem step_cons (p : Pivot ι) (l : List (Pivot ι)) (A : Table ι) :
    step (p :: l) A = ((A p.key p.key).positive && step l (shrink A p)) := rfl

theorem unpack_shrink (A : Table ι) (p : Pivot ι) :
    unpack (shrink A p) = reduce (unpack A) p := by
  funext i j
  exact correction_eq _ _ _ _ _

theorem step_eq (A : Table ι) (l : List (Pivot ι)) : step l A = check (unpack A) l := by
  induction l generalizing A with
  | nil => rfl
  | cons p l ih =>
    rw [step_cons,check,ih,unpack_shrink,Box.positive_eq]
    rfl

noncomputable def accelerated (A : Enclosure ι) (l : List (Pivot ι)) : Bool :=
  step l (fun i j => Box.get (A i j))

theorem accelerated_eq (A : Enclosure ι) (l : List (Pivot ι)) :
    accelerated A l = check A l := by
  rw [accelerated,step_eq]
  apply congrArg (fun B => check B l)
  funext i j
  exact Box.put_get _

end CQC.Cover.Elimination.Natural
#print axioms CQC.Cover.Elimination.Natural.correction_eq
#print axioms CQC.Cover.Elimination.Natural.unpack_shrink
#print axioms CQC.Cover.Elimination.Natural.step_eq
#print axioms CQC.Cover.Elimination.Natural.accelerated_eq
