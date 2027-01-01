import CQC.ParsedDisk

/-!
Composition of parses of complete subtrees.

At every cut two conditions are checked. The string has no unterminated
line. The parser consumes exactly that subtree at its original depth and
returns an arbitrary suffix unchanged. Thus joining the small proofs does
not change the decoder, the ticket values, or the depth bound of 80.
-/

noncomputable section
namespace CQC.Cover.Boxes.Recorded.Sweep.Input.Parts
open CQC.Cover.Vertical.Arithmetic
set_option maxHeartbeats 3000000

abbrev Buffer := List String × List Char

noncomputable def push (p : Buffer) (c : Char) : Buffer :=
  Prod.casesOn (motive := fun _ => Buffer) p fun out cur =>
    if c = '\n' then (String.mk cur.reverse :: out, [])
    else (out, c :: cur)

noncomputable def scan (s : String) : Buffer :=
  s.toList.foldl push ([], [])

def Done (s : String) : Prop := (scan s).2 = []

noncomputable def rows (s : String) : Rows :=
  (split s '\n').map (fun t => split t ' ')

def Parses (k : ℕ) (s : String) (c : Cell Ticket) : Prop :=
  Done s ∧ ∀ tail : Rows, tree k (rows s ++ tail) = some (c,tail)

private theorem extra (l : List Char) (out more : List String) (cur : List Char) :
    l.foldl push (out ++ more, cur) =
      ((l.foldl push (out, cur)).1 ++ more, (l.foldl push (out, cur)).2) := by
  induction l generalizing out cur with
  | nil => rfl
  | cons c t ih =>
    by_cases h : c = '\n'
    · simp only [List.foldl_cons, push, if_pos h]
      exact ih (String.mk cur.reverse :: out) []
    · simp only [List.foldl_cons, push, if_neg h]
      exact ih _ _

theorem scan_add {a : String} (ha : Done a) (b : String) :
    scan (a ++ b) = ((scan b).1 ++ (scan a).1, (scan b).2) := by
  have e : (a ++ b).toList = a.toList ++ b.toList := by cases a; cases b; rfl
  unfold Done at ha
  unfold scan at *
  rw [e,List.foldl_append]
  generalize a.toList.foldl push ([], []) = p at *
  rcases p with ⟨o,l⟩
  change l = [] at ha
  subst l
  exact extra b.toList [] o []

theorem done_add {a b : String} (ha : Done a) (hb : Done b) : Done (a ++ b) := by
  unfold Done
  rw [scan_add ha]
  exact hb

theorem finished {s : String} (h : Done s) :
    split s '\n' = (scan s).1.reverse := by
  have e : split s '\n' =
      Prod.casesOn (motive := fun _ => List String) (scan s) (fun out last =>
        (if last.isEmpty then out else String.mk last.reverse :: out).reverse) := by rfl
  rw [e]
  unfold Done at h
  generalize scan s = p at *
  rcases p with ⟨o,l⟩
  change l = [] at h
  subst l
  rfl

theorem rows_add {a b : String} (ha : Done a) (hb : Done b) :
    rows (a ++ b) = rows a ++ rows b := by
  unfold rows
  rw [finished (done_add ha hb),finished ha,finished hb,scan_add ha]
  simp only [List.reverse_append,List.map_append]

variable {a b : String} {x y : Cell Ticket} {k : ℕ}

theorem first (ha : Parses k a x) (hb : Parses k b y) :
    Parses (k+1) ("x\n" ++ (a ++ b)) (.first x y) := by
  have cut : Done "x\n" := rfl
  have axis : rows "x\n" = [["x"]] := rfl
  refine ⟨done_add cut (done_add ha.1 hb.1),fun tail => ?_⟩
  rw [rows_add cut (done_add ha.1 hb.1),axis,rows_add ha.1 hb.1]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  change ((tree k (rows a ++ (rows b ++ tail))).bind fun u =>
    (tree k u.2).bind fun v => some (Cell.first u.1 v.1, v.2)) = _
  rw [ha.2]
  change ((tree k (rows b ++ tail)).bind fun v => some (Cell.first x v.1, v.2)) = _
  rw [hb.2]
  rfl

theorem second (ha : Parses k a x) (hb : Parses k b y) :
    Parses (k+1) ("z\n" ++ (a ++ b)) (.second x y) := by
  have cut : Done "z\n" := rfl
  have axis : rows "z\n" = [["z"]] := rfl
  refine ⟨done_add cut (done_add ha.1 hb.1),fun tail => ?_⟩
  rw [rows_add cut (done_add ha.1 hb.1),axis,rows_add ha.1 hb.1]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  change ((tree k (rows a ++ (rows b ++ tail))).bind fun u =>
    (tree k u.2).bind fun v => some (Cell.second u.1 v.1, v.2)) = _
  rw [ha.2]
  change ((tree k (rows b ++ tail)).bind fun v => some (Cell.second x v.1, v.2)) = _
  rw [hb.2]
  rfl

theorem line (ha : Parses k a x) (hb : Parses k b y) :
    Parses (k+1) ("u\n" ++ (a ++ b)) (.line x y) := by
  have cut : Done "u\n" := rfl
  have axis : rows "u\n" = [["u"]] := rfl
  refine ⟨done_add cut (done_add ha.1 hb.1),fun tail => ?_⟩
  rw [rows_add cut (done_add ha.1 hb.1),axis,rows_add ha.1 hb.1]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  change ((tree k (rows a ++ (rows b ++ tail))).bind fun u =>
    (tree k u.2).bind fun v => some (Cell.line u.1 v.1, v.2)) = _
  rw [ha.2]
  change ((tree k (rows b ++ tail)).bind fun v => some (Cell.line x v.1, v.2)) = _
  rw [hb.2]
  rfl

theorem whole (h : Parses 80 a x) : read a = some x := by
  have ht := h.2 []
  rw [List.append_nil] at ht
  unfold rows at ht
  unfold read
  dsimp only
  rw [ht]
  rfl

theorem example_tree : read ("x\n" ++ ("p 1 E\n" ++ "p 1 A\n")) =
    some (.first (.leaf ⟨1,.rim⟩) (.leaf ⟨1,.elementary⟩)) := by
  exact whole (first ⟨rfl,fun _ => rfl⟩ ⟨rfl,fun _ => rfl⟩)

theorem incomplete : ¬ Done "p 1 E" := by
  intro h
  change ['E',' ','1',' ','p'] = ([] : List Char) at h
  contradiction

end CQC.Cover.Boxes.Recorded.Sweep.Input.Parts
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Input.Parts.scan_add
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Input.Parts.done_add
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Input.Parts.finished
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Input.Parts.rows_add
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Input.Parts.first
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Input.Parts.second
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Input.Parts.line
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Input.Parts.whole
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Input.Parts.example_tree
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Input.Parts.incomplete
