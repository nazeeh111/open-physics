import CQC.FastTrials

/-!
A disk certificate can cut the two base intervals and the horizontal
interval in any order. Identify a leaf by visiting its path with an
arbitrary test. This fixes every argument before reducing a numerical
test. An independently checked contact table can then be used at any
number of leaves with precisely those base intervals and that order.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.Visit
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Vertical.Horizontal Sweep
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

abbrev Rule := Bool → Bool → Ticket → I → I → I → Bool

noncomputable def one (q : Rule) (rev : Bool) (d : One) : Test :=
  Option.casesOn (motive := fun _ => Test) d.2 (.single false) fun c =>
    diskTree (q rev d.1) c I.zeroOne I.zeroOne (I.sym unit)

noncomputable def tree (r : Entry) (p : Pair) (q : Rule) : Test :=
  .both (one q true p.1) (Option.casesOn (motive := fun _ => Test) p.2
    (.single (decide (r.kind = .tail))) (one q false))

noncomputable def seedAt (r : Entry) (rev : Bool) (a b : I) : Seed :=
  choose r rev (J.xVar a) (J.yVar b) (r.leaf a b)

noncomputable def assemble (d : Seed) (w : Table) : Frame :=
  let m := if d.forced then zeroJ else d.X*(d.h*w.w+d.q)-d.p
  ⟨d.X,d.Z,d.h,d.q,m,d.polynomial,w,d.forced⟩

noncomputable def costsAt (d : Seed) (tight : Bool) (n : ℕ) : Table :=
  if tight then CQC.Cover.Vertical.Arithmetic.refined (square d.X) (square d.Z) d.radius n
  else table (square d.X) (square d.Z) d.radius n

theorem assemble_eq (d : Seed) (tight : Bool) (n : ℕ) :
    assemble d (costsAt d tight n) = (if tight then d.tight n else d.build n) := by
  cases tight <;> rfl

theorem as_quick (r : Entry) (p : Pair) : tree r p (trial r) = quick r p := rfl

/-- The path comparison is independent of all numerical reductions. -/
theorem use_leaf {r : Entry} {p : Pair} {bs : List Bool}
    {rev tight : Bool} {n : ℕ} {t : Probe} {a b u : I} {w : Table}
    (atLeaf : ∀ q, (tree r p q).atPath bs = .single (q rev tight ⟨n,t⟩ a b u))
    (ready : (seedAt r rev a b).ready = true)
    (cost : costsAt (seedAt r rev a b) tight n = w)
    (ok : Fast.check t (assemble (seedAt r rev a b) w) u = true) :
    (tests r p).checked bs := by
  apply Parsed.checked
  rw [← as_quick]
  unfold Test.checked
  rw [atLeaf (trial r)]
  rw [← cost,assemble_eq] at ok
  exact Bool.and_eq_true_iff.mpr ⟨ready,ok⟩

theorem use_original {r : Entry} {p : Pair} {bs : List Bool}
    {rev tight : Bool} {n : ℕ} {t : Probe} {a b u : I} {w : Table}
    (atLeaf : ∀ q, (tree r p q).atPath bs = .single (q rev tight ⟨n,t⟩ a b u))
    (ready : (seedAt r rev a b).ready = true)
    (cost : costsAt (seedAt r rev a b) tight n = w)
    (ok : Probe.check t (assemble (seedAt r rev a b) w) u = true) :
    (tests r p).checked bs := by
  apply use_leaf atLeaf ready cost
  rwa [Fast.check_eq]

open CQC.Cover.Vertical.Arithmetic.Contact

noncomputable def closeWide (s t : J) (v : Values) : Costs :=
  let a := (s+t).range.hi
  let e := v.2.2.2.2.2.2.2 / I.point (unit-a)
  let u := restore v
  (widen u.k e, widen u.d e, widen u.w e)

noncomputable def terminal (tight : Bool) (s t : J) (n : ℕ) (v : Values) : Costs :=
  if tight then close s t n v else closeWide s t v

theorem price {d : Seed} {tight : Bool} {s t : J} {n : ℕ} {v : Values} {c : Costs}
    (h : square d.X = s ∧ square d.Z = t)
    (computed : state s t n = v)
    (last : terminal tight s t n v = c) :
    costsAt d tight n = pack c := by
  rw [← last,← computed]
  unfold costsAt Seed.radius
  rw [h.1,h.2]
  cases tight <;> rfl

/-- A path descending beyond a leaf never identifies a fresh ticket. -/
theorem no_extra (r : Entry) (v : Ticket) (x y : I) (t : Ticket) :
    ¬ (∀ q, (tree r ((true,some (.leaf v)),none) q).atPath [false,false] =
      .single (q true true t x y (I.sym unit))) := by
  intro h
  have a : Test.single false = Test.single true := h (fun _ _ _ _ _ _ => true)
  cases a

end CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.Visit
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.Visit.assemble_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.Visit.as_quick
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.Visit.use_leaf
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.Visit.use_original
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.Visit.price
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.Visit.no_extra
