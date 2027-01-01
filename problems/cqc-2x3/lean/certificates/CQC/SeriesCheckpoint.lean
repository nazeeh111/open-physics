import CQC.MatrixW

/-!
Split the finite W recurrence at an arbitrary summation index.
The fourth coordinate records the interval power that controls the
omitted tail. Every block starts with the whole previous state, so
neither the rounding remainders nor the summation order can change.
-/
noncomputable section
namespace CQC.Cover.Grid.Series.Checkpoint

abbrev Values := J × J × J × I

noncomputable def state (s t : J) (i : ℕ) : Values :=
  let a := run s t i
  (a.power, a.base, a.sum, power (I.point (radius (s+t))) i)

noncomputable def tick (s t : J) (i : ℕ) (v : Values) : Values :=
  let a := step s t i ⟨v.1, v.2.1, v.2.2.1⟩
  (a.power, a.base, a.sum, v.2.2.2 * I.point (radius (s+t)))

noncomputable def block (s t : J) (i : ℕ) (v : Values) (n : ℕ) : Values :=
  Nat.rec (motive := fun _ => Values) v (fun k w => tick s t (i+k) w) n

noncomputable def close (s t : J) (v : Values) : J :=
  let r := I.point (radius (s+t))
  v.2.2.1.attach ⟨0, (v.2.2.2 / (I.point unit - r)).hi⟩

theorem split (s t : J) (i n : ℕ) :
    state s t (i+n) = block s t i (state s t i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    change state s t (i+n+1) = tick s t (i+n) (block s t i (state s t i) n)
    rw [← ih]
    rfl

theorem extend {s t : J} {i n : ℕ} {v w : Values}
    (h : state s t i = v) (next : block s t i v n = w) :
    state s t (i+n) = w := by
  rw [split, h, next]

theorem finish {s t : J} {n : ℕ} {v : Values} (h : state s t n = v) :
    wJet s t n = close s t v := by
  rw [← h]
  rfl

theorem empty (s t : J) (i : ℕ) (v : Values) : block s t i v 0 = v := rfl

end CQC.Cover.Grid.Series.Checkpoint
#print axioms CQC.Cover.Grid.Series.Checkpoint.split
#print axioms CQC.Cover.Grid.Series.Checkpoint.extend
#print axioms CQC.Cover.Grid.Series.Checkpoint.finish
#print axioms CQC.Cover.Grid.Series.Checkpoint.empty
