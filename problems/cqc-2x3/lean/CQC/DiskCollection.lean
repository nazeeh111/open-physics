import CQC.DiskRefined

/-! A certificate for a set of records, with independent choices of
table precision in each order. Repeated visits can share a single
proof. A missing forward certificate is permitted only on a tail. -/
namespace CQC.Cover.Boxes.Recorded.Sweep

structure Direction where
  tight : Bool
  text : String

def Direction.run (r : Entry) (rev : Bool) (d : Direction) :=
  if d.tight then Refined.readTest r rev d.text else Input.check r rev d.text

theorem Direction.valid {r : Entry} {rev : Bool} {d : Direction}
    (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (h : d.run r rev = true) :
    r.Throughout (fun e u v => Covers (shape e rev u v)) := by
  unfold run at h
  split at h
  · exact Refined.read_ok rows h
  exact Input.covers rows h

structure PairProof where
  back : Direction
  front : Option Direction

def PairProof.run (r : Entry) (p : PairProof) : Bool :=
  p.back.run r true && match p.front with
    | none => decide (r.kind = .tail)
    | some d => d.run r false

theorem PairProof.valid {r : Entry} {p : PairProof}
    (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (h : p.run r = true) : r.Throughout Entry.Supports := by
  rw [run,Bool.and_eq_true] at h
  intro u hu v hv hx hz hd
  refine (covers_iff r u v).mpr ⟨Direction.valid rows h.1 u hu v hv hx hz hd,?_⟩
  intro ordinary
  have t := h.2
  cases hf : p.front with
  | none =>
    rw [hf] at t
    exact (ordinary (of_decide_eq_true t)).elim
  | some d =>
    rw [hf] at t
    exact Direction.valid (d := d) (rev := false) rows t u hu v hv hx hz hd

/-- The list may be in any order. Membership requires the actual
record in the list, including its weights and signed parameters. -/
theorem collection {visits : List Visit} {data : List (Entry × PairProof)}
    (recorded : ∀ s ∈ visits, ∀ r ∈ s.entries, ∃ p, (r,p) ∈ data)
    (numerics : ∀ s ∈ visits, ∀ r ∈ s.entries, numerical r = true)
    (passes : data.all (fun item => item.2.run item.1) = true) :
    Across visits Entry.Supports := by
  intro s hs r hr
  obtain ⟨p,hp⟩ := recorded s hs r hr
  refine PairProof.valid (p := p) ?_ (List.all_eq_true.mp passes _ hp)
  intro free
  have h := numerics s hs r hr
  rw [numerical,if_pos free] at h
  exact h

end CQC.Cover.Boxes.Recorded.Sweep
