import CQC.RadialOptimal

/-! Certify the half-open incidence test for all corners. A binary
tree groups boxes inside larger boxes. A skipped edge is justified by
the bounds at that node. The generator only proposes the grouping. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

structure Box where
  x0 : ℕ
  x1 : ℕ
  z0 : ℕ
  z1 : ℕ

noncomputable def get (i : Address) : Box :=
  let b := (Index.entry i).region
  ⟨b.left, b.right, b.low, b.high⟩

def Contains (p : Box) (x z : ℕ) : Prop :=
  p.x0 ≤ x ∧ x < p.x1 ∧ p.z0 ≤ z ∧ z < p.z1

noncomputable def inside (p : Box) (x z : ℕ) : Bool :=
  decide (p.x0 ≤ x ∧ x < p.x1 ∧ p.z0 ≤ z ∧ z < p.z1)

noncomputable def encloses (p q : Box) : Bool :=
  decide (p.x0 ≤ q.x0 ∧ q.x1 ≤ p.x1 ∧ p.z0 ≤ q.z0 ∧ q.z1 ≤ p.z1)

theorem expand {p q : Box} {x z : ℕ} (e : encloses p q = true)
    (h : Contains q x z) : Contains p x z := by
  unfold encloses at e
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true e
  exact ⟨a.trans h.1, h.2.1.trans_le b, c.trans h.2.2.1, h.2.2.2.trans_le d⟩

inductive Search where
  | row (i : Address)
  | fork (bound : Box) (l r : Search)

namespace Search

noncomputable def addresses : Search → List Address :=
  Search.rec (motive := fun _ => List Address) (fun i => [i]) (fun _ _ _ a b => a ++ b)

noncomputable def extent : Search → Box :=
  fun t => Search.casesOn (motive := fun _ => Box) t get (fun b _ _ => b)

noncomputable def valid : Search → Bool :=
  Search.rec (motive := fun _ => Bool) (fun _ => true) fun b l r a c =>
    ((encloses b l.extent && encloses b r.extent) && a) && c

noncomputable def unique (i : Address) (x z : ℕ) : Search → Bool :=
  Search.rec (motive := fun _ => Bool)
    (fun j => (!inside (get j) x z) || decide (i = j))
    (fun b _ _ a c => (!inside b x z) || (a && c))

theorem addresses_fork (b : Box) (l r : Search) :
    addresses (fork b l r) = addresses l ++ addresses r := rfl

theorem valid_fork (b : Box) (l r : Search) :
    valid (fork b l r) =
      (((encloses b l.extent && encloses b r.extent) && valid l) && valid r) := rfl

theorem unique_row (i j : Address) (x z : ℕ) :
    unique i x z (row j) = ((!inside (get j) x z) || decide (i = j)) := rfl

theorem unique_fork (i : Address) (x z : ℕ) (b : Box) (l r : Search) :
    unique i x z (fork b l r) = ((!inside b x z) || (unique i x z l && unique i x z r)) := rfl

variable {t : Search} {i j : Address} {x z : ℕ}

theorem enclosing (ok : t.valid = true) (mem : j ∈ t.addresses)
    (h : Contains (get j) x z) : Contains t.extent x z := by
  induction t with
  | row k =>
    have hj : j = k := List.mem_singleton.mp mem
    subst k
    exact h
  | fork b l r il ir =>
    simp only [valid_fork, Bool.and_eq_true] at ok
    rw [addresses_fork,List.mem_append] at mem
    rcases mem with m|m
    · exact expand ok.1.1.1 (il ok.1.2 m)
    exact expand ok.1.1.2 (ir ok.2 m)

theorem found (ok : t.valid = true) (h : unique i x z t = true)
    (mem : j ∈ t.addresses) (a : Contains (get j) x z) : i = j := by
  induction t with
  | row k =>
    have hj : j = k := List.mem_singleton.mp mem
    subst k
    have yes : inside (get j) x z = true := decide_eq_true a
    simpa only [unique_row,yes,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h
  | fork b l r il ir =>
    have yes : inside b x z = true := decide_eq_true (enclosing ok mem a)
    simp only [valid_fork,Bool.and_eq_true] at ok
    simp only [unique_fork,yes,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    rw [addresses_fork,List.mem_append] at mem
    rcases mem with m|m
    · exact il ok.1.2 h.1 m
    exact ir ok.2 h.2 m

noncomputable def check (t : Search) (i : Address) : Bool :=
  decide (20000000 ≤ bottom i) && unique i (left i) (bottom i) t

theorem private_of_check (ok : t.valid = true) (total : Index.complete [t.addresses] = true)
    (h : check t i = true) : PrivateCorner i := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  intro j a b c d
  have cover : j ∈ t.addresses := by simpa using Index.listed total j
  exact found ok h.2 cover ⟨a,b,c,d⟩

theorem all_corners (ok : t.valid = true) (total : Index.complete [t.addresses] = true)
    (h : (List.finRange 1753).all t.check = true) : ∀ j : Address, PrivateCorner j := by
  intro j
  exact private_of_check ok total (List.all_eq_true.mp h j (List.mem_finRange j))

end Search
end CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.expand
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.Search.enclosing
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.Search.found
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.Search.private_of_check
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.Inventory.Search.all_corners
