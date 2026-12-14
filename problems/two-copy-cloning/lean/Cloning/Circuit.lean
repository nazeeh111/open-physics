import Cloning.Cubic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-! # A two-copy cloning circuit with one private qubit on each side

We use the three classes of the Patel strategy. The completion at 000 and
100 is the one in Cloning.Permutation. Here the addresses are tuples of
qubits throughout. We verify every row of the actual Bell contractions
and construct a nonzero input vector. -/

namespace Cloning.Circuit

abbrev Bit := Fin 2
abbrev Pair := Bit × Bit
abbrev Local := Bit × Bit × Bit
abbrev Index := Pair × Local × Local
abbrev Free := Bit × Bit × Bit × Bit

def flip (u : Local) : Local := (u.2.1, u.1, u.2.2)

/-- Inverse response at the first mixed site. -/
def g (u : Local) : Local :=
  if u = (0,0,0) then (1,1,1)
  else if u = (1,1,1) then (0,1,1)
  else if u = (0,1,1) then (1,0,0)
  else if u = (1,0,0) then (0,0,0)
  else u

def gate (x : Pair) (u : Local) : Local :=
  if x = (0,1) then g u
  else if x = (1,0) then flip (g (flip u))
  else u

def unGate (x : Pair) (u : Local) := gate x (gate x (gate x u))

set_option maxRecDepth 8000 in
theorem undo : ∀ (x : Pair) (u : Local),
    gate x (unGate x u) = u ∧ unGate x (gate x u) = u := by
  decide +kernel

def localPerm (x : Pair) : Equiv.Perm Local where
  toFun := gate x
  invFun := unGate x
  left_inv u := (undo x u).2
  right_inv u := (undo x u).1

def swap (x : Pair) : Pair := (x.2, x.1)

def perm (x : Pair) : Equiv.Perm Index :=
  Equiv.prodCongr (Equiv.refl Pair) (Equiv.prodCongr (localPerm x) (localPerm (swap x)))

def sel (b r c : Bit) : Bit := if b = 0 then r else c

/-- For each referee address and four residual bits, insert the two
tested bits in their prescribed output positions. -/
def insert (x r : Pair) (u : Free) : Local × Local :=
  ((sel x.1 r.1 u.1, sel x.2 r.2 u.2.1, u.2.2.1),
   (sel x.1 u.1 r.1, sel x.2 u.2.1 r.2, u.2.2.2))

def rest (x : Pair) (i : Index) : Free :=
  let a := i.2.1
  let b := i.2.2
  (sel x.1 b.1 a.1, sel x.2 b.2.1 a.2.1, a.2.2, b.2.2)

def good (x : Pair) (i : Index) : Bool :=
  let a := i.2.1
  let b := i.2.2
  (sel x.1 a.1 b.1 == i.1.1) && (sel x.2 a.2.1 b.2.1 == i.1.2)

/-- Each class consists of exactly the rows with the indicated
positive coefficient. Class zero means the coefficient is zero. -/
def cls (x : Pair) (u : Free) : Nat :=
  if u = (1,1,1,1) ∧ x.1 ≠ x.2 then 1
  else if u = (0,0,1,1) ∨ u = (1,1,0,0) then (if x.1 = x.2 then 2 else 3)
  else 0

def pre (x : Pair) (i : Index) : Nat :=
  let j := (perm x).symm i
  if good x j then cls x (rest x j) else 0

def occ (i : Index) (c : Nat) : Nat :=
  (if pre (0,0) i = c then 1 else 0) + (if pre (0,1) i = c then 1 else 0) +
  (if pre (1,0) i = c then 1 else 0) + (if pre (1,1) i = c then 1 else 0)

def sample (x : Pair) (u : Free) (r : Pair) : Index := perm x (r, insert x r u)

def count (x : Pair) (u : Free) (c : Nat) : Nat :=
  occ (sample x u (0,0)) c + occ (sample x u (0,1)) c +
  occ (sample x u (1,0)) c + occ (sample x u (1,1)) c

def target : Nat → Nat × Nat × Nat
  | 1 => (4,0,2)
  | 2 => (0,5,4)
  | 3 => (1,4,5)
  | _ => (0,0,0)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
theorem counts : ∀ (x : Pair) (u : Free),
    (count x u 1, count x u 2, count x u 3) = target (cls x u) := by
  decide +kernel

theorem four {R : Type*} [AddCommMonoid R] (f : Pair → R) :
    ∑ x, f x = f (0,0) + f (0,1) + f (1,0) + f (1,1) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

noncomputable section

def weight (s : ℝ) (c : Nat) : ℝ :=
  (if c = 1 then 2*(s-1) else 0) + (if c = 2 then 4*s else 0) +
  (if c = 3 then s*(s-1) else 0)

def amp (s : ℝ) (i : Index) : ℝ := ∑ x, weight s (pre x i)

theorem amplitude (s : ℝ) (i : Index) :
    amp s i = occ i 1 * (2*(s-1)) + occ i 2 * (4*s) + occ i 3 * (s*(s-1)) := by
  unfold amp weight occ
  rw [four]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    add_mul, ite_mul, one_mul, zero_mul]
  ring

theorem nonzero {s : ℝ} (h : Root s) : ∃ i, amp s i ≠ 0 := by
  let i := sample (0,1) (1,1,1,1) (0,1)
  have t : (occ i 1, occ i 2, occ i 3) = (1,0,0) := by decide +kernel
  obtain ⟨t1,t2,t3⟩ := Prod.mk.inj t |>.imp_right Prod.mk.inj
  refine ⟨i, ?_⟩
  rw [amplitude,t1,t2,t3]
  norm_num
  linarith [h.lo]

theorem contraction {s : ℝ} (h : Root s) (x : Pair) (u : Free) :
    ∑ r, amp s (sample x u r) = (s+4) * weight s (cls x u) := by
  have form : ∑ r, amp s (sample x u r) =
      count x u 1 * (2*(s-1)) + count x u 2 * (4*s) + count x u 3 * (s*(s-1)) := by
    rw [four]
    simp only [amplitude, count, Nat.cast_add]
    ring
  rw [form]
  have hc := counts x u
  generalize cls x u = n at hc ⊢
  have e : n = 1 ∨ n = 2 ∨ n = 3 ∨ (n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3) := by omega
  rcases e with rfl | rfl | rfl | ⟨h1,h2,h3⟩
  · rw [target] at hc
    obtain ⟨p,q,r⟩ := Prod.mk.inj hc |>.imp_right Prod.mk.inj
    rw [p,q,r]
    norm_num [weight]
    ring
  · rw [target] at hc
    obtain ⟨p,q,r⟩ := Prod.mk.inj hc |>.imp_right Prod.mk.inj
    rw [p,q,r]
    norm_num [weight]
    ring
  · rw [target] at hc
    obtain ⟨p,q,r⟩ := Prod.mk.inj hc |>.imp_right Prod.mk.inj
    rw [p,q,r]
    norm_num [weight]
    linarith only [show s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0 from h.zero]
  · have hz : target n = (0,0,0) := by
      cases n with
      | zero => rfl
      | succ a =>
        cases a with
        | zero => contradiction
        | succ b =>
          cases b with
          | zero => contradiction
          | succ c =>
            cases c with
            | zero => contradiction
            | succ d => rfl
    rw [hz] at hc
    obtain ⟨p,q,r⟩ := Prod.mk.inj hc |>.imp_right Prod.mk.inj
    simp [p,q,r,weight,h1,h2,h3]

end
end Cloning.Circuit
