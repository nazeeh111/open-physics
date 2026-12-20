import CQC.SeparatedPacking
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expand a homogeneous expression as two lists of products.
The lists are semantic objects, so large constants do not need
to be expanded in the concrete computations. -/
namespace CQC.Packing

abbrev Word := Vec × Vec
abbrev Words := List Word
def joinWord (x y : Word) : Word := (x.1.inc y.1, x.2.inc y.2)

def cross (p q : Words) : Words := p.flatMap (fun x => q.map (joinWord x))

def Formula.terms : Formula → Words × Words
  | .const k => (List.replicate k (zero,zero), [])
  | .atom a b => ([(a,b)], [])
  | .plus a b => (a.terms.1 ++ b.terms.1, a.terms.2 ++ b.terms.2)
  | .minus a b => (a.terms.1 ++ b.terms.2, a.terms.2 ++ b.terms.1)
  | .times a b =>
    (cross a.terms.1 b.terms.1 ++ cross a.terms.2 b.terms.2,
     cross a.terms.1 b.terms.2 ++ cross a.terms.2 b.terms.1)

def same (u : Vec) (p : Words) := ∀ x ∈ p, x.1.inc x.2 = u

lemma sameAppend {u : Vec} {p q : Words} (hp : same u p) (hq : same u q) :
    same u (p ++ q) := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact hp t h
  · exact hq t h

lemma sameCross {u v : Vec} {p q : Words} (hp : same u p) (hq : same v q) :
    same (u.inc v) (cross p q) := by
  intro x hx
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  rw [← hp a ha, ← hq b hb]
  simp only [joinWord, Vec.inc, add_assoc, add_comm, add_left_comm]

theorem terms_shape (f : Formula) (h : f.ok = true) :
    same f.deg f.terms.1 ∧ same f.deg f.terms.2 := by
  induction f with
  | const n =>
    simp only [Formula.deg,Formula.terms,same,List.mem_replicate]
    constructor
    · rintro t ⟨_, rfl⟩
      rfl
    · simp
  | atom a b => simp [Formula.deg,Formula.terms,same]
  | plus a b ia ib =>
    simp only [Formula.ok,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ua,va⟩ := ia h.1.1
    obtain ⟨ub,vb⟩ := ib h.1.2
    rw [← h.2] at ub vb
    exact ⟨sameAppend ua ub, sameAppend va vb⟩
  | minus a b ia ib =>
    simp only [Formula.ok,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ua,va⟩ := ia h.1.1
    obtain ⟨ub,vb⟩ := ib h.1.2
    rw [← h.2] at ub vb
    exact ⟨sameAppend ua vb, sameAppend va ub⟩
  | times a b ia ib =>
    simp only [Formula.ok,Bool.and_eq_true] at h
    obtain ⟨ua,va⟩ := ia h.1
    obtain ⟨ub,vb⟩ := ib h.2
    exact ⟨sameAppend (sameCross ua ub) (sameCross va vb),
      sameAppend (sameCross ua vb) (sameCross va ub)⟩

lemma len_cross (p q : Words) : (cross p q).length = p.length*q.length := by
  unfold cross
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih]
    ring

theorem terms_length (f : Formula) :
    f.terms.1.length + f.terms.2.length = f.weight := by
  induction f with
  | const n => simp [Formula.terms, Formula.weight]
  | atom a b => simp [Formula.terms, Formula.weight]
  | plus a b ia ib =>
    simp only [Formula.terms, Formula.weight,List.length_append]
    omega
  | minus a b ia ib =>
    simp only [Formula.terms, Formula.weight,List.length_append]
    omega
  | times a b ia ib =>
    simp only [Formula.terms, Formula.weight,List.length_append,len_cross,← ia,← ib]
    ring

section Sum
variable {R : Type} [CommSemiring R]

def total (g : Word → R) : Words → R
  | [] => 0
  | t :: p => g t + total g p

theorem total_append (g : Word → R) (p q : Words) :
    total g (p++q) = total g p + total g q := by
  induction p with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,add_assoc]

theorem total_rep (g : Word → R) (n : ℕ) (h : g (zero,zero) = 1) :
    total g (List.replicate n (zero,zero)) = n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [List.replicate_succ,total,h,ih,add_comm]

theorem total_cross (g : Word → R) (p q : Words)
    (h : ∀ x y, g (joinWord x y) = g x*g y) :
    total g (cross p q) = total g p * total g q := by
  have e (x : Word) : total g (q.map (joinWord x)) = g x * total g q := by
    induction q with
    | nil => simp [total]
    | cons y ys ih => simp [total,h,ih,mul_add]
  unfold cross
  induction p with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.flatMap_cons,total_append,ih,e,total,add_mul]

end Sum

def slot (x : Word) := base ^ x.2.tag

theorem tag_inc (u v : Vec) : (u.inc v).tag = u.tag+v.tag := by
  simp only [Vec.tag, Vec.inc]
  ring

theorem slot_cross (p q : Words) :
    total slot (cross p q) = total slot p * total slot q :=
  total_cross _ _ _ (by intro x y; simp only [slot,joinWord,tag_inc,pow_add])

theorem terms_run (f : Formula) :
    total slot f.terms.1 = f.run.1 ∧ total slot f.terms.2 = f.run.2 := by
  have e (n : ℕ) : total slot (List.replicate n (zero,zero)) = n :=
    total_rep _ n (by simp [slot,zero,Vec.tag])
  induction f with
  | const n => simp [Formula.terms,Formula.run,total,e]
  | atom a b => simp [Formula.terms,Formula.run,total,slot]
  | plus a b ia ib =>
    simp only [Formula.terms,Formula.run,total_append,ia.1,ia.2,ib.1,ib.2,and_self]
  | minus a b ia ib =>
    simp only [Formula.terms,Formula.run,total_append,ia.1,ia.2,ib.1,ib.2,and_self]
  | times a b ia ib =>
    simp only [Formula.terms,Formula.run,total_append,slot_cross,ia.1,ia.2,ib.1,ib.2,and_self]

noncomputable section
structure Point where
  w : ℝ
  e : ℝ
  f : ℝ
  t : ℝ

def power (x : Point) (u : Vec) := x.w^u.w * x.e^u.e * x.f^u.f * x.t^u.t
def values (x y : Point) (m : Word) := power x m.1 * power y m.2

def Formula.eval (x y : Point) : Formula → ℝ
  | .const n => n
  | .atom l r => values x y (l,r)
  | .plus a b => a.eval x y + b.eval x y
  | .minus a b => a.eval x y - b.eval x y
  | .times a b => a.eval x y * b.eval x y

theorem values_cross (x y : Point) (p q : Words) :
    total (values x y) (cross p q) = total (values x y) p * total (values x y) q := by
  apply total_cross
  intro a b
  simp only [joinWord,values,power,Vec.inc,pow_add]
  ring

theorem terms_eval (x y : Point) (f : Formula) :
    f.eval x y = total (values x y) f.terms.1 - total (values x y) f.terms.2 := by
  have h : values x y (zero,zero) = 1 := by simp [values,power,zero]
  induction f with
  | const n => simp [Formula.terms,Formula.eval,total,total_rep _ _ h]
  | atom a b => simp [Formula.terms,Formula.eval,total]
  | plus a b ia ib =>
    simp only [Formula.terms,Formula.eval,total_append,ia,ib]
    ring
  | minus a b ia ib =>
    simp only [Formula.terms,Formula.eval,total_append,ia,ib]
    ring
  | times a b ia ib =>
    simp only [Formula.terms,Formula.eval,total_append,values_cross,ia,ib]
    ring

end
end CQC.Packing
