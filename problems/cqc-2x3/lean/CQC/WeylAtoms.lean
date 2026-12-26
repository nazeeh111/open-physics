import CQC.WeylCap
import CQC.GramNetwork

/-! The fifteen commuting indeterminates for qutrit Gram certificates. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

inductive Atom
| p (i : Index)
| f (b : B)
| g (b : B)
deriving DecidableEq, Repr

def Atom.which : Atom → Fin 15
  | p i => ⟨i.1.val + 3*i.2.val,by have := i.1.isLt;have := i.2.isLt;unfold B at *;omega⟩
  | f j => ⟨9 + j.val,by have := j.isLt;unfold B at *;omega⟩
  | g j => ⟨12 + j.val,by have := j.isLt;unfold B at *;omega⟩

def fromNumber (j : Fin 15) : Atom :=
  let a : B := ⟨j.val%3,Nat.mod_lt _ (by decide)⟩
  let b : B := ⟨(j.val/3)%3,Nat.mod_lt _ (by decide)⟩
  if j.val < 9 then .p (a,b) else if j.val < 12 then .f a else .g a

theorem from_which (t : Atom) : fromNumber t.which = t := by
  cases t <;> rename_i i <;> revert i <;> decide

def Atom.loc : Atom → Index
  | p i => i
  | f j => (j,0)
  | g j => (0,j)

def Atom.negate : Atom → Atom
  | p i => p (-i)
  | f j => f (-j)
  | g j => g (-j)

def Atom.turn (s : Signs) : Atom → Atom
  | p i => p (s.flip i)
  | f j => f (s.l*j)
  | g j => g (s.r*j)

/-- The two independent spectral scales used in the cap files. -/
structure Units where
  first : ℝ
  second : ℝ

def Units.atAtom (a : Units) (w : Coeffs) : Atom → ℂ
  | .p i => w.p i
  | .f j => (a.first:ℂ)*w.f j
  | .g j => (a.second:ℂ)*w.g j

theorem Units.star_at (a : Units) {w : Coeffs} (h : w.symmetric) (u : Atom) :
    a.atAtom w u.negate = conj (a.atAtom w u) := by
  cases u <;> simp only [Atom.negate,atAtom,h.1,h.2.1,h.2.2,map_mul,Complex.conj_ofReal]

theorem Units.turn_at (a : Units) (w : Coeffs) (s : Signs) (u : Atom) :
    a.atAtom w (u.turn s) = a.atAtom (s.act w) u := by
  cases u <;> rfl

theorem Units.shift_at (a : Units) (w : Coeffs) (v : Index) (u : Atom) :
    a.atAtom (w.rotate v) u = phase (frequency v u.loc) * a.atAtom w u := by
  cases u <;> simp only [atAtom,Atom.loc,Coeffs.rotate,frequency,mul_zero,add_zero,zero_add] <;> ring

def Units.monomial (a : Units) (w : Coeffs) (l : List Atom) :=
  (l.map (a.atAtom w)).prod

theorem Units.mul_monomial (a : Units) (w : Coeffs) (l k : List Atom) :
    a.monomial w (l++k) = a.monomial w l * a.monomial w k := by
  simp only [monomial,List.map_append,List.prod_append]

theorem Units.star_monomial (a : Units) {w : Coeffs} (h : w.symmetric) (l : List Atom) :
    a.monomial w (l.map Atom.negate) = conj (a.monomial w l) := by
  induction l with
  | nil => simp [monomial]
  | cons i l ih =>
    simp only [monomial,List.map_cons,List.prod_cons,map_mul] at ih ⊢
    rw [ih,a.star_at h]

end CQC.Cover.Weyl
end

/-! A carry-free exponent index for every monomial in the identities. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

def letterKey (a : Atom) : ℕ := 1 <<< (4 * a.which.val)
def key (t : List Atom) := (t.map letterKey).sum
def multiplicity (t : List Atom) (i : Fin 15) : ℕ :=
  (t.map (fun a => if i = a.which then 1 else 0)).sum

def Units.applyKey (u : Units) (w : Coeffs) (k : ℕ) :=
  ∏ i : Fin 15, u.atAtom w (fromNumber i) ^ word 4 k i

theorem key_append (l r : List Atom) : key (l++r) = key l + key r := by
  rw [key,key,key,List.map_append,List.sum_append]

theorem letterKey_code (a : Atom) :
    (letterKey a : ℤ) = code (2^4) (fun i : Fin 15 => if i = a.which then 1 else 0) := by
  rw [letterKey,Nat.shiftLeft_eq,one_mul,pow_mul]
  simp only [code,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  push_cast
  rfl

theorem key_code (t : List Atom) :
    (key t : ℤ) = code (2^4) (fun i : Fin 15 => (multiplicity t i:ℤ)) := by
  induction t with
  | nil => simp [key,code,multiplicity]
  | cons a t ih =>
    change ((letterKey a + key t:ℕ):ℤ) = _
    rw [Int.natCast_add,letterKey_code,ih,← code_add]
    apply congrArg (code _)
    funext i
    simp [multiplicity]

theorem occurrences (t : List Atom) (i : Fin 15) : multiplicity t i ≤ t.length := by
  induction t with
  | nil => simp [multiplicity]
  | cons x t ih =>
    simp only [multiplicity,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    split <;> omega

theorem key_digits {t : List Atom} (h : t.length ≤ 15) :
    key t < 2^60 ∧ ∀ i : Fin 15, word 4 (key t) i = multiplicity t i := by
  have hm (i : Fin 15) : 0 ≤ (multiplicity t i:ℤ) ∧ (multiplicity t i:ℤ) < 2^4 := by
    have ht := (occurrences t i).trans h
    exact ⟨Int.ofNat_nonneg _,by omega⟩
  have hh := read_back (w := 4) hm (key_code t)
  exact ⟨hh.1,fun i => Int.ofNat_inj.mp (hh.2 i)⟩

theorem Units.monomial_prod (u : Units) (w : Coeffs) (t : List Atom) :
    (∏ i : Fin 15, u.atAtom w (fromNumber i)^multiplicity t i) = u.monomial w t := by
  induction t with
  | nil => simp [monomial,multiplicity]
  | cons a t ih =>
    have ha (i : Fin 15) : multiplicity (a::t) i = (if i = a.which then 1 else 0) + multiplicity t i :=
      rfl
    simp only [ha,pow_add,prod_mul_distrib,ih]
    have e (i : Fin 15) : u.atAtom w (fromNumber i) ^ (if i = a.which then 1 else 0 : ℕ) =
        if i = a.which then u.atAtom w (fromNumber i) else 1 := by split <;> simp
    simp only [e,prod_ite_eq',mem_univ,if_true,from_which,monomial,List.map_cons,List.prod_cons]

theorem Units.read_key (u : Units) (w : Coeffs) {t : List Atom} (h : t.length ≤ 15) :
    u.applyKey w (key t) = u.monomial w t := by
  simp only [applyKey,(key_digits h).2]
  exact u.monomial_prod _ _

end CQC.Cover.Weyl
end

/-! Averaging kills nonzero charges and identifies exactly the four signed evaluations. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

def charge (l : List Atom) : Index := (l.map Atom.loc).sum

def renamed (i j : Bool) (l : List Atom) := l.map (Atom.turn (signs i j))

theorem loc_turn (s : Signs) (x : Atom) : (x.turn s).loc = s.flip x.loc := by
  cases x <;> simp [Atom.turn,Atom.loc,Signs.flip]

theorem charge_renamed (i j : Bool) (l : List Atom) :
    charge (renamed i j l) = (signs i j).flip (charge l) := by
  unfold charge renamed
  rw [← Signs.flip_sum]
  simp only [List.map_map,Function.comp_def,loc_turn]

theorem Units.monomial_shift (a : Units) (w : Coeffs) (v : Index) (l : List Atom) :
    a.monomial (w.rotate v) l = phase (frequency v (charge l)) * a.monomial w l := by
  induction l with
  | nil => simp [charge,monomial,frequency]
  | cons u l ih =>
    simp only [monomial,charge,List.map_cons,List.prod_cons,List.sum_cons] at ih ⊢
    rw [a.shift_at,ih,frequency_add,phase_add]
    ring

theorem Units.monomial_turn (a : Units) (w : Coeffs) (i j : Bool) (l : List Atom) :
    a.monomial ((signs i j).act w) l = a.monomial w (renamed i j l) := by
  simp only [monomial,renamed,List.map_map,Function.comp_def,a.turn_at]

def Units.orbit (a : Units) (w : Coeffs) (l : List Atom) :=
  if charge l = 0 then ∑ i : Bool, ∑ j : Bool, a.monomial w (renamed i j l) else 0

theorem Units.monomial_orbit (a : Units) (w : Coeffs) (l : List Atom) :
    orbitSum (fun w' => a.monomial w' l) w = 9*a.orbit w l := by
  simp only [orbitSum,monomial_shift,← sum_mul,phase_average,monomial_turn,orbit]
  by_cases e : charge l = 0
  · simp only [if_pos e,mul_sum]
  simp [e]

def polarity (i : Bool) : B := if i then -1 else 1

theorem polarity_mul (i k : Bool) : polarity k * polarity i = polarity (i ^^ k) := by
  cases i <;> cases k <;> decide

theorem turn_twice (i j k l : Bool) (x : Atom) :
    (x.turn (signs i j)).turn (signs k l) = x.turn (signs (i ^^ k) (j ^^ l)) := by
  have hu (t : B) : polarity k*(polarity i*t) = polarity (i ^^ k)*t := by
    rw [← mul_assoc,polarity_mul]
  have hv (t : B) : polarity l*(polarity j*t) = polarity (j ^^ l)*t := by
    rw [← mul_assoc,polarity_mul]
  simp only [polarity] at hu hv
  cases x <;> simp only [Atom.turn,signs,Signs.flip,hu,hv]

theorem renamed_twice (i j k l : Bool) (t : List Atom) :
    renamed k l (renamed i j t) = renamed (i ^^ k) (j ^^ l) t := by
  simp only [renamed,List.map_map,Function.comp_def,turn_twice]

theorem xor_sum (i : Bool) (f : Bool → ℂ) : ∑ k : Bool, f (i ^^ k) = ∑ k : Bool, f k := by
  cases i <;> simp [Fintype.sum_bool,add_comm]

theorem Units.orbit_renamed (a : Units) (w : Coeffs) (i j : Bool) (t : List Atom) :
    a.orbit w (renamed i j t) = a.orbit w t := by
  simp only [orbit,charge_renamed,Signs.flip_zero_iff,renamed_twice]
  split
  · rw [xor_sum i (fun k => ∑ l : Bool, a.monomial w (renamed k (j ^^ l) t))]
    apply sum_congr rfl
    intro k _
    exact xor_sum j (fun l => a.monomial w (renamed k l t))
  · rfl

end CQC.Cover.Weyl
end

/-! Renumbering the Fourier variables preserves the averaged functional on every exponent table. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

def reflected (i j : Bool) (q : Fin 15) := ((fromNumber q).turn (signs i j)).which

theorem reflected_twice (i j : Bool) (q : Fin 15) : reflected i j (reflected i j q) = q := by
  revert i j q
  decide +kernel

def changeOrder (i j : Bool) : Fin 15 ≃ Fin 15 :=
  ⟨reflected i j,reflected i j,reflected_twice i j,reflected_twice i j⟩

theorem Units.apply_reflected (u : Units) (w : Coeffs) (i j : Bool) {x y : ℕ}
    (e : ∀ t : Fin 15, word 4 y t = word 4 x (reflected i j t)) :
    u.applyKey w y = u.applyKey ((signs i j).act w) x := by
  unfold applyKey
  apply prod_equiv (changeOrder i j) (by simp)
  intro t _
  change _ = (u.atAtom _ (fromNumber (reflected i j t)))^_
  rw [← u.turn_at,e]
  have he : ∀ a : Fin 15,
      (fromNumber (reflected i j a)).turn (signs i j) = fromNumber a := by
    clear e
    revert i j
    decide +kernel
  rw [he]
  rfl

theorem Signs.move_rotation (s : Signs) (w : Coeffs) (u : Index) :
    s.act (w.rotate u) = (s.act w).rotate (s.flip u) := by
  have hf (v : Index) : frequency u (s.flip v) = frequency (s.flip u) v := by
    simp only [frequency,Signs.flip]
    ring
  have h1 (j : B) : u.1*(s.l*j) = s.l*u.1*j := by ring
  have h2 (j : B) : u.2*(s.r*j) = s.r*u.2*j := by ring
  simp only [Signs.act,Coeffs.rotate,hf,h1,h2]
  rfl

theorem signs_comp (i j k l : Bool) (w : Coeffs) :
    (signs i j).act ((signs k l).act w) = (signs (i ^^ k) (j ^^ l)).act w := by
  have h1 (t : B) : polarity k*(polarity i*t) = polarity (i ^^ k)*t := by
    rw [← mul_assoc,polarity_mul]
  have h2 (t : B) : polarity l*(polarity j*t) = polarity (j ^^ l)*t := by
    rw [← mul_assoc,polarity_mul]
  simp only [polarity] at h1 h2
  simp only [Signs.act,Signs.flip,signs,h1,h2]

theorem Signs.sum_flip (s : Signs) (f : Index → ℂ) : ∑ u, f (s.flip u) = ∑ u, f u := by
  let e : Index ≃ Index := ⟨s.flip,s.flip,s.flip_twice,s.flip_twice⟩
  exact Equiv.sum_comp e f

theorem orbit_act (f : Coeffs → ℂ) (i j : Bool) (w : Coeffs) :
    orbitSum (fun v => f ((signs i j).act v)) w = orbitSum f w := by
  simp only [orbitSum,Signs.move_rotation,signs_comp]
  have h (a b : Bool) : (∑ v : Index, f (((signs a b).act w).rotate ((signs i j).flip v))) =
      ∑ v : Index, f (((signs a b).act w).rotate v) :=
    (signs i j).sum_flip (fun v => f (((signs a b).act w).rotate v))
  simp only [h]
  let g (a b : Bool) := ∑ v : Index, f (((signs a b).act w).rotate v)
  rw [xor_sum i (fun a => ∑ b : Bool, g a (j ^^ b))]
  exact sum_congr rfl (fun a _ => xor_sum j (g a))

def Units.functional (u : Units) (w : Coeffs) (k : ℕ) :=
  orbitSum (fun v => u.applyKey v k) w

theorem Units.functional_turn (u : Units) (w : Coeffs) (i j : Bool) {x y : ℕ}
    (e : ∀ t : Fin 15, word 4 y t = word 4 x (reflected i j t)) :
    u.functional w y = u.functional w x := by
  unfold functional
  simp_rw [fun v => u.apply_reflected v i j e]
  exact orbit_act (fun v => u.applyKey v x) i j w

theorem Units.functional_key (u : Units) (w : Coeffs) {t : List Atom} (h : t.length ≤ 15) :
    u.functional w (key t) = 9*u.orbit w t := by
  unfold functional
  simp_rw [fun v => u.read_key v h]
  exact u.monomial_orbit _ _

end CQC.Cover.Weyl
end
