import CQC.WeylAtoms
import CQC.GramTables
import CQC.GramPlan

/-! The averaged complex monomial functional is compatible with either reflection in each packed slot. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

theorem Units.respects (u : Units) (w : Coeffs) : Respect (u.functional w) := by
  constructor
  · intro x
    rw [contribution,contribution,amount_left]
    congr 1
    apply u.functional_turn w true false
    intro t
    have h : ∀ j : Fin 15, leftRow j = (reflected true false j).val := by decide +kernel
    rw [word_label,word_label,coordinate_left,h]
  intro x
  rw [contribution,contribution,amount_right]
  congr 1
  apply u.functional_turn w false true
  intro t
  have h : ∀ j : Fin 15, rightRow j = (reflected false true j).val := by decide +kernel
  rw [word_label,word_label,coordinate_right,h]

def pairLabel (a b : List Atom) := key (a.map Atom.negate) + key b

theorem Units.key_product (u : Units) (w : Coeffs) (a b : List Atom)
    (hs : a.length+b.length ≤ 15) :
    u.functional w (pairLabel a b) =
      orbitSum (fun v => u.monomial v (a.map Atom.negate) * u.monomial v b) w := by
  rw [pairLabel,← key_append]
  have he : ((a.map Atom.negate)++b).length ≤ 15 := by simpa using hs
  simp only [functional,u.read_key _ he,mul_monomial]

theorem orbit_add (f g : Coeffs → ℂ) (w : Coeffs) :
    orbitSum (fun v => f v + g v) w = orbitSum f w + orbitSum g w := by
  simp only [orbitSum,sum_add_distrib]

theorem orbit_mul (r : ℂ) (f : Coeffs → ℂ) (w : Coeffs) :
    orbitSum (fun v => r*f v) w = r*orbitSum f w := by
  simp only [orbitSum,mul_sum]

theorem orbit_sum {n : ℕ} (f : Fin n → Coeffs → ℂ) (w : Coeffs) :
    orbitSum (fun v => ∑ i, f i v) w = ∑ i, orbitSum (f i) w := by
  unfold orbitSum
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_comm

theorem orbit_real (f : Coeffs → ℂ) {w : Coeffs} (h : Hypotheses w)
    (hf : ∀ v, Hypotheses v → 0 ≤ (f v).re) : 0 ≤ (orbitSum f w).re := by
  simp only [orbitSum,Complex.re_sum]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
    sum_nonneg (fun _ _ => hf _ (move_ok _ _ h))))

end CQC.Cover.Weyl
end

/-! Every short list of monomials yields an admissible positive summand. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

abbrev Words := List (List Atom)

def leftCode (t : List Atom) := key (t.map Atom.negate)

def ordinary (z : Words) (x : ℕ) (k : ℤ) :=
  matrixBatch z.length x k
    (collect (stripe width z.length) (z.map leftCode))
    (collect width (z.map key))

theorem map_code {α : Type} (s : ℕ) (z : List α) (f : α → ℕ) :
    (collect s (z.map f):ℤ) = addressCode s (fun i => f (z.get i)) := by
  induction z with
  | nil => simp [collect,addressCode,code]
  | cons a l ih =>
    rw [List.map_cons,collect,Nat.shiftLeft_eq,Int.natCast_add,Int.natCast_mul,ih,
      Int.natCast_pow,show ((2:ℕ):ℤ) = 2 by rfl,mul_comm]
    exact (code_succ (2^s) (fun i => (f ((a::l).get i):ℤ))).symm

def short (z : Words) := z.all (fun t => decide (t.length ≤ 7))

theorem ordinary_eval (u : Units) (w : Coeffs) {z : Words} (hz : short z = true)
    {x : ℕ} (h : reduceOK z.length x = true) {k : ℤ} (hk : light k) :
    (ordinary z x k).eval (u.functional w) =
      (k:ℂ)*orbitSum (fun v =>
        ∑ i, ∑ j, (reduced z.length x i j:ℂ) *
          (u.monomial v ((z.get i).map Atom.negate) * u.monomial v (z.get j))) w := by
  simp only [short,List.all_eq_true,decide_eq_true_eq] at hz
  have ht (i : Fin z.length) : (z.get i).length ≤ 7 := hz _ (List.get_mem _ _)
  have ha (i : Fin z.length) : leftCode (z.get i) < 2^63 :=
    (key_digits (t := (z.get i).map Atom.negate) (by rw [List.length_map]; exact (ht i).trans (by decide))).1.trans_le (by decide +kernel)
  have hb (i : Fin z.length) : key (z.get i) < 2^63 :=
    (key_digits ((ht i).trans (by decide))).1.trans_le (by decide +kernel)
  rw [ordinary,matrix_eval h hk _ _ (map_code _ z leftCode) (map_code _ z key) ha hb]
  congr 1
  rw [orbit_sum (fun i v => ∑ j, (reduced z.length x i j:ℂ) *
    (u.monomial v ((z.get i).map Atom.negate) * u.monomial v (z.get j)))]
  apply sum_congr rfl
  intro i _
  rw [orbit_sum (fun j v => (reduced z.length x i j:ℂ) *
    (u.monomial v ((z.get i).map Atom.negate) * u.monomial v (z.get j)))]
  apply sum_congr rfl
  intro j _
  rw [orbit_mul]
  congr 1
  exact u.key_product w _ _ (by have := ht i;have := ht j;omega)

theorem ordinary_positive (u : Units) {w : Coeffs} (hw : Hypotheses w)
    {z : Words} (hz : short z = true) {x : ℕ} (h : reduceOK z.length x = true)
    (p : ∀ y, 0 ≤ value (decoded z.length x) y) {k : ℤ} (hk : light k) (hn : 0 ≤ k) :
    0 ≤ ((ordinary z x k).eval (u.functional w)).re := by
  rw [ordinary_eval u w hz h hk,← orbit_mul]
  apply orbit_real _ hw
  intro v hv
  have hp := reduced_positive h p (fun i => u.monomial v (z.get i))
  rw [value_complex] at hp
  simp only [u.star_monomial hv.1,Complex.mul_re (k:ℂ),Complex.intCast_re,Complex.intCast_im,
    zero_mul,sub_zero]
  exact mul_nonneg (by exact_mod_cast hn) hp

end CQC.Cover.Weyl
end

/-! Checking collection by an exact zero sum. A stored remainder has the opposite sign. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

def Nonpositive (u : Units) (p : Batch) :=
  ∀ w, Hypotheses w → (p.eval (u.functional w)).re ≤ 0

def Nonnegative (u : Units) (p : Batch) :=
  ∀ w, Hypotheses w → 0 ≤ (p.eval (u.functional w)).re

theorem Nonpositive.merge {u : Units} {p q : Batch} (hp : Nonpositive u p) (hq : Nonpositive u q) :
    Nonpositive u (p.merge q) := by
  intro w hw
  rw [Batch.eval_merge,Complex.add_re]
  exact add_nonpos (hp w hw) (hq w hw)

theorem Nonnegative.merge {u : Units} {p q : Batch} (hp : Nonnegative u p) (hq : Nonnegative u q) :
    Nonnegative u (p.merge q) := by
  intro w hw
  rw [Batch.eval_merge,Complex.add_re]
  exact add_nonneg (hp w hw) (hq w hw)

theorem trace_transfer {u : Units} {p r : Batch} {q : Plan} {n : ℕ}
    (h : q.proves p r n = true) (w : Coeffs) :
    (p.eval (u.functional w)).re + (r.eval (u.functional w)).re = 0 := by
  rw [← Complex.add_re,q.agreement h (u.respects w),Complex.zero_re]

theorem Nonnegative.transfer {u : Units} {p r : Batch} {q : Plan} {n : ℕ}
    (hp : Nonnegative u p) (h : q.proves p r n = true) : Nonpositive u r := by
  intro w hw
  have e := trace_transfer (u := u) h w
  linarith only [e,hp w hw]

theorem Nonpositive.transfer {u : Units} {p r : Batch} {q : Plan} {n : ℕ}
    (hp : Nonpositive u p) (h : q.proves p r n = true) : Nonnegative u r := by
  intro w hw
  have e := trace_transfer (u := u) h w
  linarith only [e,hp w hw]

theorem negative_ordinary (u : Units) {z : Words} (hz : short z = true) {x : ℕ}
    (hx : reduceOK z.length x = true) (hp : ∀ y, 0 ≤ value (decoded z.length x) y)
    {k : ℤ} (hk : light k) (hn : 0 ≤ k) {q : Plan} {r : Batch} {n : ℕ}
    (hv : q.proves (ordinary z x k) r n = true) : Nonpositive u r :=
  Nonnegative.transfer (fun _ hw => ordinary_positive u hw hz hx hp hk hn) hv

end CQC.Cover.Weyl
end
