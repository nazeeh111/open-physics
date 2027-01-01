import CQC.GramPacked
import CQC.MovingKeys

/-!
Arithmetic on 21 independent blocks of 192 bits. The checks below work
on ordinary natural numbers. A mask is only an overflow guard. Correctness
also uses the signed congruence and a separate bound for each coefficient.
In particular a carry out of one block cannot change a neighbour unnoticed.
-/
noncomputable section
namespace CQC.Cover.Grid.Lanes
open CQC.Cover.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

abbrev Digits := Fin 21 → ℤ
noncomputable def full : ℕ := (2^192)^21
noncomputable def row (k : ℕ) := repeatWord 192 21 k
noncomputable def slice (x k d : ℕ) := (x >>> k) &&& row (2^d-1)

def Holds (x : ℕ) (a : Digits) :=
  (x : ℤ) = code (2^192) a ∧ ∀ i, 0 ≤ a i ∧ a i < 2^192

variable {x y d k : ℕ} {a b : Digits}

theorem Holds.read (h : Holds x a) (i : Fin 21) :
    (word 192 x i : ℤ) = a i :=
  (read_back (w:=192) h.2 h.1).2 i

theorem Holds.bound (h : Holds x a) : x < full :=
  (read_back (w:=192) h.2 h.1).1

theorem of_words (hx : x < full) (h : ∀ i : Fin 21, (word 192 x i : ℤ) = a i) :
    Holds x a := by
  have eq : contents 192 21 x = a := funext h
  rw [← eq]
  exact ⟨(exact_contents (w:=192) (n:=21) hx).symm,bounded_contents⟩

theorem repeated {j : ℕ} (h : j < 2^192) : Holds (row j) (fun _ => j) := by
  have p := pattern (w:=192) (by decide) h 21
  exact of_words p.1 p.2

theorem word_and (x y : ℕ) (i : Fin 21) :
    word 192 (x &&& y) i = word 192 x i &&& word 192 y i := by
  unfold word
  rw [Nat.shiftRight_and_distrib,Nat.shiftLeft_eq,one_mul,Nat.and_mod_two_pow]

theorem Holds.intersect (hx : Holds x a) (hy : Holds y b) :
    Holds (x &&& y) (fun i => ((a i).toNat &&& (b i).toNat : ℕ)) := by
  refine of_words (lt_of_le_of_lt Nat.and_le_right hy.bound) ?_
  intro i
  rw [word_and,← hx.read,← hy.read]
  rfl

theorem low_after_shift (v k d : ℕ) (h : k+d ≤ 192) :
    (v >>> k) % 2^d = (v % 2^192 / 2^k) % 2^d := by
  have e : 2^192 = 2^k * 2^(192-k) := by
    rw [← pow_add,Nat.add_sub_of_le (show k ≤ 192 by omega)]
  rw [Nat.shiftRight_eq_div_pow,e,Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : d ≤ 192-k))]

theorem slice_word (i : Fin 21) (h : k+d ≤ 192) :
    word 192 (slice x k d) i = (word 192 x i / 2^k) % 2^d := by
  have e : 2^d ≤ (2:ℕ)^192 := Nat.pow_le_pow_right (by decide) (by omega)
  have hk : 2^d-1 < (2:ℕ)^192 := by omega
  have r : word 192 (row (2^d-1)) i = 2^d-1 := by
    exact_mod_cast (repeated hk).read i
  rw [slice,word_and,r,Nat.and_two_pow_sub_one_eq_mod]
  unfold word
  rw [Nat.shiftLeft_eq,one_mul,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : d ≤ 192)),
      ← Nat.shiftRight_add,Nat.add_comm k,Nat.shiftRight_add,low_after_shift _ _ _ h]

theorem Holds.slice_eq (hx : Holds x a) (h : k+d ≤ 192) :
    Holds (slice x k d) (fun i => a i / (2:ℤ)^k % (2:ℤ)^d) := by
  have e : 2^d ≤ (2:ℕ)^192 := Nat.pow_le_pow_right (by decide) (by omega)
  have hk : 2^d-1 < (2:ℕ)^192 := by omega
  refine of_words (lt_of_le_of_lt Nat.and_le_right (repeated hk).bound) ?_
  intro i
  rw [slice_word i h,← hx.read]
  push_cast
  rfl

/-- Signed coefficients can be recovered from the modular evaluation even
if they have both signs. Here the code difference is a multiple of the full
modulus and its absolute value is strictly smaller than that modulus. -/
theorem recover (h : (x:ℤ) ≡ code (2^192) a [ZMOD (full:ℤ)])
    (bound : ∀ i, |a i| ≤ 2^188) (hd : d ≤ 136)
    (ok : x &&& row (2^d-1) = x) :
    Holds x a ∧ ∀ i, a i < 2^d := by
  have hk : 2^d ≤ (2:ℕ)^136 := Nat.pow_le_pow_right (by decide) hd
  have low := extract_mask (w:=192) (n:=21) (k:=2^d-1) (by decide) (by omega) ok
  have hsmall (i : Fin 21) : contents 192 21 x i < (2:ℤ)^d := by
    have ht : word 192 x i ≤ 2^d-1 := Int.ofNat_le.mp (low.2 i).2
    have he : word 192 x i < 2^d := by
      have : 0 < (2:ℕ)^d := by positivity
      omega
    unfold contents
    exact_mod_cast he
  have hlim : (2:ℤ)^d ≤ (2:ℤ)^136 := by exact_mod_cast hk
  have delta : ∀ i, |contents 192 21 x i-a i| < (2:ℤ)^192 := by
    intro i
    have h1 := (low.2 i).1
    have h2 := (hsmall i).trans_le hlim
    have h3 := abs_le.mp (bound i)
    rw [abs_lt]
    constructor <;> omega
  have tiny := abs_code (pos_base 192) delta
  rw [code_sub,low.1] at tiny
  have pos : (0:ℤ) < full := by decide
  have abslt : |(x:ℤ) - code (2^192) a| < |(full:ℤ)| := by
    rw [abs_of_pos pos,full]
    push_cast
    exact tiny
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h.symm.dvd
    (show ((x:ℤ) - code (2^192) a).natAbs < (full:ℤ).natAbs by
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at abslt
      exact Int.ofNat_lt.mp abslt)
  have same : contents 192 21 x = a := funext
    (code_unique (pos_base 192) (low.1.trans (sub_eq_zero.mp eq)) delta)
  rw [← same]
  exact ⟨⟨low.1.symm,bounded_contents⟩,hsmall⟩

end CQC.Cover.Grid.Lanes
#print axioms CQC.Cover.Grid.Lanes.Holds.read
#print axioms CQC.Cover.Grid.Lanes.Holds.bound
#print axioms CQC.Cover.Grid.Lanes.of_words
#print axioms CQC.Cover.Grid.Lanes.repeated
#print axioms CQC.Cover.Grid.Lanes.word_and
#print axioms CQC.Cover.Grid.Lanes.Holds.intersect
#print axioms CQC.Cover.Grid.Lanes.low_after_shift
#print axioms CQC.Cover.Grid.Lanes.slice_word
#print axioms CQC.Cover.Grid.Lanes.Holds.slice_eq
#print axioms CQC.Cover.Grid.Lanes.recover
