import CQC.SeparatedPacking
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Digit comparisons without carrying. The coefficient lists used in
this proof are witnesses and are never expanded by the box checks. -/
namespace CQC.Packing

abbrev Term := Vec × Vec

def codeFrom (i : ℕ) : List Term → ℕ
  | [] => 0
  | t :: r => (if i ≤ t.2.tag then base^(t.2.tag-i) else 0) + codeFrom i r

def coeff (i : ℕ) : List Term → ℕ
  | [] => 0
  | t :: r => (if i = t.2.tag then 1 else 0) + coeff i r

private theorem coeff_le (i : ℕ) (r : List Term) : coeff i r ≤ r.length := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [coeff,List.length_cons]; split <;> omega

private theorem splitCode (i : ℕ) (r : List Term) :
    codeFrom i r = coeff i r + base * codeFrom (i+1) r := by
  induction r with
  | nil => simp [codeFrom, coeff]
  | cons x xs ih =>
    simp only [codeFrom, coeff, ih]
    rcases lt_trichotomy i x.2.tag with h|h|h
    · rw [if_pos h.le, if_neg h.ne, if_pos (Nat.succ_le_of_lt h)]
      rw [show x.2.tag - i = x.2.tag - (i+1)+1 by omega, pow_succ]
      ring
    · subst i
      simp [add_assoc]
    · rw [if_neg (by omega : ¬ i ≤ x.2.tag), if_neg h.ne',
        if_neg (by omega : ¬ i+1 ≤ x.2.tag)]
      ring

private def ones : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+base*ones n

private theorem base_hi : 1 < base := by decide +kernel
private theorem base_twice : base = 2*half := by decide +kernel

private theorem maskEq (n : ℕ) : mask n = ones n * half := by
  have he : base^n = (base-1)*ones n + 1 := by
    induction n with
    | zero => simp [ones]
    | succ n ih =>
      rw [pow_succ, ih, ones]
      have u := Nat.sub_add_cancel base_hi.le
      calc
        _ = (base-1)*(base*ones n) + base := by ring
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]; omega
  unfold mask
  rw [he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt base_hi)]

private theorem maskStep (n : ℕ) : mask (n+1) = half + base*mask n := by
  rw [maskEq, maskEq, ones]
  ring

private theorem codeEnd (i : ℕ) (l : List Term) (h : ∀ x ∈ l, x.2.tag < i) :
    codeFrom i l = 0 := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at h
    simp [codeFrom, not_le.mpr h.1, ih h.2]

private theorem upper (n i : ℕ) (l : List Term)
    (h : ∀ x ∈ l, x.2.tag < i+n) (h₁ : l.length < half) :
    codeFrom i l ≤ mask n := by
  induction n generalizing i with
  | zero =>
    rw [codeEnd i l h]
    exact Nat.zero_le _
  | succ n ih =>
    rw [splitCode, maskStep]
    exact Nat.add_le_add ((coeff_le i l).trans h₁.le)
       (Nat.mul_le_mul_left _ (ih (i+1) (by simpa only [Nat.add_right_comm i 1 n,
         Nat.add_assoc] using h)))

private theorem div_code {k a : ℕ} (h : a < base) :
    (a + base*k) / base = k :=
  Nat.div_eq_of_lt_le (by rw [Nat.mul_comm k]; omega)
    (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k]; omega)

private theorem mod_code {k a : ℕ} (h : a < base) :
    (a + base*k) % base = a := by
  rw [Nat.mul_comm base, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

private theorem splitCompare {n a b p q : ℕ}
    (ha : a < half) (hb : b < half) (hq : q ≤ mask n)
    (h : ((mask (n+1) + (a+base*p) - (b+base*q)) &&& mask (n+1)) = mask (n+1)) :
    b ≤ a ∧ ((mask n + p - q) &&& mask n) = mask n := by
  have hf := base_twice
  have hh : half < base := by omega
  have hk : half+a-b < base := by omega
  have he : mask (n+1) + (a+base*p) - (b+base*q) =
      (half+a-b) + base*(mask n+p-q) := by
    rw [maskStep, Nat.mul_sub, Nat.mul_add]
    have u := Nat.mul_le_mul_left base hq
    omega
  rw [he, maskStep] at h
  constructor
  · have v := congrArg (fun j => j % (2^dbits)) h
    simp only [Nat.and_mod_two_pow] at v
    change ((half+a-b + base*(mask n+p-q)) % base &&&
      (half+base*mask n) % base) = (half+base*mask n) % base at v
    rw [mod_code hk, mod_code hh] at v
    have hm := Nat.and_le_left (n:=half+a-b) (m:=half)
    rw [v] at hm
    omega
  · have v := congrArg (fun j => j >>> dbits) h
    simp only [Nat.shiftRight_and_distrib] at v
    simp only [Nat.shiftRight_eq_div_pow] at v
    change ((half+a-b + base*(mask n+p-q)) / base &&&
      (half+base*mask n) / base) = (half+base*mask n) / base at v
    rw [div_code hk, div_code hh] at v
    exact v

noncomputable section

def fromTag (g : ℕ → ℝ) (i : ℕ) : List Term → ℝ
  | [] => 0
  | t :: r => (if i ≤ t.2.tag then g t.2.tag else 0) + fromTag g i r

private theorem fromSplit (g : ℕ → ℝ) (i : ℕ) (r : List Term) :
    fromTag g i r = coeff i r * g i + fromTag g (i+1) r := by
  induction r with
  | nil => simp [fromTag,coeff]
  | cons t ts ih =>
    simp only [fromTag,coeff,ih,Nat.cast_add]
    rcases lt_trichotomy i t.2.tag with h|h|h
    · rw [if_pos h.le, if_neg h.ne, if_pos (Nat.succ_le_of_lt h)]
      push_cast
      ring
    · subst i; simp; ring
    · rw [if_neg (by omega : ¬ i ≤ t.2.tag), if_neg h.ne',
        if_neg (by omega : ¬ i+1 ≤ t.2.tag)]
      push_cast
      ring

private theorem fromEnd (g : ℕ → ℝ) (i : ℕ) (l : List Term)
    (h : ∀ x ∈ l, x.2.tag < i) : fromTag g i l = 0 := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at h
    simp [fromTag, not_le.mpr h.1, ih h.2]

theorem comparison (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (n i : ℕ) (p q : List Term)
    (hp : p.length < half) (hq : q.length < half)
    (h₁ : ∀ x ∈ p, x.2.tag < i+n) (h₂ : ∀ x ∈ q, x.2.tag < i+n)
    (h : ((mask n + codeFrom i p - codeFrom i q) &&& mask n) = mask n) :
    fromTag g i q ≤ fromTag g i p := by
  induction n generalizing i with
  | zero =>
    rw [fromEnd g i p h₁, fromEnd g i q h₂]
  | succ n ih =>
    have up : ∀ x ∈ p, x.2.tag < i+1+n := by
      intro x hx; have := h₁ x hx; omega
    have uq : ∀ x ∈ q, x.2.tag < i+1+n := by
      intro x hx; have := h₂ x hx; omega
    rw [splitCode i p,splitCode i q] at h
    obtain ⟨l,r⟩ := splitCompare ((coeff_le i p).trans_lt hp)
      ((coeff_le i q).trans_lt hq) (upper n (i+1) q uq hq) h
    rw [fromSplit g i p, fromSplit g i q]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast l) (hg i))
      (ih (i+1) up uq r)

end
end CQC.Packing
