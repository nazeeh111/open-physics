import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic

/-! Balanced digit bounds and exact recovery of packed integer coefficients. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

/-- A block of consecutive binary digits. -/
def word (w x i : ℕ) := (x >>> (w*i)) % (1 <<< w)

theorem word_eq (w x i : ℕ) :
    word w x i = x / (2^w)^i % (2^w) := by
  rw [word,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul]

theorem word_bound (w x i : ℕ) : word w x i < 2^w := by
  rw [word_eq]
  exact Nat.mod_lt _ (by positivity)

theorem word_succ (w x i : ℕ) : word w x (i+1) = word w (x/2^w) i := by
  rw [word_eq,word_eq,Nat.div_div_eq_div_mul,pow_succ']

theorem masked {x m : ℕ} (h : x &&& m = x) (w i : ℕ) :
    word w x i ≤ word w m i := by
  unfold word
  rw [← h,Nat.shiftRight_and_distrib,Nat.shiftLeft_eq,one_mul,Nat.and_mod_two_pow]
  exact Nat.and_le_right

/-- Polynomial evaluation at an integer base. We use this only to
verify finite coefficient identities by uniqueness of bounded digits. -/
def code {n : ℕ} (b : ℤ) (f : Fin n → ℤ) := ∑ i, f i * b^(i:ℕ)

variable {n : ℕ} {b : ℤ}

theorem code_succ (b : ℤ) (f : Fin (n+1) → ℤ) :
    code b f = f 0 + b * code b (fun i : Fin n => f i.succ) := by
  rw [code,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ',code,mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem abs_code (hb : 0 < b) {f : Fin n → ℤ} (hf : ∀ i, |f i| < b) :
    |code b f| < b^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code_succ,pow_succ']
    have ht := ih (fun i => hf i.succ)
    have hi := hf 0
    have h := abs_add_le (f 0) (b * code b (fun i : Fin n => f i.succ))
    rw [abs_mul,abs_of_pos hb] at h
    have e : |code b (fun i : Fin n => f i.succ)| + 1 ≤ b^n := by omega
    linarith only [h,hi,mul_le_mul_of_nonneg_left e hb.le]

theorem code_zero (hb : 0 < b) {f : Fin n → ℤ} (hf : ∀ i, |f i| < b)
    (h : code b f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [code_succ] at h
    have h0 : f 0 = 0 := by
      refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := b)
        ⟨-code b (fun i : Fin n => f i.succ),by linarith only [h]⟩ ?_
      have h1 := hf 0
      have h2 : |b| = b := abs_of_pos hb
      rw [← Int.natCast_natAbs] at h1 h2
      omega
    rw [h0,zero_add] at h
    have ht := (mul_eq_zero.mp h).resolve_left hb.ne'
    exact Fin.cases h0 (ih (fun i => hf i.succ) ht)

theorem code_sub (b : ℤ) (f g : Fin n → ℤ) :
    code b (fun i => f i-g i) = code b f-code b g := by
  simp only [code,sub_mul,sum_sub_distrib]

theorem code_add (b : ℤ) (f g : Fin n → ℤ) :
    code b (fun i => f i+g i) = code b f+code b g := by
  simp only [code,add_mul,sum_add_distrib]

theorem code_const_mul (b a : ℤ) (f : Fin n → ℤ) :
    code b (fun i => a*f i) = a*code b f := by
  simp only [code,mul_assoc,mul_sum]

theorem code_unique (hb : 0 < b) {f g : Fin n → ℤ}
    (h : code b f = code b g) (hd : ∀ i, |f i-g i| < b) : ∀ i, f i = g i := by
  have he : code b (fun i => f i-g i) = 0 := by rw [code_sub,h,sub_self]
  exact fun i => sub_eq_zero.mp (code_zero hb hd he i)

end CQC.Cover.Packed
end

/-! Packing consecutive digits, truncating a row and constructing a repeated digit. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

def contents (w n x : ℕ) (i : Fin n) : ℤ := word w x i

theorem contents_sum (w n x : ℕ) :
    code (2^w) (contents w n x) = (↑(x % (2^w)^n) : ℤ) := by
  induction n generalizing x with
  | zero => simp [code]
  | succ n ih =>
    rw [code_succ]
    have h : (fun i : Fin n => contents w (n+1) x i.succ) = contents w n (x/2^w) := by
      funext i
      simp only [contents,Fin.val_succ,word_succ]
    rw [h,ih,contents,Fin.val_zero,word_eq,pow_zero,Nat.div_one,pow_succ']
    have he : x % (2^w * (2^w)^n) = x % 2^w + 2^w*(x/2^w % (2^w)^n) := by
      have e := Nat.mod_add_div x (2^w*(2^w)^n)
      rw [← Nat.div_div_eq_div_mul] at e
      have v := congrArg (fun z : ℕ => 2^w*z) (Nat.mod_add_div (x/2^w) ((2^w)^n))
      linarith only [v,e,Nat.mod_add_div x (2^w)]
    rw [he]
    push_cast
    rfl

theorem exact_contents {w n x : ℕ} (h : x < (2^w)^n) :
    code (2^w) (contents w n x) = (x:ℤ) := by
  rw [contents_sum,Nat.mod_eq_of_lt h]

theorem bounded_contents {w n x : ℕ} (i : Fin n) :
    0 ≤ contents w n x i ∧ contents w n x i < 2^w := by
  constructor
  · exact Int.ofNat_nonneg _
  · unfold contents
    exact_mod_cast word_bound w x i

def repeatWord (w n x : ℕ) := (((1 <<< (w*n))-1)/((1 <<< w)-1))*x

theorem geom (b : ℤ) (n : ℕ) (x : ℤ) :
    code b (fun _ : Fin n => x) * (b-1) = (b^n-1)*x := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code_succ,pow_succ]
    linarith only [congrArg (fun v => b*v) ih]

end CQC.Cover.Packed
end

/-! A single bitwise equality gives simultaneous digit bounds for a finite array. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {w n k x m : ℕ}

theorem pos_base (w : ℕ) : (0:ℤ) < 2^w := by positivity

theorem repeat_eq (hw : 0 < w) (n x : ℕ) :
    (repeatWord w n x : ℤ) = code (2^w) (fun _ : Fin n => (x:ℤ)) := by
  have h1 := Nat.one_lt_two_pow hw.ne'
  have h2 : (1:ℤ) < 2^w := by exact_mod_cast h1
  have hi : (1:ℕ) ≤ (2^w)^n := Nat.one_le_pow _ _ (by positivity)
  have hu : (2:ℤ)^w - 1 ≠ 0 := (sub_pos.mpr h2).ne'
  have hg : ((2:ℤ)^w)^n - 1 =
      code (2^w) (fun _ : Fin n => (1:ℤ)) * (2^w-1) := by
    rw [geom,mul_one]
  unfold repeatWord
  simp only [Nat.shiftLeft_eq,one_mul,pow_mul,Int.natCast_mul,Int.ofNat_ediv,
    Int.ofNat_sub hi,Int.ofNat_sub h1.le]
  push_cast
  rw [Int.ediv_eq_of_eq_mul_left hu hg,mul_comm,← code_const_mul]
  simp only [mul_one]

theorem positive_code {f : Fin n → ℤ} (b : ℤ) (hb : 0 < b) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ code b f :=
  sum_nonneg (fun i _ => mul_nonneg (hf i) (pow_pos hb _).le)

theorem packed_bound {b : ℤ} (hb : 0 < b) {f : Fin n → ℤ}
    (hf : ∀ i, 0 ≤ f i ∧ f i < b) : 0 ≤ code b f ∧ code b f < b^n := by
  have m := positive_code b hb (fun i => (hf i).1)
  refine ⟨m,?_⟩
  have e := abs_code hb (f := f) (fun i => by rw [abs_of_nonneg (hf i).1]; exact (hf i).2)
  rwa [abs_of_nonneg m] at e

theorem read_back {f : Fin n → ℤ} (hf : ∀ i, 0 ≤ f i ∧ f i < 2^w)
    (he : (x:ℤ) = code (2^w) f) :
    x < (2^w)^n ∧ ∀ i : Fin n, contents w n x i = f i := by
  have hx : (x:ℤ) < ((2:ℤ)^w)^n := he.trans_lt (packed_bound (pos_base w) hf).2
  have h : x < (2^w)^n := by exact_mod_cast hx
  refine ⟨h,code_unique (pos_base w) ((exact_contents h).trans he) (fun i => ?_)⟩
  obtain ⟨a,b⟩ := hf i
  obtain ⟨c,d⟩ := bounded_contents (w := w) (x := x) i
  rw [abs_lt]
  constructor <;> linarith

theorem pattern (hw : 0 < w) (hk : k < 2^w) (n : ℕ) :
    repeatWord w n k < (2^w)^n ∧
      ∀ i : Fin n, contents w n (repeatWord w n k) i = (k:ℤ) :=
  read_back (f := fun _ => (k:ℤ)) (fun _ => ⟨by positivity,by change (k:ℤ) < 2^w; exact_mod_cast hk⟩)
    (repeat_eq hw n k)

theorem masked_contents (hm : x &&& m = x) (hf : m < (2^w)^n) :
    code (2^w) (contents w n x) = (x:ℤ) ∧
    ∀ i, 0 ≤ contents w n x i ∧ contents w n x i ≤ contents w n m i := by
  have h : x ≤ m := hm ▸ Nat.and_le_right (n := x) (m := m)
  refine ⟨exact_contents (h.trans_lt hf), fun i => ⟨Int.ofNat_nonneg _,?_⟩⟩
  exact Int.ofNat_le.mpr (masked hm w i)

theorem extract_mask (hw : 0 < w) (hk : k < 2^w)
    (hx : x &&& repeatWord w n k = x) :
    code (2^w) (contents w n x) = (x:ℤ) ∧
      ∀ i, 0 ≤ contents w n x i ∧ contents w n x i ≤ (k:ℤ) := by
  have h := pattern hw hk n
  have e := masked_contents hx h.1
  exact ⟨e.1,fun i => ⟨(e.2 i).1,(e.2 i).2.trans_eq (h.2 i)⟩⟩

end CQC.Cover.Packed
end

/-! Two encodings of one column by reduction modulo the radix period. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {n w k x : ℕ} {a b m : ℤ}

theorem code_mod {a b m : ℤ} (h : a % m = b % m) (f : Fin n → ℤ) :
    code a f % m = code b f % m := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code_succ,code_succ,Int.add_emod,Int.add_emod (f 0) (b*_),
      Int.mul_emod,Int.mul_emod b,h,ih]

theorem code_short {f : Fin n → ℤ} (hn : 0 < n) (hb : 0 < b)
    (hf : ∀ i, 0 ≤ f i ∧ f i+1 < b) :
    0 ≤ code b f ∧ code b f < b^n-1 := by
  have hp (i) : 0 ≤ f i ∧ f i < b := ⟨(hf i).1,by linarith only [(hf i).2]⟩
  refine ⟨(packed_bound hb hp).1,?_⟩
  cases n with
  | zero => omega
  | succ n =>
    have h := (packed_bound (f := fun i : Fin n => f i.succ) hb (fun i => hp _)).2
    have hh : code b (fun i : Fin n => f i.succ) + 1 ≤ b^n := by omega
    rw [code_succ,pow_succ']
    linarith only [mul_le_mul_of_nonneg_left hh hb.le,(hf 0).2]

theorem stride_mod (b : ℤ) (n : ℕ) :
    b^(n+1) % (b^n-1) = b % (b^n-1) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero]
  exact ⟨b,by rw [pow_succ];ring⟩

def stripe (w n : ℕ) := w*(n+1)
def compact (w n x : ℕ) := x % ((1 <<< (w*n))-1)

theorem stripe_code (hn : 0 < n) (hw : 0 < w) (hk : k+1 < 2^w)
    (hx : x &&& repeatWord (stripe w n) n k = x) :
    let f := contents (stripe w n) n x
    code (((2:ℤ)^w)^(n+1)) f = (x:ℤ) ∧
    code (2^w) f = (compact w n x:ℤ) ∧ ∀ i, 0 ≤ f i ∧ f i ≤ (k:ℤ) := by
  let f := contents (stripe w n) n x
  have hu : w ≤ stripe w n := by unfold stripe; rw [Nat.mul_succ]; omega
  have hl : k < 2^(stripe w n) := (Nat.lt_of_succ_lt hk).trans_le
    (Nat.pow_le_pow_right (by norm_num) hu)
  obtain ⟨he,hb⟩ := extract_mask (hw.trans_le hu) hl hx
  have h1 : code (((2:ℤ)^w)^(n+1)) f = (x:ℤ) := by
    rw [← pow_mul]
    exact he
  refine ⟨h1,?_,hb⟩
  have g (i) : 0 ≤ f i ∧ f i+1 < (2:ℤ)^w := by
    refine ⟨(hb i).1, (add_le_add_right (hb i).2 (1:ℤ)).trans_lt ?_⟩
    exact_mod_cast hk
  have hlc := code_short hn (pos_base w) g
  have hh := code_mod (stride_mod ((2:ℤ)^w) n) f
  rw [h1,Int.emod_eq_of_lt hlc.1 hlc.2] at hh
  rw [compact,Nat.shiftLeft_eq,one_mul,pow_mul,Int.ofNat_emod,
    Int.ofNat_sub (Nat.one_le_pow n (2^w) (by positivity))]
  push_cast
  exact hh.symm

end CQC.Cover.Packed
end

/-! Rectangular encoding with a separating digit. Integer equality plus a strict per-entry bound recovers the entire matrix. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

abbrev Grid (n : ℕ) := Fin n → Fin n → ℤ

def image {n : ℕ} (w : ℕ) (H : Grid n) :=
  code (2^stripe w n) (fun j => code (2^w) (H j))

def grid (w n x : ℕ) : Grid n :=
  fun j => contents w n (word (stripe w n) x j)

def stencil (w n k : ℕ) := repeatWord (stripe w n) n (repeatWord w n k)

variable {n w x k : ℕ}

theorem image_unique {F G : Grid n} (h : image w F = image w G)
    (hfg : ∀ j i, |F j i-G j i| < 2^w) : F = G := by
  have h1 (j : Fin n) : |code (2^w) (F j)-code (2^w) (G j)| < 2^stripe w n := by
    rw [← code_sub]
    refine (abs_code (pos_base w) (hfg j)).trans_le ?_
    rw [stripe,pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_pow w 2 (by decide)) (Nat.le_succ _)
  have e := code_unique (pos_base (stripe w n)) h h1
  exact funext (fun j => funext (code_unique (pos_base w) (e j) (hfg j)))

theorem image_add (w : ℕ) (F G : Grid n) :
    image w (fun i j => F i j+G i j) = image w F + image w G := by
  simp only [image,code_add]

theorem image_sub (w : ℕ) (F G : Grid n) :
    image w (fun i j => F i j-G i j) = image w F - image w G := by
  simp only [image,code_sub]

theorem image_outer (w : ℕ) (f g : Fin n → ℤ) :
    image w (fun i j => f i*g j) = code (2^stripe w n) f * code (2^w) g := by
  unfold image
  simp_rw [code_const_mul]
  rw [code]
  conv_rhs => lhs;rw [code]
  rw [sum_mul]
  exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)

theorem image_const (hw : 0 < w) (n k : ℕ) :
    image w (fun _ _ : Fin n => (k:ℤ)) = (stencil w n k:ℤ) := by
  have hp : 0 < stripe w n := Nat.mul_pos hw (Nat.succ_pos n)
  rw [stencil,repeat_eq hp,repeat_eq hw]
  rfl

def eye (n : ℕ) (k : ℤ) : Grid n := fun i j => if i = j then k else 0

theorem image_eye (hw : 0 < w) (n k : ℕ) :
    image w (eye n k) = (repeatWord (w+stripe w n) n k : ℤ) := by
  rw [repeat_eq (by omega)]
  unfold image eye code
  apply sum_congr rfl
  intro i _
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,pow_add,mul_pow,mul_assoc]

theorem masked_word {x y : ℕ} (h : x &&& y = x) (w i : ℕ) :
    word w x i &&& word w y i = word w x i := by
  unfold word
  rw [Nat.shiftLeft_eq,one_mul,← Nat.and_mod_two_pow,← Nat.shiftRight_and_distrib,h]

theorem extract_grid (hw : 0 < w) (hk : k < 2^w) (hx : x &&& stencil w n k = x) :
    image w (grid w n x) = (x:ℤ) ∧ ∀ i j, 0 ≤ grid w n x i j ∧ grid w n x i j ≤ (k:ℤ) := by
  have hp : 0 < stripe w n := Nat.mul_pos hw (Nat.succ_pos n)
  have hl : repeatWord w n k < 2^stripe w n := by
    rw [stripe,Nat.pow_mul]
    exact (pattern hw hk n).1.trans_le (Nat.pow_le_pow_right (by positivity) (Nat.le_succ n))
  have a := pattern hp hl n
  have d (i : Fin n) : word (stripe w n) x i &&& repeatWord w n k = word (stripe w n) x i := by
    have e : word (stripe w n) (stencil w n k) i = repeatWord w n k := Int.ofNat_inj.mp (a.2 i)
    simpa only [e] using masked_word hx (stripe w n) i
  have e (i : Fin n) := extract_mask hw hk (d i)
  refine ⟨?_,fun i j => (e i).2 j⟩
  unfold image grid
  simp_rw [fun i => (e i).1]
  exact (extract_mask hp hl hx).1

end CQC.Cover.Packed
end

/-! Encoding a sum of rank-one integer forms. Each factor is a bounded signed column. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

/-- Each natural provides the entries of a single column. The mask
limits their absolute values even if the supplied integer is malformed. -/
def offset : ℕ := 1 <<< 99
def top : ℕ := (1 <<< 100)-1
def width : ℕ := 224
def maskedColumn (n x : ℕ) := x &&& repeatWord (stripe width n) n top
def vec (n x : ℕ) (i : Fin n) :=
  contents (stripe width n) n (maskedColumn n x) i - (offset:ℤ)
def pairCode (n x : ℕ) : ℤ :=
  let d := stripe width n
  let z := maskedColumn n x
  ((z:ℤ)-repeatWord d n offset) * ((compact width n z : ℤ)-repeatWord width n offset)

def products (n : ℕ) : List ℕ → ℤ
  | [] => 0
  | a :: l => pairCode n a + products n l

def gram (n : ℕ) : List ℕ → Grid n
  | [] => fun _ _ => 0
  | a :: l => fun i j => vec n a i * vec n a j + gram n l i j

variable {n : ℕ}

theorem mask_column (n x : ℕ) :
    maskedColumn n x &&& repeatWord (stripe width n) n top = maskedColumn n x := by
  rw [maskedColumn,Nat.and_assoc,Nat.and_self]

theorem encodings (hn : 0 < n) (x : ℕ) :
    code (2^stripe width n) (vec n x) =
      (maskedColumn n x : ℤ)-repeatWord (stripe width n) n offset ∧
    code (2^width) (vec n x) =
      (compact width n (maskedColumn n x) : ℤ)-repeatWord width n offset ∧
    ∀ i, |vec n x i| ≤ (offset:ℤ) := by
  have hw : 0 < width := by decide
  have hu : 0 < stripe width n := Nat.mul_pos hw (Nat.succ_pos n)
  have hk : top+1 < 2^width := by decide +kernel
  obtain ⟨a,b,c⟩ := stripe_code hn hw hk (mask_column n x)
  constructor
  · have e : code (2^stripe width n) (contents (stripe width n) n (maskedColumn n x)) =
        (maskedColumn n x:ℤ) := by rw [stripe,pow_mul];exact a
    rw [repeat_eq hu,← e,← code_sub]
    rfl
  refine ⟨?_,fun i => ?_⟩
  · rw [repeat_eq hw,← b,← code_sub]
    rfl
  have e : (top:ℤ) ≤ 2*(offset:ℤ) := by decide +kernel
  unfold vec
  rw [abs_le]
  exact ⟨by linarith only [(c i).1],by linarith only [e,(c i).2]⟩

theorem image_gram (hn : 0 < n) (l : List ℕ) :
    image width (gram n l) = products n l := by
  induction l with
  | nil => simp [gram,products,image,code]
  | cons x l ih =>
    obtain ⟨h1,h2,_⟩ := encodings hn x
    rw [gram,image_add _ (fun i j => vec n x i*vec n x j) (gram n l),
      image_outer,h1,h2,ih,products]
    rfl

theorem bound_gram (hn : 0 < n) (l : List ℕ) (i j : Fin n) :
    |gram n l i j| ≤ (l.length:ℤ)*(offset:ℤ)^2 := by
  induction l with
  | nil => simp [gram]
  | cons x l ih =>
    have e := (encodings hn x).2.2
    have d := mul_le_mul (e i) (e j) (abs_nonneg _) (Int.ofNat_nonneg _)
    rw [gram,List.length_cons,Int.natCast_succ]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    linarith only [ih,d]

end CQC.Cover.Packed
end

/-! From a packed arithmetic check to an exact matrix decomposition with a uniformly bounded residual. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

def center : ℕ := 1 <<< 223
def radius : ℕ := 1 <<< 100
def reserve : ℕ := 1 <<< 109
def allBits : ℕ := (1 <<< width)-1
def smallBits : ℕ := (1 <<< 101)-1

def decoded (n x : ℕ) : Grid n := fun i j => grid width n x i j - (center:ℤ)
def errorGrid (n z : ℕ) : Grid n := fun i j => grid width n z i j - (radius:ℤ)

def residual (n x : ℕ) (L : List ℕ) : ℤ :=
  (x:ℤ) - stencil width n center - products n L -
    repeatWord (width+stripe width n) n reserve + stencil width n radius

/-- No analytic input. Both masks constrain all digits, including
unused positions, and the residual is a computed integer. -/
def valid (n x : ℕ) (L : List ℕ) : Bool :=
  let R := residual n x L
  decide (0 < n) && decide (n ≤ 256) && decide (L.length ≤ 256) &&
  (x &&& stencil width n allBits == x) &&
  decide (0 ≤ R) &&
  (R.toNat &&& stencil width n smallBits == R.toNat)

variable {n x z : ℕ} {L : List ℕ}

theorem valid_data (h : valid n x L = true) :
    0 < n ∧ n ≤ 256 ∧ L.length ≤ 256 ∧
    x &&& stencil width n allBits = x ∧ 0 ≤ residual n x L ∧
    (residual n x L).toNat &&& stencil width n smallBits = (residual n x L).toNat := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem read_matrix (hx : x &&& stencil width n allBits = x) :
    image width (decoded n x) = (x:ℤ) - stencil width n center ∧
      ∀ i j, |decoded n x i j| ≤ (center:ℤ) := by
  have hw : 0 < width := by decide
  have hk : allBits < 2^width := by decide +kernel
  obtain ⟨a,b⟩ := extract_grid hw hk hx
  refine ⟨?_,fun i j => ?_⟩
  · rw [← a,← image_const hw,← image_sub]
    rfl
  have hu : (allBits:ℤ) ≤ 2*(center:ℤ) := by decide +kernel
  rw [decoded,abs_le]
  constructor <;> linarith only [(b i j).1,(b i j).2,hu]

theorem read_error (hz : z &&& stencil width n smallBits = z) :
    image width (errorGrid n z) = (z:ℤ) - stencil width n radius ∧
      ∀ i j, |errorGrid n z i j| ≤ (radius:ℤ) := by
  have hw : 0 < width := by decide
  have hk : smallBits < 2^width := by decide +kernel
  obtain ⟨a,b⟩ := extract_grid hw hk hz
  refine ⟨?_,fun i j => ?_⟩
  · rw [← a,← image_const hw,← image_sub]
    rfl
  have hu : (smallBits:ℤ) ≤ 2*(radius:ℤ) := by decide +kernel
  rw [errorGrid,abs_le]
  constructor <;> linarith only [(b i j).1,(b i j).2,hu]

theorem errors_small (h : valid n x L = true) :
    let E := errorGrid n (residual n x L).toNat
    (∀ i j, |E i j| ≤ (radius:ℤ)) ∧
    (n:ℤ)*radius ≤ (reserve:ℤ) := by
  obtain ⟨_,hn,_,_,_,hr⟩ := valid_data h
  have e : (256:ℤ)*radius ≤ (reserve:ℤ) := by decide +kernel
  exact ⟨(read_error hr).2,le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
    (Int.ofNat_nonneg _)) e⟩

theorem decompose (h : valid n x L = true) :
    let E := errorGrid n (residual n x L).toNat
    decoded n x = fun i j => gram n L i j + eye n reserve i j + E i j := by
  obtain ⟨hn,_,hl,hx,hz,hr⟩ := valid_data h
  obtain ⟨m,hm⟩ := read_matrix hx
  obtain ⟨e,he⟩ := read_error hr
  rw [Int.toNat_of_nonneg hz] at e
  let E := errorGrid n (residual n x L).toNat
  apply image_unique (w := width)
  · rw [m,image_add _ (fun i j => gram n L i j + eye n reserve i j) E,image_add,
      image_gram hn,image_eye (by decide : 0 < width),show image width E = _ from e]
    unfold residual
    ring
  intro i j
  have hG := (bound_gram hn L i j).trans
    (mul_le_mul_of_nonneg_right (show (L.length:ℤ) ≤ 256 by exact_mod_cast hl) (sq_nonneg _))
  have hh : |eye n reserve i j| ≤ (reserve:ℤ) := by
    unfold eye
    split
    · exact le_of_eq (abs_of_nonneg (Int.ofNat_nonneg _))
    rw [abs_zero]; exact Int.ofNat_nonneg _
  have hB : (center:ℤ)+256*(offset:ℤ)^2+reserve+radius < 2^width := by decide +kernel
  have h1 := abs_le.mp (hm i j)
  have h2 := abs_le.mp hG
  have h3 := abs_le.mp hh
  have h4 := abs_le.mp (he i j)
  rw [abs_lt]
  constructor <;> linarith only [hB,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

end CQC.Cover.Packed
end

/-! Real and complex positivity from the exact bounded-residual identity. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {n : ℕ}

def form (A : Grid n) (u : Fin n → ℝ) :=
  ∑ i, ∑ j, (A i j : ℝ)*u i*u j

theorem form_add (A B : Grid n) (u : Fin n → ℝ) :
    form (fun i j => A i j + B i j) u = form A u + form B u := by
  simp only [form,Int.cast_add,add_mul,sum_add_distrib]

theorem form_outer (b : Fin n → ℤ) (u : Fin n → ℝ) :
    form (fun i j => b i*b j) u = (∑ i, (b i:ℝ)*u i)^2 := by
  rw [form,sq,sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Int.cast_mul]
  ring

theorem form_gram (u : Fin n → ℝ) (l : List ℕ) :
    0 ≤ form (gram n l) u := by
  induction l with
  | nil => simp [form,gram]
  | cons k l ih =>
    rw [gram,form_add (fun i j => vec n k i * vec n k j) (gram n l),form_outer]
    exact add_nonneg (sq_nonneg _) ih

theorem form_eye (u : Fin n → ℝ) (d : ℤ) :
    form (eye n d) u = d * (∑ i, (u i)^2) := by
  simp only [form,eye,apply_ite Int.cast, Int.cast_zero,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true,mul_assoc,← sq,← mul_sum]

theorem signed_term {a m : ℝ} (h : |a| ≤ m) (x y : ℝ) :
    0 ≤ 2*(a*x*y) + (m*x^2+m*y^2) := by
  have e := abs_le.mp h
  linarith only [mul_nonneg (show 0 ≤ m+a by linarith only [e.1]) (sq_nonneg (x+y)),
    mul_nonneg (sub_nonneg.mpr e.2) (sq_nonneg (x-y))]

theorem form_error (E : Grid n) (u : Fin n → ℝ) {m : ℤ} (h : ∀ i j, |E i j| ≤ m) :
    0 ≤ form E u + (n:ℝ)*m*(∑ i, (u i)^2) := by
  have hc : ∀ i j, |(E i j:ℝ)| ≤ m := fun i j => by exact_mod_cast h i j
  have e : 0 ≤ ∑ i, ∑ j, (2*((E i j:ℝ)*u i*u j) + (m*u i^2+m*u j^2)) :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => signed_term (hc i j) _ _))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at e
  unfold form
  linarith only [e]

theorem form_nonneg {x : ℕ} {L : List ℕ} (h : valid n x L = true) (u : Fin n → ℝ) :
    0 ≤ form (decoded n x) u := by
  let E := errorGrid n (residual n x L).toNat
  have e := decompose h
  obtain ⟨he,hb⟩ := errors_small h
  have hw : (n:ℝ)*radius ≤ reserve := by exact_mod_cast hb
  have hh : (n:ℝ)*radius * (∑ i, (u i)^2) ≤ (reserve:ℝ)*(∑ i, (u i)^2) :=
    mul_le_mul_of_nonneg_right hw (sum_nonneg fun _ _ => sq_nonneg _)
  rw [e,form_add (fun i j => gram n L i j + eye n reserve i j) E,form_add,form_eye]
  have a := form_error E u he
  push_cast at a ⊢
  linarith only [a,form_gram u L,hh]

open scoped ComplexConjugate

/-- Positivity of the real part of the Hermitian form on an arbitrary
complex test column. No invertibility or nonzero coordinate is required. -/
theorem certified {x : ℕ} {L : List ℕ} (h : valid n x L = true) (z : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, (decoded n x i j : ℝ) * (conj (z i)*z j).re := by
  have e := add_nonneg (form_nonneg h (fun i => (z i).re))
    (form_nonneg h (fun i => (z i).im))
  simpa only [form,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,
    sub_neg_eq_add,mul_add,sum_add_distrib,mul_assoc] using e

end CQC.Cover.Packed
end

/-! Packing the column and matrix inputs to the positive form checker. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

/-- Place consecutive blocks at a wider spacing by repeated splitting.
The proof of positivity takes arbitrary columns and checks their exact
arithmetic. If the transport produced the wrong vector the full residual
test would still have to pass. -/
def insertGaps (d b N k x : ℕ) :=
  (x ||| (x <<< (k*(d-b)))) &&& repeatWord (d*k) (N/k) ((1 <<< (b*k))-1)

def stretch (d : ℕ) (x : ℕ) :=
  let x := insertGaps d 100 128 64 x
  let x := insertGaps d 100 128 32 x
  let x := insertGaps d 100 128 16 x
  let x := insertGaps d 100 128 8 x
  let x := insertGaps d 100 128 4 x
  let x := insertGaps d 100 128 2 x
  insertGaps d 100 128 1 x

def collect (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rows => r + (collect s rows <<< s)

def oriented (n : ℕ) (raw : List ℕ) := raw.map (stretch (stripe width n))
def entry (n : ℕ) (rows : List ℕ) := collect (stripe width n) rows

theorem checked (n : ℕ) (rows raw : List ℕ)
    (h : valid n (entry n rows) (oriented n raw) = true) (z : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, (decoded n (entry n rows) i j : ℝ) * (star (z i)*z j).re :=
  certified h z

end CQC.Cover.Packed
end
