import CQC.GramLift

/-! Bit operations on complete rows of packed digits. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

theorem word_xor (w x y i : ℕ) : word w (x ^^^ y) i = word w x i ^^^ word w y i := by
  unfold word
  rw [Nat.shiftLeft_eq,one_mul,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]

theorem word_east (w x d i : ℕ) :
    word w (x >>> (w*d)) i = word w x (i+d) := by
  unfold word
  rw [← Nat.shiftRight_add,add_comm,Nat.mul_add]

theorem word_west (w x d i : ℕ) :
    word w (x <<< (w*d)) i = if d ≤ i then word w x (i-d) else 0 := by
  rw [word_eq,Nat.shiftLeft_eq,pow_mul]
  split
  next h =>
    rw [show i = i-d+d from (Nat.sub_add_cancel h).symm,pow_add,
      Nat.mul_div_mul_right _ _ (by positivity),Nat.add_sub_cancel,← word_eq]
  next h =>
    have he : (2^w)^i * 2^w ∣ x * (2^w)^d := by
      rw [← pow_succ]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.lt_of_not_ge h)) _
    rw [← Nat.mod_mul_right_div_self,Nat.mod_eq_zero_of_dvd he,Nat.zero_div]

theorem word_outside {w n x : ℕ} (h : x < (2^w)^n) {i : ℕ} (hi : n ≤ i) :
    word w x i = 0 := by
  have h1 := h.trans_le (Nat.pow_le_pow_right (by positivity) hi)
  rw [word_eq,Nat.div_eq_of_lt h1,Nat.zero_mod]

theorem and_saturated (w x i : ℕ) : word w x i &&& ((1 <<< w)-1) = word w x i := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (word_bound _ _ _)]

end CQC.Cover.Packed
end

/-! Two disjoint sets of packed lanes may exchange data without disturbing the other lanes. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {m w n d : ℕ}

/-- Control at one bit per lane, clipped so that every selected partner exists. -/
def mark (w n d c : ℕ) := c &&& repeatWord w (n-d) 1

def spread (w m : ℕ) := m * ((1 <<< w)-1)

theorem mark_masked (w n d c : ℕ) :
    mark w n d c &&& repeatWord w (n-d) 1 = mark w n d c := by
  rw [mark,Nat.and_assoc,Nat.and_self]

theorem single_bit (hw : 0 < w) (h : m &&& repeatWord w n 1 = m) (i : ℕ) :
    word w m i = 0 ∨ word w m i = 1 := by
  have hk : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  obtain ⟨ha,hb⟩ := pattern hw hk n
  by_cases e : i < n
  · have b : word w (repeatWord w n 1) i = 1 := Int.ofNat_inj.mp (hb ⟨i,e⟩)
    have p := masked h w i
    rw [b] at p
    omega
  have hs : m ≤ repeatWord w n 1 := h ▸ Nat.and_le_right (n := m) (m := repeatWord w n 1)
  exact Or.inl (word_outside (hs.trans_lt ha) (le_of_not_gt e))

theorem spread_eq (hw : 0 < w) (h : m &&& repeatWord w n 1 = m) (i : ℕ) :
    word w (spread w m) i = ((1 <<< w)-1) * word w m i := by
  have hk : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  let c := (1 <<< w : ℕ)-1
  have hc : c < 2^w := by
    dsimp [c]
    rw [Nat.shiftLeft_eq,one_mul]
    omega
  have hm := (extract_mask hw hk h).1
  have he : (spread w m:ℤ) = code (2^w) (fun j : Fin n => (c:ℤ)*contents w n m j) := by
    rw [spread,Int.natCast_mul,code_const_mul,hm,mul_comm]
  have hb (j : Fin n) : 0 ≤ (c:ℤ)*contents w n m j ∧ (c:ℤ)*contents w n m j < 2^w := by
    unfold contents
    have h1 : (c:ℤ) < 2^w := by exact_mod_cast hc
    rcases single_bit hw h j with g|g <;> rw [g] <;> simp
    omega
  obtain ⟨hi,hh⟩ := read_back hb he
  by_cases e : i < n
  · have heq := hh ⟨i,e⟩
    unfold contents at heq
    rw [← Int.natCast_mul] at heq
    exact Int.ofNat_inj.mp heq
  have h1 := (pattern hw hk n).1
  have h2 : m ≤ repeatWord w n 1 := h ▸ Nat.and_le_right (n := m) (m := repeatWord w n 1)
  rw [word_outside hi (le_of_not_gt e),word_outside (h2.trans_lt h1) (le_of_not_gt e),mul_zero]

def changeBits (w d m x : ℕ) :=
  (x ^^^ (x >>> (w*d))) &&& spread w m

def swapBits (w d m x : ℕ) :=
  let b := changeBits w d m x
  x ^^^ b ^^^ (b <<< (w*d))

theorem change_word (hw : 0 < w) (h : m &&& repeatWord w n 1 = m)
    (x d i : ℕ) :
    word w (changeBits w d m x) i =
      if word w m i = 1 then word w x i ^^^ word w x (i+d) else 0 := by
  rw [changeBits,word_and,spread_eq hw h]
  rcases single_bit hw h i with g|g
  · simp [g]
  rw [g,mul_one,if_pos rfl,and_saturated,word_xor,word_east]

theorem disjoint_pair (h : m &&& (m <<< (w*d)) = 0)
    {i : ℕ} (hd : d ≤ i) (e : word w m i = 1) : word w m (i-d) ≠ 1 := by
  intro t
  have hh := congrArg (fun x => word w x i) h
  dsimp only at hh
  rw [word_and,word_west,if_pos hd,e,t,Nat.and_self,word_eq] at hh
  simp at hh

end CQC.Cover.Packed
end

/-! Any sequence of checked exchanges preserves evaluation against every weight function. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {w m d n : ℕ}

def evaluate (w n x : ℕ) (f : ℕ → ℂ) := ∑ i ∈ range n, f (word w x i)

def drift (w d m x : ℕ) (f : ℕ → ℂ) (i : ℕ) :=
  if word w m i = 1 then f (word w x (i+d))-f (word w x i) else 0

theorem left_xor_cancel (x y : ℕ) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem right_xor_cancel (x y : ℕ) : x ^^^ (y ^^^ x) = y := by
  rw [Nat.xor_comm y x,left_xor_cancel]

theorem swap_word (hw : 0 < w) (h : m &&& repeatWord w n 1 = m)
    (hd : m &&& (m <<< (w*d)) = 0) (x i : ℕ) (f : ℕ → ℂ) :
    f (word w (swapBits w d m x) i) =
      f (word w x i) + drift w d m x f i -
        (if d ≤ i then drift w d m x f (i-d) else 0) := by
  simp only [swapBits,word_xor,word_west,change_word hw h,drift]
  by_cases e : word w m i = 1
  · rw [if_pos e]
    split
    next hle =>
      simp only [if_neg (disjoint_pair hd hle e),Nat.xor_zero,left_xor_cancel]
      ring
    next =>
      simp only [Nat.xor_zero,left_xor_cancel]
      ring
  rw [if_neg e,Nat.xor_zero]
  split
  next hle =>
    split
    · rw [Nat.sub_add_cancel hle,right_xor_cancel]
      ring
    · simp
  next => simp

theorem sum_balance {n d : ℕ} (hd : d ≤ n) (g : ℕ → ℂ)
    (h : ∀ i, n-d ≤ i → g i = 0) :
    (∑ i ∈ range n, g i) =
      ∑ i ∈ range n, if d ≤ i then g (i-d) else 0 := by
  calc
    _ = ∑ i ∈ range (n-d+d), g i := by rw [Nat.sub_add_cancel hd]
    _ = ∑ i ∈ range (n-d), g i := by
      rw [sum_range_add,sum_eq_zero (s := range d) (fun i _ => h _ (Nat.le_add_right _ _)),
        add_zero]
    _ = ∑ i ∈ range (d+(n-d)), if d ≤ i then g (i-d) else 0 := by
      rw [sum_range_add,sum_eq_zero (s := range d) (fun i hi => if_neg (not_le.mpr (mem_range.mp hi))),
        zero_add]
      exact sum_congr rfl (fun i _ => by rw [if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left])
    _ = _ := by rw [Nat.add_sub_of_le hd]

theorem swap_preserves (hw : 0 < w) (hd : d ≤ n)
    (h : m &&& repeatWord w (n-d) 1 = m) (ho : m &&& (m <<< (w*d)) = 0)
    (x : ℕ) (f : ℕ → ℂ) :
    evaluate w n (swapBits w d m x) f = evaluate w n x f := by
  have h1 := (pattern hw (show 1 < 2^w from Nat.one_lt_two_pow hw.ne') (n-d)).1
  have h2 : m ≤ repeatWord w (n-d) 1 :=
    h ▸ Nat.and_le_right (n := m) (m := repeatWord w (n-d) 1)
  have hh := sum_balance hd (drift w d m x f) (fun i hi => by
    simp [drift,word_outside (h2.trans_lt h1) hi])
  simp only [evaluate,swap_word hw h ho,sum_sub_distrib,sum_add_distrib,← hh,
    add_sub_cancel_right]

def switch (w n d c x : ℕ) :=
  let r := mark w n d c
  if d ≤ n ∧ r &&& (r <<< (w*d)) = 0 then swapBits w d r x else x

def route (w n controls : ℕ) : List ℕ → ℕ → ℕ
  | [], x => x
  | d::tail, x => route w n (controls >>> 1) tail (switch w n d controls x)

theorem switch_preserves (hw : 0 < w) (n d c x : ℕ) (f : ℕ → ℂ) :
    evaluate w n (switch w n d c x) f = evaluate w n x f := by
  unfold switch
  dsimp only
  split
  next hh => exact swap_preserves hw hh.1 (mark_masked _ _ _ _) hh.2 _ _
  next => rfl

theorem route_preserves (hw : 0 < w) (n c x : ℕ) (distances : List ℕ) (f : ℕ → ℂ) :
    evaluate w n (route w n c distances x) f = evaluate w n x f := by
  induction distances generalizing c x with
  | nil => rfl
  | cons d tail ih => rw [route,ih,switch_preserves hw]

end CQC.Cover.Packed
end

/-! Each digit contains a 64-bit monomial label and a balanced 160-bit weight. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

def labelBits : ℕ := 64
def weightBits : ℕ := 160
def labelMask : ℕ := (1 <<< labelBits) - 1
def weightMask : ℕ := (1 <<< weightBits) - 1
def origin : ℕ := 1 <<< 159

def label (x : ℕ) := x &&& labelMask
def amount (x : ℕ) : ℤ := ((x >>> labelBits : ℕ):ℤ) - origin

def keys (n x : ℕ) := x &&& repeatWord width n labelMask
def amounts (n x : ℕ) := (x >>> labelBits) &&& repeatWord width n weightMask

def contribution (f : ℕ → ℂ) (x : ℕ) := (amount x : ℂ) * f (label x)

variable {n m x i : ℕ}

theorem origin_small : origin < 2^width := by decide +kernel
theorem key_small : labelMask < 2^width := by decide +kernel
theorem weight_small : weightMask < 2^width := by decide +kernel

theorem repeating {c : ℕ} (hc : c < 2^width) (hi : i < n) :
    word width (repeatWord width n c) i = c :=
  Int.ofNat_inj.mp ((pattern (by decide : 0 < width) hc n).2 ⟨i,hi⟩)

theorem key_word (x : ℕ) (hi : i < n) :
    word width (keys n x) i = label (word width x i) := by
  rw [keys,word_and,repeating key_small hi]
  rfl

theorem shift_high (x i : ℕ) :
    word width (x >>> labelBits) i &&& weightMask = word width x i >>> labelBits := by
  rw [word,word,weightMask,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftRight_eq_div_pow]
  have h : 2^weightBits ∣ 2^width := pow_dvd_pow _ (by decide : weightBits ≤ width)
  have e : 2^width = 2^labelBits*2^weightBits := by rw [← pow_add];rfl
  rw [Nat.mod_mod_of_dvd _ h,Nat.div_div_eq_div_mul,mul_comm (2^labelBits),
    ← Nat.div_div_eq_div_mul,e,Nat.mod_mul_right_div_self]

theorem amount_word (x : ℕ) (hi : i < n) :
    word width (amounts n x) i = word width x i >>> labelBits := by
  rw [amounts,word_and,repeating weight_small hi,shift_high]

theorem amount_code (n x : ℕ) :
    (amounts n x : ℤ) - repeatWord width n origin =
      code (2^width) (fun i : Fin n => amount (word width x i)) := by
  have hw : 0 < width := by decide
  have he := (pattern hw weight_small n).1
  have hh : amounts n x < (2^width)^n := Nat.and_le_right.trans_lt he
  rw [← exact_contents hh,repeat_eq hw,← code_sub]
  apply congrArg (code _)
  funext i
  rw [contents,amount_word _ i.isLt]
  rfl

theorem amount_bound (x i : ℕ) : |amount (word width x i)| ≤ (origin:ℤ) := by
  have h := word_bound width x i
  have e : word width x i >>> labelBits < 2*origin := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity)]
    exact h.trans_le (by decide +kernel)
  have h1 : ((word width x i >>> labelBits : ℕ):ℤ) < 2*(origin:ℤ) := by exact_mod_cast e
  have h2 := Int.ofNat_nonneg (word width x i >>> labelBits)
  unfold amount
  rw [abs_le]
  constructor <;> linarith only [h1,h2]

end CQC.Cover.Packed
end

/-! A balanced prefix sum gives a local witness of coefficient cancellation. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

def ledger (x i : ℕ) := amount (word width x i)
def prev (f : ℕ → ℤ) (i : ℕ) := if i = 0 then 0 else f (i-1)

def balance (n x : ℕ) : ℤ :=
  (amounts n x:ℤ) - repeatWord width n origin

def account (n x : ℕ) :=
  let carry := -balance n x / (fastBase width-1)
  (carry + repeatWord width n origin).toNat <<< labelBits

theorem balance_code (n x : ℕ) :
    balance n x = code (2^width) (fun i : Fin n => ledger x i) :=
  amount_code n x

theorem prev_code (n : ℕ) (b : ℤ) (f : ℕ → ℤ) (hl : f n = 0) :
    code b (fun i : Fin (n+1) => prev f i) = b * code b (fun i : Fin (n+1) => f i) := by
  rw [code_succ,Fin.val_zero,show prev f 0 = 0 by simp [prev],zero_add]
  congr 1
  unfold code
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp [prev,hl]

theorem prev_bound (x i : ℕ) : |prev (ledger x) i| ≤ (origin:ℤ) := by
  unfold prev
  split
  · exact (abs_zero.trans_le (Int.ofNat_nonneg origin))
  exact amount_bound _ _

theorem ledger_diff {n x z : ℕ} (hl : ledger z n = 0)
    (he : balance (n+1) x = (1-fastBase width) * balance (n+1) z) (i : ℕ) (hi : i ≤ n) :
    ledger x i = ledger z i - prev (ledger z) i := by
  rw [balance_code,balance_code,fastBase_eq,sub_mul,one_mul,← prev_code n _ _ hl,
    ← code_sub] at he
  have h (j : Fin (n+1)) :
      |ledger x j - (ledger z j - prev (ledger z) j)| < (2:ℤ)^width := by
    have h1 : |ledger x j| ≤ (origin:ℤ) := amount_bound _ _
    have h2 : |ledger z j| ≤ (origin:ℤ) := amount_bound _ _
    have h3 := prev_bound z j
    have h4 : (origin:ℤ) + origin + origin < 2^width := by decide +kernel
    rw [abs_lt]
    obtain ⟨a,b⟩ := abs_le.mp h1
    obtain ⟨c,d⟩ := abs_le.mp h2
    obtain ⟨e,f⟩ := abs_le.mp h3
    constructor <;> linarith only [a,b,c,d,e,f,h4]
  exact code_unique (pos_base _) he h ⟨i,Nat.lt_succ_of_le hi⟩

end CQC.Cover.Packed
end

/-! The carried balance vanishes whenever the next term has a different label. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {m n : ℕ}

theorem choose_digit (h : m &&& repeatWord width n 1 = m) (a b : ℕ)
    (i : ℕ) :
    word width ((a &&& spread width m) ||| (b ^^^ (b &&& spread width m))) i =
      if word width m i = 1 then word width a i else word width b i := by
  have hor (x y : ℕ) : word width (x ||| y) i = word width x i ||| word width y i := by
    unfold word
    rw [Nat.shiftLeft_eq,one_mul,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]
  rw [hor,word_and,word_xor,word_and,spread_eq (by decide) h]
  rcases single_bit (by decide) h i with e|e
  · simp [e]
  simp only [e,if_true,mul_one,and_saturated,Nat.xor_self,Nat.or_zero]

def pick (n r a b : ℕ) :=
  let m := spread width (mark width n 0 r)
  (a &&& m) ||| (b ^^^ (b &&& m))

theorem pick_word (n r a b i : ℕ) :
    word width (pick n r a b) i =
      if word width (mark width n 0 r) i = 1 then word width a i else word width b i :=
  choose_digit (mark_masked width n 0 r) _ _ _

def glue (n r x z : ℕ) :=
  let y := keys n x
  let b := amounts n z
  pick n r y b == pick n r (y >>> width) (repeatWord width n origin)

theorem glue_lemma {r x z : ℕ} (h : glue n r x z = true) {i : ℕ} (hi : i+1 < n) :
    label (word width x i) = label (word width x (i+1)) ∨ ledger z i = 0 := by
  have e : pick n r (keys n x) (amounts n z) =
      pick n r (keys n x >>> width) (repeatWord width n origin) := by
    simpa only [glue,beq_iff_eq] using h
  have q := congrArg (fun a => word width a i) e
  dsimp only at q
  rw [pick_word,pick_word] at q
  split at q
  · have e1 : word width (keys n x >>> width) i = word width (keys n x) (i+1) := by
      simpa using word_east width (keys n x) 1 i
    rw [e1,key_word _ hi,key_word _ (Nat.lt_of_succ_lt hi)] at q
    exact Or.inl q
  rw [amount_word _ (Nat.lt_of_succ_lt hi),repeating origin_small (Nat.lt_of_succ_lt hi)] at q
  right
  rw [ledger,amount,q,sub_self]

end CQC.Cover.Packed
end

/-! The exact cancellation checker. No assumptions on the labels or the route enter its conclusion. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

def settles (n x r : ℕ) :=
  let z := account n x
  (balance n x == (1-fastBase width)*balance n z) &&
    (ledger z (n-1) == 0) && glue n r x z

variable {n x r z : ℕ}

theorem ledger_contribution (h : glue (n+1) r x z = true) (hl : ledger z n = 0)
    (f : ℕ → ℂ) (i : ℕ) (hi : i ≤ n) :
    (ledger z i : ℂ) * f (label (word width x i)) =
      (ledger z i : ℂ) * f (label (word width x (i+1))) := by
  rcases hi.eq_or_lt with a|b
  · rw [a,hl,Int.cast_zero,zero_mul,zero_mul]
  rcases glue_lemma h (Nat.succ_lt_succ b) with e|e
  · rw [e]
  rw [e,Int.cast_zero,zero_mul,zero_mul]

theorem settle_zero (h : settles n x r = true) (f : ℕ → ℂ) :
    evaluate width n x (contribution f) = 0 := by
  cases n with
  | zero => simp [evaluate]
  | succ n =>
    simp only [settles,Bool.and_eq_true,beq_iff_eq,Nat.succ_sub_one] at h
    let z := account (n+1) x
    have hl : ledger z n = 0 := h.1.2
    let g (i : ℕ) := (prev (ledger z) i : ℂ) * f (label (word width x i))
    have ht (i : ℕ) (hi : i ∈ range (n+1)) :
        contribution f (word width x i) = g (i+1) - g i := by
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hc : ledger x i = ledger z i - prev (ledger z) i :=
        ledger_diff hl h.1.1 i hi'
      have hx : prev (ledger z) (i+1) = ledger z i := by simp [prev]
      change (ledger x i:ℂ)*_ = _
      rw [hc,Int.cast_sub,sub_mul,ledger_contribution h.2 hl f i hi']
      unfold g
      rw [hx]
    rw [evaluate,sum_congr rfl ht,sum_range_sub]
    simp [g,prev,hl]

def cancels (n x controls : ℕ) (distances : List ℕ) :=
  settles n (route width n controls distances x) (controls >>> distances.length)

theorem cancel_exact {c : ℕ} {ds : List ℕ} (h : cancels n x c ds = true) (f : ℕ → ℂ) :
    evaluate width n x (contribution f) = 0 := by
  rw [← route_preserves (by decide : 0 < width) n c x ds]
  exact settle_zero h f

end CQC.Cover.Packed
end
