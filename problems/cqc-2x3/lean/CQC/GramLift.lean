import CQC.GramPacked

/-! Sparse column maps and their exact integer evaluation. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

abbrev Column (m : ℕ) := List (Fin m × ℤ)
abbrev Columns (m : ℕ) := List (Column m)

variable {m : ℕ}

def dot (u : Fin m → ℤ) : Column m → ℤ
  | [] => 0
  | (i,b)::t => b*u i + dot u t

def weight : Column m → ℕ
  | [] => 0
  | (_,b)::t => b.natAbs + weight t

def coefficients (x : Column m) (i : Fin m) : ℤ :=
  dot (fun j => if j = i then 1 else 0) x

def applyRows (L : Columns m) (u : Fin m → ℤ) (j : Fin L.length) :=
  dot u (L.get j)

def tiny (L : Columns m) : Bool := L.all (fun x => decide (weight x ≤ 64))

theorem dot_eq (x : Column m) (u : Fin m → ℤ) :
    dot u x = ∑ i, coefficients x i * u i := by
  unfold coefficients
  induction x with
  | nil => simp [dot]
  | cons a x ih =>
    obtain ⟨j,b⟩ := a
    simp only [dot,add_mul,sum_add_distrib,ih,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
      sum_ite_eq,mem_univ,if_true]

theorem dot_abs {a : ℤ} (x : Column m) (u : Fin m → ℤ) (hu : ∀ i, |u i| ≤ a) :
    |dot u x| ≤ (weight x : ℤ) * a := by
  induction x with
  | nil => simp [dot,weight]
  | cons e x ih =>
    obtain ⟨i,b⟩ := e
    rw [weight,Int.natCast_add,Int.natCast_natAbs,add_mul,dot]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)

theorem apply_abs {a : ℤ} (ha : 0 ≤ a) {L : Columns m} (h : tiny L = true)
    (u : Fin m → ℤ) (hu : ∀ i, |u i| ≤ a) (j : Fin L.length) :
    |applyRows L u j| ≤ 64 * a := by
  simp only [tiny,List.all_eq_true,decide_eq_true_eq] at h
  refine (dot_abs (L.get j) u hu).trans (mul_le_mul_of_nonneg_right ?_ ha)
  exact_mod_cast h _ (List.get_mem _ _)

def aggregate (b : ℤ) (u : Fin m → ℤ) : Columns m → ℤ
  | [] => 0
  | t::l => dot u t + b * aggregate b u l

theorem aggregate_eq (b : ℤ) (u : Fin m → ℤ) (L : Columns m) :
    aggregate b u L = code b (applyRows L u) := by
  induction L with
  | nil => simp [aggregate,code]
  | cons x l ih =>
    rw [aggregate,ih]
    exact (code_succ b (applyRows (x::l) u)).symm

theorem dot_code {n : ℕ} (b : ℤ) (x : Column m) (u : Fin m → Fin n → ℤ) :
    dot (fun i => code b (u i)) x = code b (fun j => dot (fun i => u i j) x) := by
  induction x with
  | nil => simp [dot,code]
  | cons a x ih =>
    obtain ⟨k,d⟩ := a
    simp only [dot,ih,code_add,code_const_mul]

end CQC.Cover.Packed
end

/-! Uniform headroom for both stages of a sparse congruence. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {m x : ℕ} {C : List ℕ}

def ceiling : ℤ := 2^207

theorem decoded_bound (h : valid m x C = true) (i j : Fin m) :
    |decoded m x i j| ≤ ceiling := by
  obtain ⟨hn,_,hl,_,_,_⟩ := valid_data h
  have hG := (bound_gram hn C i j).trans
    (mul_le_mul_of_nonneg_right (show (C.length:ℤ) ≤ 256 by exact_mod_cast hl) (sq_nonneg _))
  have hh : |eye m reserve i j| ≤ (reserve:ℤ) := by
    unfold eye
    split
    · exact le_of_eq (abs_of_nonneg (Int.ofNat_nonneg _))
    rw [abs_zero]; exact Int.ofNat_nonneg _
  have hb : (256:ℤ)*(offset:ℤ)^2 + reserve + radius ≤ ceiling := by decide +kernel
  rw [decompose h]
  dsimp only
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ((errors_small h).1 i j)) hb)
  exact (abs_add_le _ _).trans (add_le_add hG hh)

def middle (L : Columns m) (H : Grid m) (i : Fin L.length) (j : Fin m) :=
  applyRows L (fun k => H k j) i

def lifted (L : Columns m) (H : Grid m) : Grid L.length :=
  fun i j => applyRows L (middle L H i) j

theorem middle_bound {L : Columns m} (hl : tiny L = true) (h : valid m x C = true)
    (i : Fin L.length) (j : Fin m) :
    |middle L (decoded m x) i j| ≤ 64*ceiling :=
  apply_abs (by decide +kernel) hl _ (fun k => decoded_bound h k j) i

theorem lifted_bound {L : Columns m} (hl : tiny L = true) (h : valid m x C = true)
    (i j : Fin L.length) :
    |lifted L (decoded m x) i j| ≤ 64*(64*ceiling) :=
  apply_abs (by decide +kernel) hl _ (middle_bound hl h i) j

theorem lifted_entry (L : Columns m) (H : Grid m) (i j : Fin L.length) :
    lifted L H i j =
      ∑ r, ∑ s, coefficients (L.get i) r * coefficients (L.get j) s * H r s := by
  simp only [lifted,middle,applyRows,dot_eq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem room {y : ℤ} (h : |y| ≤ 64*(64*ceiling)) :
    0 ≤ y + (center:ℤ) ∧ y + (center:ℤ) < 2^width := by
  have u : 64*(64*ceiling) ≤ (center:ℤ) := by decide +kernel
  have v : 64*(64*ceiling) + (center:ℤ) < 2^width := by decide +kernel
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> linarith only [u,v,a,b]

end CQC.Cover.Packed
end

/-! Sparse congruence preserves the full complex quadratic form, including singular output matrices. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

open scoped ComplexConjugate

variable {m n : ℕ}

def value (H : Grid m) (z : Fin m → ℂ) : ℝ :=
  ∑ i, ∑ j, (H i j : ℝ) * (conj (z i)*z j).re

def push (L : Columns m) (z : Fin L.length → ℂ) (r : Fin m) :=
  ∑ i : Fin L.length, (coefficients (L.get i) r : ℂ) * z i

theorem commute_four (u : Fin m → Fin m → Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, ∑ r, ∑ s, u i j r s) = ∑ r, ∑ s, ∑ i, ∑ j, u i j r s := by
  calc
    _ = ∑ i, ∑ r, ∑ j, ∑ s, u i j r s := sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ r, ∑ i, ∑ j, ∑ s, u i j r s := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      calc
        _ = ∑ i, ∑ s, ∑ j, u i j r s := sum_congr rfl (fun _ _ => sum_comm)
        _ = _ := sum_comm

theorem re_sum {n : ℕ} (v : Fin n → ℂ) : (∑ i, v i).re = ∑ i, (v i).re := by
  let f : ℂ →+ ℝ := ⟨⟨Complex.re,Complex.zero_re⟩,fun _ _ => Complex.add_re _ _⟩
  exact map_sum f v _

theorem value_complex (H : Grid m) (z : Fin m → ℂ) :
    value H z = (∑ i, ∑ j, (H i j : ℂ)*(conj (z i)*z j)).re := by
  simp [value,re_sum,Complex.mul_re,Complex.mul_im]

theorem congruence_value (L : Columns m) (H : Grid m) (z : Fin L.length → ℂ) :
    value (lifted L H) z = value H (push L z) := by
  rw [value_complex,value_complex]
  congr 1
  simp only [lifted_entry,Int.cast_sum,Int.cast_mul,sum_mul,push,map_sum,map_mul,map_intCast,
    mul_sum]
  rw [commute_four]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem congruence_positive {x : ℕ} {C : List ℕ} (h : valid m x C = true) (L : Columns m)
    (z : Fin L.length → ℂ) : 0 ≤ value (lifted L (decoded m x)) z := by
  rw [congruence_value]
  exact certified h _

end CQC.Cover.Packed
end

/-! A masked shift reads a whole column from a rectangular array of digits. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {n m x w v : ℕ}

theorem word_and (w x y i : ℕ) : word w (x &&& y) i = word w x i &&& word w y i := by
  unfold word
  rw [Nat.shiftLeft_eq,one_mul,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem word_shift (x i j : ℕ) (h : w*(j+1) ≤ v) :
    word v (x >>> (w*j)) i &&& ((1 <<< w)-1) = word w (word v x i) j := by
  rw [word,word,word,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftRight_eq_div_pow]
  have d : 2^w ∣ 2^v := pow_dvd_pow _ (by rw [Nat.mul_succ] at h;omega)
  rw [Nat.mod_mod_of_dvd _ d,Nat.div_div_eq_div_mul,mul_comm (2^(w*j)),← Nat.div_div_eq_div_mul]
  have e : 2^(w*j)*2^w ∣ 2^v := by rw [← pow_add,← Nat.mul_succ]; exact pow_dvd_pow _ h
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (_ % _),
    Nat.mod_mod_of_dvd _ e]

def pull (step w n x j : ℕ) :=
  (x >>> (w*j)) &&& repeatWord step n ((1 <<< w)-1)

theorem pull_eq (hv : 0 < v) {j : ℕ} (hj : w*(j+1) ≤ v) :
    (pull v w n x j:ℤ) =
      code (2^v) (fun i : Fin n => (word w (word v x i) j:ℤ)) := by
  have hw : w ≤ v := by rw [Nat.mul_succ] at hj;omega
  have htop : (1 <<< w)-1 < 2^v := by
    rw [Nat.shiftLeft_eq,one_mul]
    exact (Nat.sub_lt (by positivity) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨ha,hb⟩ := pattern hv htop n
  have he := (Nat.and_le_right (n := x >>> (w*j))).trans_lt ha
  refine (exact_contents he).symm.trans ?_
  apply congrArg (code (2^v))
  funext i
  have hc : word v (repeatWord v n ((1 <<< w)-1)) i = ((1 <<< w)-1) :=
    Int.ofNat_inj.mp (hb i)
  rw [contents,word_and,hc,word_shift _ _ _ hj]

end CQC.Cover.Packed
end

/-! Exact extraction in rectangular arrays, with signed coefficients around a common offset. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

abbrev Rect (m n : ℕ) := Fin m → Fin n → ℤ

variable {m n k x : ℕ}

def rect (s : ℕ) (H : Rect m n) : ℤ :=
  code (2^s) (fun i => code (2^width) (H i))

theorem rect_cols (s : ℕ) (H : Rect m n) :
    rect s H = code (2^width) (fun j => code (2^s) (fun i => H i j)) := by
  simp only [rect,code,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  ring

def addCenter (H : Rect m n) : Rect m n := fun i j => H i j + (center:ℤ)

def bias (s m n : ℕ) := repeatWord s m (repeatWord width n center)

theorem rect_center {s : ℕ} (hs : 0 < s) (H : Rect m n) :
    rect s (addCenter H) = rect s H + (bias s m n : ℤ) := by
  have hw : 0 < width := by decide
  unfold rect addCenter
  simp only [code_add,bias,repeat_eq hs,repeat_eq hw]

theorem stripe_pos (k : ℕ) : 0 < stripe width k := Nat.mul_pos (by decide) (Nat.succ_pos _)

theorem rect_bounds (hn : n ≤ k) (H : Rect m n)
    (h : ∀ i j, |H i j| ≤ 64*(64*ceiling)) (i : Fin m) :
    0 ≤ code (2^width) (addCenter H i) ∧
      code (2^width) (addCenter H i) < 2^stripe width k := by
  obtain ⟨a,b⟩ := packed_bound (pos_base width) (f := addCenter H i) (fun j => room (h i j))
  refine ⟨a,b.trans_le ?_⟩
  rw [stripe,pow_mul]
  exact pow_le_pow_right₀ (by decide +kernel) (hn.trans (Nat.le_succ _))

theorem rect_decode (hn : n ≤ k) (H : Rect m n)
    (h : ∀ i j, |H i j| ≤ 64*(64*ceiling)) (he : (x:ℤ) = rect (stripe width k) (addCenter H))
    (i : Fin m) (j : Fin n) :
    (word width (word (stripe width k) x i) j : ℤ) = H i j + (center:ℤ) := by
  have e := (read_back (rect_bounds hn H h) he).2 i
  exact (read_back (f := addCenter H i) (fun j => room (h i j)) e).2 j

theorem rect_natural (hn : n ≤ k) (H : Rect m n)
    (h : ∀ i j, |H i j| ≤ 64*(64*ceiling)) :
    ((rect (stripe width k) (addCenter H)).toNat:ℤ) = rect (stripe width k) (addCenter H) :=
  Int.toNat_of_nonneg (packed_bound (pos_base _) (rect_bounds hn H h)).1

theorem pull_rect (hn : n ≤ k) (H : Rect m n)
    (h : ∀ i j, |H i j| ≤ 64*(64*ceiling)) (he : (x:ℤ) = rect (stripe width k) (addCenter H))
    (j : Fin n) :
    (pull (stripe width k) width m x j:ℤ) - repeatWord (stripe width k) m center =
      code (2^stripe width k) (fun i => H i j) := by
  have hs := stripe_pos k
  have hj : width*(j.val+1) ≤ stripe width k :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (j.isLt.trans_le hn).le)
  rw [pull_eq hs hj,repeat_eq hs,← code_sub]
  simp only [rect_decode hn H h he,add_sub_cancel_right]

end CQC.Cover.Packed
end

/-! The first sparse product uses entire balanced rows. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {m x : ℕ} {C : List ℕ}

def codedRow (m x : ℕ) (i : Fin m) : ℤ :=
  (word (stripe width m) x i : ℤ) - repeatWord width m center

theorem codedRow_eq (h : valid m x C = true) (i : Fin m) :
    codedRow m x i = code (2^width) (decoded m x i) := by
  have hw : 0 < width := by decide
  have hk : allBits < 2^width := by decide +kernel
  have hl : repeatWord width m allBits < 2^stripe width m := by
    rw [stripe,Nat.pow_mul]
    exact (pattern hw hk m).1.trans_le (Nat.pow_le_pow_right (by positivity) (Nat.le_succ m))
  have hp := pattern (stripe_pos m) hl m
  have e : word (stripe width m) (stencil width m allBits) i = repeatWord width m allBits :=
    Int.ofNat_inj.mp (hp.2 i)
  have hx := (valid_data h).2.2.2.1
  have hm := masked_word hx (stripe width m) i
  rw [e] at hm
  rw [codedRow,repeat_eq hw,← (extract_mask hw hk hm).1,← code_sub]
  rfl

def fastBase (s : ℕ) : ℤ := ((1 <<< s : ℕ) : ℤ)

theorem fastBase_eq (s : ℕ) : fastBase s = 2^s := by
  rw [fastBase,Nat.shiftLeft_eq,one_mul]
  push_cast
  rfl

def halfImage (L : Columns m) (x : ℕ) : ℕ :=
  let s := stripe width L.length
  (aggregate (fastBase s) (codedRow m x) L + (bias s L.length m : ℤ)).toNat

theorem halfImage_eq {L : Columns m} (hm : m ≤ L.length) (hl : tiny L = true)
    (h : valid m x C = true) :
    (halfImage L x:ℤ) = rect (stripe width L.length) (addCenter (middle L (decoded m x))) := by
  have hb (i j) : |middle L (decoded m x) i j| ≤ 64*(64*ceiling) :=
    (middle_bound hl h i j).trans (by decide +kernel)
  have he : aggregate (2^stripe width L.length) (codedRow m x) L =
      rect (stripe width L.length) (middle L (decoded m x)) := by
    rw [aggregate_eq,rect]
    apply congrArg (code _)
    funext i
    rw [applyRows,show codedRow m x = fun j => code (2^width) (decoded m x j)
      from funext (codedRow_eq h)]
    exact dot_code (2^width) (L.get i) (decoded m x)
  unfold halfImage
  dsimp only
  rw [fastBase_eq,he,← rect_center (stripe_pos _)]
  exact rect_natural hm _ hb

end CQC.Cover.Packed
end

/-! The second sparse product evaluates entire columns. A packed equality proves positivity of the uncompressed matrix. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {m x : ℕ} {C : List ℕ}

def codedCol (L : Columns m) (b : ℕ) (j : Fin m) : ℤ :=
  let s := stripe width L.length
  (pull s width L.length b j : ℤ) - repeatWord s L.length center

def raised (L : Columns m) (x : ℕ) : ℕ :=
  (aggregate (fastBase width) (codedCol L (halfImage L x)) L +
    (stencil width L.length center : ℤ)).toNat

theorem raised_eq {L : Columns m} (hm : m ≤ L.length) (hl : tiny L = true)
    (h : valid m x C = true) :
    (raised L x:ℤ) = rect (stripe width L.length) (addCenter (lifted L (decoded m x))) := by
  have hb (i j) : |middle L (decoded m x) i j| ≤ 64*(64*ceiling) :=
    (middle_bound hl h i j).trans (by decide +kernel)
  have hc : codedCol L (halfImage L x) =
      fun j => code (2^stripe width L.length) (fun i => middle L (decoded m x) i j) :=
    funext (pull_rect hm _ hb (halfImage_eq hm hl h))
  have he : aggregate (2^width) (codedCol L (halfImage L x)) L =
      rect (stripe width L.length) (lifted L (decoded m x)) := by
    rw [aggregate_eq,rect_cols]
    apply congrArg (code _)
    funext j
    rw [applyRows,hc]
    exact dot_code _ (L.get j) (fun s i => middle L (decoded m x) i s)
  rw [raised,fastBase_eq,he,show stencil width L.length center = bias (stripe width L.length)
    L.length L.length by rfl,← rect_center (stripe_pos _)]
  exact rect_natural le_rfl _ (lifted_bound hl h)

theorem raised_correct {L : Columns m} (hm : m ≤ L.length) (hl : tiny L = true)
    (h : valid m x C = true) :
    decoded L.length (raised L x) = lifted L (decoded m x) := by
  funext i j
  have h1 := rect_decode le_rfl _ (lifted_bound hl h) (raised_eq hm hl h) i j
  exact (sub_eq_iff_eq_add).mpr h1

theorem certified_image {L : Columns m} (hm : m ≤ L.length) (hl : tiny L = true)
    (h : valid m x C = true) {y : ℕ} (he : raised L x = y) (z : Fin L.length → ℂ) :
    0 ≤ value (decoded L.length y) z := by
  rw [← he,raised_correct hm hl h]
  exact congruence_positive h L z

end CQC.Cover.Packed
end
