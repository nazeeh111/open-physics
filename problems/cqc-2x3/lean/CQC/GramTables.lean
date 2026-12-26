import CQC.GramLift
import CQC.GramNetwork

/-! Exact rescaling of positive forms by the common power of two. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {m x : ℕ}

def scale : ℕ := 1 <<< 80
def shade : ℕ := 1 <<< 96
def lightMask : ℕ := (1 <<< 97) - 1

def removeScale (m x : ℕ) :=
  (((x:ℤ) - stencil width m center) / scale + stencil width m shade).toNat

def reduceOK (m x : ℕ) : Bool :=
  let y := removeScale m x
  (x &&& stencil width m allBits == x) &&
  (y &&& stencil width m lightMask == y) &&
  ((x:ℤ) - stencil width m center == ((y:ℤ) - stencil width m shade) * scale)

def reduced (m x : ℕ) : Grid m :=
  fun i j => grid width m (removeScale m x) i j - (shade:ℤ)

theorem reduced_span (h : reduceOK m x = true) :
    image width (reduced m x) = (removeScale m x:ℤ) - stencil width m shade ∧
    ∀ i j, |reduced m x i j| ≤ (shade:ℤ) := by
  simp only [reduceOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨a,b⟩ := extract_grid (by decide : 0 < width)
    (show lightMask < 2^width by decide +kernel) h.1.2
  refine ⟨?_,fun i j => ?_⟩
  · rw [← a,← image_const (by decide : 0 < width),← image_sub]
    rfl
  have e : (lightMask:ℤ) ≤ 2*(shade:ℤ) := by decide +kernel
  rw [reduced,abs_le]
  constructor <;> linarith only [(b i j).1,(b i j).2,e]

theorem reduce_exact (h : reduceOK m x = true) :
    decoded m x = fun i j => (scale:ℤ)*reduced m x i j := by
  obtain ⟨a,b⟩ := reduced_span h
  simp only [reduceOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨f,g⟩ := read_matrix h.1.1
  apply image_unique (w := width)
  · rw [f,h.2,← a,mul_comm]
    simp only [image,code_const_mul]
  intro i j
  have e : (center:ℤ) + scale * (shade:ℤ) < 2^width := by decide +kernel
  refine (abs_sub _ _).trans_lt ((add_le_add (g i j) ?_).trans_lt e)
  rw [abs_mul,abs_of_nonneg (Int.ofNat_nonneg _)]
  exact mul_le_mul_of_nonneg_left (b i j) (Int.ofNat_nonneg _)

theorem reduced_positive (h : reduceOK m x = true)
    (p : ∀ z, 0 ≤ value (decoded m x) z) (z : Fin m → ℂ) :
    0 ≤ value (reduced m x) z := by
  have hp : 0 < (scale:ℝ) := by exact_mod_cast (show 0 < scale by decide +kernel)
  have e : value (decoded m x) z = (scale:ℝ) * value (reduced m x) z := by
    simp only [value,reduce_exact h,Int.cast_mul,Int.cast_natCast,mul_sum,mul_assoc]
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← e]
  exact p z

end CQC.Cover.Packed
end

/-! Row-major evaluation of a balanced table, with arbitrary dimensions. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {m n v x : ℕ}

theorem eval_slice (d x i j : ℕ) (hj : j < d) :
    word width x (d*i+j) = word width (word (width*d) x i) j := by
  have hl := word_shift (v := width*d) (w := width) x i j (Nat.mul_le_mul_left width hj)
  rw [← hl,word,word,← Nat.shiftRight_add,add_comm (width*j),Nat.mul_add,← Nat.mul_assoc]
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_trans
    (Nat.le_mul_of_pos_right width (Nat.succ_pos j)) (Nat.mul_le_mul_left _ hj)))).symm

theorem sum_table {α : Type} [AddCommMonoid α] (m n : ℕ) (f : ℕ → α) :
    (∑ i ∈ range (m*n), f i) = ∑ i : Fin m, ∑ j : Fin n, f (n*i+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last]
    rw [Fin.sum_univ_eq_sum_range (fun q => f (n*m+q)) n,mul_comm n m]

def table (A : Rect m n) : ℤ := rect (width*n) A

theorem table_bound (A : Rect m n)
    (h : ∀ i j, 0 ≤ A i j ∧ A i j < 2^width) (i : Fin m) :
    0 ≤ code (2^width) (A i) ∧ code (2^width) (A i) < 2^(width*n) := by
  rw [pow_mul]
  exact packed_bound (pos_base _) (h i)

theorem table_value (A : Rect m n)
    (h : ∀ i j, 0 ≤ A i j ∧ A i j < 2^width)
    (e : (x:ℤ) = table A) (f : ℕ → ℂ) :
    evaluate width (m*n) x f = ∑ i, ∑ j, f (A i j).toNat := by
  rw [evaluate,sum_table]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hi := (read_back (table_bound A h) e).2 i
  have hj := (read_back (h i) hi).2 j
  rw [eval_slice n x i j j.isLt]
  rw [← hj]
  rfl

theorem table_center (m n : ℕ) :
    table (fun _ : Fin m => fun _ : Fin n => (center:ℤ)) =
      (repeatWord width (m*n) center : ℤ) := by
  have hw : 0 < width := by decide
  rw [repeat_eq hw]
  simp only [table,rect,code,sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (center:ℤ)*(2^width)^i)]
  rw [sum_table]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [pow_add,pow_mul,pow_mul]
  ring

end CQC.Cover.Packed
end

/-! Decoding a table of bounded coefficients and label indices. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

def alphabet : ℕ := 1 <<< labelBits
def cell (a : ℤ) (k : ℕ) : ℤ := (a+(origin:ℤ))*alphabet + k

theorem center_eq : (center:ℤ) = (origin:ℤ)*alphabet := by decide +kernel

theorem cell_sum (a : ℤ) (k : ℕ) :
    cell a k = a*alphabet + k + center := by
  rw [cell,center_eq]
  ring

theorem cell_nat {a : ℤ} (ha : |a| < (origin:ℤ)) (k : ℕ) :
    (cell a k).toNat = k + alphabet*(a+origin).toNat := by
  have h : 0 ≤ a + (origin:ℤ) := by linarith only [(abs_lt.mp ha).1]
  have e : 0 ≤ cell a k :=
    add_nonneg (mul_nonneg h (Int.ofNat_nonneg _)) (Int.ofNat_nonneg _)
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg e,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg h,cell]
  ring

theorem cell_bounds {a : ℤ} {k : ℕ} (ha : |a| < (origin:ℤ)) (hk : k < alphabet) :
    0 ≤ cell a k ∧ cell a k < 2^width := by
  have hs : 0 < (alphabet:ℤ) := by decide +kernel
  have hx : (k:ℤ) < alphabet := by exact_mod_cast hk
  have hd : a + (origin:ℤ) + 1 ≤ 2*origin := by have h := abs_lt.mp ha;omega
  have he : 2*(origin:ℤ)*alphabet = 2^width := by decide +kernel
  rw [cell]
  constructor
  · exact add_nonneg (mul_nonneg (by linarith only [(abs_lt.mp ha).1]) hs.le) (Int.ofNat_nonneg _)
  linarith only [hx,he,mul_le_mul_of_nonneg_right hd hs.le]

theorem cell_digits {a : ℤ} {k : ℕ} (ha : |a| < (origin:ℤ)) (hk : k < alphabet) :
    label (cell a k).toNat = k ∧ amount (cell a k).toNat = a := by
  have he : alphabet = 2^labelBits := by decide +kernel
  have h : 0 ≤ a + (origin:ℤ) := by linarith only [(abs_lt.mp ha).1]
  rw [cell_nat ha]
  constructor
  · rw [label,labelMask,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,← he,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  rw [amount,Nat.shiftRight_eq_div_pow,← he,Nat.add_mul_div_left _ _ (by decide +kernel),
    Nat.div_eq_of_lt hk,zero_add,Int.toNat_of_nonneg h,add_sub_cancel_right]

theorem cell_contribution {a : ℤ} {k : ℕ} (ha : |a| < (origin:ℤ)) (hk : k < alphabet)
    (f : ℕ → ℂ) :
    contribution f (cell a k).toNat = (a:ℂ) * f k := by
  obtain ⟨h,e⟩ := cell_digits ha hk
  rw [contribution,h,e]

theorem table_contribution {m n x : ℕ} (A : Rect m n) (L : Fin m → Fin n → ℕ)
    (ha : ∀ i j, |A i j| < (origin:ℤ)) (hl : ∀ i j, L i j < alphabet)
    (he : (x:ℤ) = table (fun i j => cell (A i j) (L i j))) (f : ℕ → ℂ) :
    evaluate width (m*n) x (contribution f) = ∑ i, ∑ j, (A i j:ℂ) * f (L i j) := by
  rw [table_value _ (fun i j => cell_bounds (ha i j) (hl i j)) he]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => cell_contribution (ha _ _) (hl _ _) _))

end CQC.Cover.Packed
end

/-! Generating and concatenating lists of weighted monomials without unpacking their individual coefficients. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {m n : ℕ}

def emit (n : ℕ) (coeffs labels : ℤ) :=
  (coeffs*alphabet + labels + (repeatWord width n center:ℤ)).toNat

theorem table_add (A B : Rect m n) :
    table (fun i j => A i j + B i j) = table A + table B := by
  simp only [table,rect,code_add]

theorem table_scale (x : ℤ) (A : Rect m n) :
    table (fun i j => x*A i j) = x * table A := by
  simp only [table,rect,code_const_mul]

theorem table_cells (A : Rect m n) (L : Fin m → Fin n → ℕ) :
    table (fun i j => cell (A i j) (L i j)) =
      table A * alphabet + table (fun i j => (L i j:ℤ)) + (repeatWord width (m*n) center:ℤ) := by
  simp only [cell_sum,table_add,table_center]
  rw [mul_comm _ (alphabet:ℤ),← table_scale]
  simp only [mul_comm (alphabet:ℤ)]

theorem emit_correct (A : Rect m n) (L : Fin m → Fin n → ℕ)
    (ha : ∀ i j, |A i j| < (origin:ℤ)) (hl : ∀ i j, L i j < alphabet)
    {a l : ℤ} (h1 : a = table A) (h2 : l = table (fun i j => (L i j:ℤ))) (f : ℕ → ℂ) :
    evaluate width (m*n) (emit (m*n) a l) (contribution f) = ∑ i, ∑ j, (A i j:ℂ) * f (L i j) := by
  apply table_contribution _ _ ha hl _ f
  rw [emit,h1,h2,← table_cells]
  exact Int.toNat_of_nonneg (packed_bound (pos_base _) (table_bound _
    (fun i j => cell_bounds (ha i j) (hl i j)))).1

structure Batch where
  length : ℕ
  data : ℕ

def Batch.eval (a : Batch) (f : ℕ → ℂ) := evaluate width a.length a.data (contribution f)
def Batch.merge (a b : Batch) : Batch :=
  ⟨a.length+b.length,(a.data % (1 <<< (width*a.length))) + (b.data <<< (width*a.length))⟩

theorem first_digit {n i : ℕ} (x y : ℕ) (hi : i < n) :
    word width (x % (1 <<< (width*n)) + (y <<< (width*n))) i = word width x i := by
  rw [word_eq,word_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,mul_comm y,
    ← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self x]
  have d : (2^width)^i * 2^width ∣ (2:ℕ)^(width*n) := by
    rw [← pow_succ,pow_mul]
    exact pow_dvd_pow _ hi
  rw [← Nat.mod_mod_of_dvd (x % _ + _ * _) d,Nat.add_mul_mod_self_left,Nat.mod_mod,
    Nat.mod_mod_of_dvd _ d]

theorem second_digit (n i x y : ℕ) :
    word width (x % (1 <<< (width*n)) + (y <<< (width*n))) (n+i) = word width y i := by
  rw [word_eq,word_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,mul_comm y,pow_mul,
    pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),zero_add]

theorem Batch.eval_merge (a b : Batch) (f : ℕ → ℂ) :
    (a.merge b).eval f = a.eval f + b.eval f := by
  simp only [eval,merge,evaluate,sum_range_add,second_digit]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [first_digit _ _ (mem_range.mp hi)]

end CQC.Cover.Packed
end

/-! Packing the sum of a row label and a column label, including the separating digit. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {m n : ℕ}

def addressCode (s : ℕ) (a : Fin n → ℕ) :=
  code (2^s) (fun i => (a i:ℤ))

theorem collect_code (s : ℕ) (l : List ℕ) :
    (collect s l:ℤ) = addressCode s l.get := by
  induction l with
  | nil => simp [collect,addressCode,code]
  | cons a l ih =>
    rw [collect,Nat.shiftLeft_eq,Int.natCast_add,Int.natCast_mul,ih,
      Int.natCast_pow,show ((2:ℕ):ℤ) = 2 by rfl,mul_comm]
    exact (code_succ (2^s) (fun i => ((a::l).get i:ℤ))).symm

def across (m n l r : ℕ) :=
  l * repeatWord width n 1 + r * repeatWord (width*n) m 1

theorem table_outer (a : Fin m → ℤ) (b : Fin n → ℤ) :
    table (fun i j => a i*b j) =
    code (2^(width*n)) a * code (2^width) b := by
  unfold table rect
  simp_rw [code_const_mul]
  rw [code]
  conv_rhs => lhs;rw [code]
  rw [sum_mul]
  exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)

theorem address_table (hn : 0 < n) (a : Fin m → ℕ) (b : Fin n → ℕ)
    {l r : ℕ} (hl : (l:ℤ) = addressCode (width*n) a) (hr : (r:ℤ) = addressCode width b) :
    (across m n l r:ℤ) = table (fun i j => ((a i + b j:ℕ):ℤ)) := by
  have hw : 0 < width := by decide
  have hs := Nat.mul_pos hw hn
  simp only [across,Int.natCast_add,Int.natCast_mul,hl,hr,repeat_eq hw,repeat_eq hs,
    Int.natCast_one,table_add,addressCode]
  rw [← table_outer, mul_comm (code (2^width) (fun j => (b j:ℤ))),← table_outer]
  simp only [mul_one,one_mul]

def extend (a : Fin n → ℤ) : Fin (n+1) → ℤ :=
  Fin.snoc (α := fun _ => ℤ) a 0

theorem extend_code (a : Fin n → ℤ) (b : ℤ) : code b (extend a) = code b a := by
  rw [code,Fin.sum_univ_castSucc]
  simp only [extend,Fin.snoc_castSucc,Fin.snoc_last,Fin.coe_castSucc,zero_mul,add_zero,code]

def planar (H : Grid n) : Rect n (n+1) := fun i => extend (H i)

theorem planar_table (H : Grid n) : table (planar H) = image width H := by
  simp only [table,rect,planar,extend_code,image,stripe]

def extendLabel (a : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) a 0

theorem address_extend (a : Fin n → ℕ) : addressCode width (extendLabel a) = addressCode width a := by
  rw [addressCode,code,Fin.sum_univ_castSucc]
  simp only [extendLabel,Fin.snoc_castSucc,Fin.snoc_last,Fin.coe_castSucc,Int.cast_zero,
    Int.natCast_zero,zero_mul,add_zero,addressCode,code]

def outerBatch (m n : ℕ) (a : ℤ) (l r : ℕ) : Batch :=
  ⟨m*n,emit (m*n) a (across m n l r)⟩

theorem outer_eval (hn : 0 < n) (A : Rect m n) (u : Fin m → ℕ) (v : Fin n → ℕ)
    {a : ℤ} {l r : ℕ} (ha : a = table A)
    (hl : (l:ℤ) = addressCode (width*n) u) (hr : (r:ℤ) = addressCode width v)
    (hb : ∀ i j, |A i j| < (origin:ℤ)) (hk : ∀ i j, u i+v j < alphabet)
    (f : ℕ → ℂ) :
    (outerBatch m n a l r).eval f = ∑ i, ∑ j, (A i j:ℂ) * f (u i+v j) :=
  emit_correct _ _ hb hk ha (address_table hn u v hl hr) f

end CQC.Cover.Packed
end

/-! The packed polynomial of an entire matrix, including the extra column for safe multiplication. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {n x : ℕ}

/-- The weighted table for a matrix with one padding slot on every row. -/
def matrixBatch (n x : ℕ) (k : ℤ) (l r : ℕ) :=
  let a := (removeScale n x:ℤ) - stencil width n shade
  outerBatch n (n+1) (k*a) l r

def light (k : ℤ) := |k| ≤ 2^60

theorem light_bound {k : ℤ} (hk : light k) {z : ℤ} (hz : |z| ≤ (shade:ℤ)) :
    |k*z| < (origin:ℤ) := by
  have h : (2:ℤ)^60 * shade < origin := by decide +kernel
  rw [abs_mul]
  exact (mul_le_mul hk hz (abs_nonneg _) (by positivity)).trans_lt h

theorem matrix_eval {k : ℤ} (h : reduceOK n x = true) (hk : light k)
    (u v : Fin n → ℕ) {l r : ℕ}
    (hl : (l:ℤ) = addressCode (stripe width n) u) (hr : (r:ℤ) = addressCode width v)
    (hu : ∀ i, u i < 2^63) (hv : ∀ i, v i < 2^63) (f : ℕ → ℂ) :
    (matrixBatch n x k l r).eval f =
      (k:ℂ) * ∑ i, ∑ j, (reduced n x i j:ℂ) * f (u i+v j) := by
  obtain ⟨he,hb⟩ := reduced_span h
  let A := planar (reduced n x)
  have ha : k * ((removeScale n x:ℤ) - stencil width n shade) =
      table (fun i j => k*A i j) := by rw [table_scale,← he];exact congrArg _ (planar_table _).symm
  have hp (i : Fin n) (j : Fin (n+1)) : |k*A i j| < (origin:ℤ) := by
    apply light_bound hk
    cases j using Fin.lastCases with
    | last => simp [A,planar,extend]
    | cast i' => simpa only [A,planar,extend,Fin.snoc_castSucc] using hb i i'
  have hq (i : Fin n) (j : Fin (n+1)) : u i + extendLabel v j < alphabet := by
    have hb' : extendLabel v j < 2^63 := by
      cases j using Fin.lastCases with
      | last => simp [extendLabel]
      | cast j' => simpa only [extendLabel,Fin.snoc_castSucc] using hv j'
    exact (Nat.add_lt_add (hu i) hb').trans_le (by decide +kernel)
  have hx : (r:ℤ) = addressCode width (extendLabel v) := hr.trans (address_extend _).symm
  rw [matrixBatch,outer_eval (Nat.succ_pos _) _ u (extendLabel v) ha hl hx hp hq,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_castSucc]
  simp only [A,planar,extend,extendLabel,Fin.snoc_castSucc,Fin.snoc_last,mul_zero,Int.cast_zero,
    zero_mul,add_zero,mul_sum,Int.cast_mul,mul_assoc]

end CQC.Cover.Packed
end

/-! Wordwise operations lift a permutation of the exponent coordinates to all rows. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

theorem and_truncate (x m b : ℕ) (hm : m < 2^b) :
    x &&& m = x % 2^b &&& m := by
  have h1 := Nat.and_mod_two_pow (a := x) (b := m) (n := b)
  rw [Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt (Nat.and_le_right.trans_lt hm)] at h1
  exact h1

theorem inner_right {d b m n i : ℕ} (hd : d+b = width) (hm : m < 2^b)
    (hi : i < n) (x : ℕ) :
    word width ((x >>> d) &&& repeatWord width n m) i =
      (word width x i >>> d) &&& m := by
  have he : b ≤ width := by omega
  have hv : m < 2^width := hm.trans_le (Nat.pow_le_pow_right (by decide) he)
  rw [word_and,repeating hv hi,and_truncate _ m b hm,and_truncate (word _ _ _ >>> d) m b hm]
  congr 1
  rw [word,word,Nat.shiftLeft_eq,one_mul,← Nat.shiftRight_add,add_comm d,
    Nat.shiftRight_add,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 he)]
  rw [Nat.shiftRight_eq_div_pow _ d,Nat.shiftRight_eq_div_pow _ d]
  have eq : 2^width = (2:ℕ)^d * 2^b := by rw [← pow_add,hd]
  rw [eq,Nat.mod_mul_right_div_self,Nat.mod_mod]

theorem inner_left {d b m n i : ℕ} (hd : d+b = width) (hm : m < 2^b)
    (hi : i < n) (x : ℕ) :
    word width ((x &&& repeatWord width n m) <<< d) i =
      word width (x &&& repeatWord width n m) i <<< d := by
  have he : b ≤ width := by omega
  have hv : m < 2^width := hm.trans_le (Nat.pow_le_pow_right (by decide) he)
  let y := x &&& repeatWord width n m
  have hy : y &&& repeatWord width n m = y := by
    unfold y
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨e,h⟩ := extract_mask (by decide : 0 < width) hv hy
  have hn (j : Fin n) : 0 ≤ (2:ℤ)^d * contents width n y j ∧
      (2:ℤ)^d * contents width n y j < 2^width := by
    refine ⟨mul_nonneg (by positivity) (h j).1,?_⟩
    have prod : (2:ℤ)^d * 2^b = 2^width := by rw [← pow_add,hd]
    rw [← prod]
    exact mul_lt_mul_of_pos_left ((h j).2.trans_lt (by exact_mod_cast hm)) (by positivity)
  have ee : ((y <<< d:ℕ):ℤ) =
      code (2^width) (fun j : Fin n => (2:ℤ)^d * contents width n y j) := by
    rw [code_const_mul,e,Nat.shiftLeft_eq,mul_comm]
    push_cast
    rfl
  have hs := (read_back hn ee).2 ⟨i,hi⟩
  apply Int.ofNat_inj.mp
  rw [Nat.shiftLeft_eq (word width _ i),mul_comm]
  push_cast
  exact hs

def nibbleSwap (d m x : ℕ) :=
  let y := (x ^^^ (x >>> (4*d))) &&& m
  x ^^^ y ^^^ (y <<< (4*d))

theorem lift_swap {d m n i : ℕ} (hd : 4*d ≤ width)
    (hm : m < 2^(width-4*d)) (hi : i < n) (x : ℕ) :
    word width (nibbleSwap d (repeatWord width n m) x) i =
      nibbleSwap d m (word width x i) := by
  have he := Nat.add_sub_of_le hd
  have hv : m < 2^width := hm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have e : word width ((x ^^^ (x >>> (4*d))) &&& repeatWord width n m) i =
      (word width x i ^^^ (word width x i >>> (4*d))) &&& m := by
    rw [Nat.and_xor_distrib_right,word_xor,word_and,repeating hv hi,inner_right he hm hi,
      Nat.and_xor_distrib_right]
  unfold nibbleSwap
  dsimp only
  rw [word_xor,word_xor,inner_left he hm hi,e]

end CQC.Cover.Packed
end

/-! The two permutations of fifteen variables leave every coefficient digit unchanged. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

def originOf (d m i : ℕ) :=
  if word 4 m i = 15 then i+d else
    if d ≤ i ∧ word 4 m (i-d) = 15 then i-d else i

def validPosition (d m i : ℕ) : Prop :=
  (word 4 m i = 0 ∨ word 4 m i = 15) ∧
    (d ≤ i → (word 4 m (i-d) = 0 ∨ word 4 m (i-d) = 15) ∧
      (word 4 m (i-d) = 15 → word 4 m i = 0))

instance (d m i : ℕ) : Decidable (validPosition d m i) := by
  unfold validPosition
  infer_instance

theorem atom_shifted (d m x i : ℕ) :
    word 4 ((x ^^^ (x >>> (4*d))) &&& m) i =
      (word 4 x i ^^^ word 4 x (i+d)) &&& word 4 m i := by
  rw [word_and,word_xor,word_east]

theorem mask_all (x i : ℕ) : word 4 x i &&& 15 = word 4 x i := and_saturated _ _ _

theorem mask_pair (x i j : ℕ) :
    (word 4 x i ^^^ word 4 x j) &&& 15 = word 4 x i ^^^ word 4 x j := by
  rw [Nat.and_xor_distrib_right,mask_all,mask_all]

theorem nibble_value (d m x i : ℕ) (h : validPosition d m i) :
    word 4 (nibbleSwap d m x) i = word 4 x (originOf d m i) := by
  simp only [nibbleSwap,word_xor,word_west,atom_shifted,originOf]
  by_cases he : d ≤ i
  · obtain ⟨g,t⟩ := h.2 he
    rcases g with q|q
    · rcases h.1 with u|u <;> simp [he,u,q,mask_pair,left_xor_cancel]
    have p := t q
    simp [he,p,q,mask_pair,right_xor_cancel]
  rcases h.1 with u|u <;> simp [he,u,mask_pair,left_xor_cancel]

theorem shift_zero {a : ℕ} (h : a < 2^labelBits) :
    a >>> labelBits = 0 := by rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h]

theorem nibble_amount (d m x : ℕ) (h : m*2^(4*d) < 2^labelBits) :
    amount (nibbleSwap d m x) = amount x := by
  let y := (x ^^^ (x >>> (4*d))) &&& m
  have h1 : y * 2^(4*d) < 2^labelBits :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ Nat.and_le_right) h
  have h2 : y < 2^labelBits := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt h1
  have h3 : y <<< (4*d) < 2^labelBits := by rw [Nat.shiftLeft_eq];exact h1
  change amount (x ^^^ y ^^^ (y <<< (4*d))) = _
  rw [amount,amount,Nat.shiftRight_xor_distrib,Nat.shiftRight_xor_distrib,shift_zero h2,
    shift_zero h3,Nat.xor_zero,Nat.xor_zero]

theorem word_label (x : ℕ) (i : Fin 15) :
    word 4 (label x) i = word 4 x i := by
  have h : ∀ j : Fin 15, word 4 labelMask j = 15 := by decide +kernel
  rw [label,word_and,h,mask_all]

def leftMask : ℕ := 15 <<< 4 ||| 15 <<< 16 ||| 15 <<< 28 ||| 15 <<< 40
def rightMask : ℕ := 15 <<< 12 ||| 15 <<< 16 ||| 15 <<< 20
def bottomMask : ℕ := 15 <<< 52

def flipLeft (x : ℕ) := nibbleSwap 1 leftMask x
def flipRight (x : ℕ) := nibbleSwap 1 bottomMask (nibbleSwap 3 rightMask x)

theorem amount_left (x : ℕ) : amount (flipLeft x) = amount x :=
  nibble_amount _ _ _ (by decide +kernel)

theorem amount_right (x : ℕ) : amount (flipRight x) = amount x := by
  rw [flipRight,nibble_amount _ _ _ (by decide +kernel),nibble_amount _ _ _ (by decide +kernel)]

end CQC.Cover.Packed
end

/-! Applying two independently selected variable reflections before the exact cancellation test. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

def leftData (n x : ℕ) := nibbleSwap 1 (repeatWord width n leftMask) x
def rightData (n x : ℕ) :=
  nibbleSwap 1 (repeatWord width n bottomMask) (nibbleSwap 3 (repeatWord width n rightMask) x)

theorem leftData_word {i n : ℕ} (hi : i < n) (x : ℕ) :
    word width (leftData n x) i = flipLeft (word width x i) :=
  lift_swap (by decide) (by decide +kernel) hi x

theorem rightData_word {i n : ℕ} (hi : i < n) (x : ℕ) :
    word width (rightData n x) i = flipRight (word width x i) := by
  rw [rightData,flipRight,lift_swap (by decide) (by decide +kernel) hi,
    lift_swap (by decide) (by decide +kernel) hi]

def leftRow (i : ℕ) := originOf 1 leftMask i
def rightRow (i : ℕ) := originOf 3 rightMask (originOf 1 bottomMask i)

theorem coordinate_left (i : Fin 15) (x : ℕ) :
    word 4 (flipLeft x) i = word 4 x (leftRow i) := by
  have h : ∀ j : Fin 15, validPosition 1 leftMask j := by decide +kernel
  exact nibble_value _ _ _ _ (h i)

theorem coordinate_right (i : Fin 15) (x : ℕ) :
    word 4 (flipRight x) i = word 4 x (rightRow i) := by
  have a : ∀ j : Fin 15, validPosition 1 bottomMask j := by decide +kernel
  have b : ∀ j : Fin 15, validPosition 3 rightMask (originOf 1 bottomMask j) := by decide +kernel
  rw [flipRight,nibble_value _ _ _ _ (a i),nibble_value _ _ _ _ (b i)]
  rfl

def Batch.normalize (p : Batch) (control : ℕ) : Batch :=
  let y := pick p.length control (leftData p.length p.data) p.data
  ⟨p.length,pick p.length (control >>> 1) (rightData p.length y) y⟩

def Respect (f : ℕ → ℂ) :=
  (∀ x, contribution f (flipLeft x) = contribution f x) ∧
  (∀ x, contribution f (flipRight x) = contribution f x)

theorem Batch.eval_normalize (p : Batch) (control : ℕ) {f : ℕ → ℂ} (h : Respect f) :
    (p.normalize control).eval f = p.eval f := by
  simp only [eval,normalize,evaluate]
  apply sum_congr rfl
  intro i hi
  have h1 := mem_range.mp hi
  simp only [pick_word,rightData_word h1,leftData_word h1]
  split <;> split <;> simp only [h.1,h.2]

def Batch.verified (p : Batch) (control : ℕ) (distances : List ℕ) :=
  cancels p.length (p.normalize control).data (control >>> 2) distances

theorem Batch.zero {p : Batch} {c : ℕ} {ds : List ℕ}
    (e : p.verified c ds = true) {f : ℕ → ℂ} (h : Respect f) : p.eval f = 0 := by
  rw [← p.eval_normalize c h]
  exact cancel_exact e _

end CQC.Cover.Packed
end
