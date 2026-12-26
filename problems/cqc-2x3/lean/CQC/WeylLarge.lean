import CQC.WeylSquareCheck

/-! Positivity checks with 120 bits of entry range for the rectangle catalogue. -/

noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed CQC.Cover.Weyl.Square
namespace Large

/- Here the entries can be larger than in the cap tests. Trading 24 bits
of scalar precision for 24 bits of matrix range keeps the same slot width.
The embedded matrix proof and the collection algorithm are shared. -/
def shade : ℕ := 1 <<< 120
def lightMask : ℕ := (1 <<< 121) - 1

def removeScale (m x : ℕ) :=
  (((x:ℤ) - stencil width m center) / CQC.Cover.Packed.scale + stencil width m shade).toNat

def reduceOK (m x : ℕ) : Bool :=
  let y := removeScale m x
  (x &&& stencil width m allBits == x) &&
  (y &&& stencil width m lightMask == y) &&
  ((x:ℤ) - stencil width m center == ((y:ℤ) - stencil width m shade) * CQC.Cover.Packed.scale)

def reduced (m x : ℕ) : Grid m :=
  fun i j => grid width m (removeScale m x) i j - (shade:ℤ)

theorem reduced_span (h : reduceOK m x = true) :
    CQC.Cover.Packed.image width (reduced m x) = (removeScale m x:ℤ) - stencil width m shade ∧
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
    decoded m x = fun i j => (CQC.Cover.Packed.scale:ℤ)*reduced m x i j := by
  obtain ⟨a,b⟩ := reduced_span h
  simp only [reduceOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨f,g⟩ := read_matrix h.1.1
  apply image_unique (w := width)
  · rw [f,h.2,← a,mul_comm]
    simp only [CQC.Cover.Packed.image,code_const_mul]
  intro i j
  have e : (center:ℤ) + CQC.Cover.Packed.scale * (shade:ℤ) < 2^width := by decide +kernel
  refine (abs_sub _ _).trans_lt ((add_le_add (g i j) ?_).trans_lt e)
  rw [abs_mul,abs_of_nonneg (Int.ofNat_nonneg _)]
  exact mul_le_mul_of_nonneg_left (b i j) (Int.ofNat_nonneg _)

theorem reduced_positive (h : reduceOK m x = true)
    (p : ∀ z, 0 ≤ value (decoded m x) z) (z : Fin m → ℂ) :
    0 ≤ value (reduced m x) z := by
  have hp : 0 < (CQC.Cover.Packed.scale:ℝ) := by exact_mod_cast (show 0 < CQC.Cover.Packed.scale by decide +kernel)
  have e : value (decoded m x) z = (CQC.Cover.Packed.scale:ℝ) * value (reduced m x) z := by
    simp only [value,reduce_exact h,Int.cast_mul,Int.cast_natCast,mul_sum,mul_assoc]
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← e]
  exact p z

section
variable {n x : ℕ}

/-- The weighted table for a matrix with one padding slot on every row. -/
def matrixBatch (n x : ℕ) (k : ℤ) (l r : ℕ) :=
  let a := (removeScale n x:ℤ) - stencil width n shade
  outerBatch n (n+1) (k*a) l r

def light (k : ℤ) := |k| ≤ 2^36

theorem light_bound {k : ℤ} (hk : light k) {z : ℤ} (hz : |z| ≤ (shade:ℤ)) :
    |k*z| < (origin:ℤ) := by
  have h : (2:ℤ)^36 * shade < origin := by decide +kernel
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
end

def ordinary (z : Words) (x : ℕ) (k : ℤ) :=
  matrixBatch z.length x k
    (collect (stripe width z.length) (z.map leftCode))
    (collect width (z.map key))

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

theorem matrix_sign {z : Words} (hz : short z = true) {x : ℕ}
    (h : reduceOK z.length x = true) (p : ∀ y, 0 ≤ value (decoded z.length x) y)
    {k : ℤ} (hk : light k) (hn : 0 ≤ k)
    {q : Plan} {r : Batch} (he : q.proves (ordinary z x k) r 0 = true) : Minus r := by
  intro w hw
  have e := trace_transfer (u := capUnits) he (lift w)
  have goal : 0 ≤ ((ordinary z x k).eval (capUnits.functional (lift w))).re := by
    rw [ordinary_eval capUnits (lift w) hz h hk,← orbit_mul,orbit_lift]
    apply orbit_pos _ hw
    intro v hv
    have hp := reduced_positive h p (fun i => capUnits.monomial (lift v) (z.get i))
    rw [value_complex] at hp
    simp only [capUnits.star_monomial (lift_star hv.1),Complex.mul_re (k:ℂ),Complex.intCast_re,
      Complex.intCast_im,zero_mul,sub_zero]
    exact mul_nonneg (by exact_mod_cast hn) hp
  linarith only [e,goal]

end Large

end CQC.Cover.Weyl.Rectangle
