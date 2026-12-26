import CQC.GramTables
import CQC.WeylMatrix

/-! Allow a separately packed monomial multiplier in each matrix cell. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {n x : ℕ}

def extraBatch (n x : ℕ) (k : ℤ) (l r d : ℕ) :=
  let a := (removeScale n x:ℤ) - stencil width n shade
  let b := across n (n+1) l r
  (⟨n*(n+1),emit (n*(n+1)) (k*a) ((b+d:ℕ):ℤ)⟩ : Batch)

def extraCells (u v : Fin n → ℕ) (d : Fin n → Fin (n+1) → ℕ) (i : Fin n) (j : Fin (n+1)) :=
  u i + extendLabel v j + d i j

theorem extra_eval {k : ℤ} (h : reduceOK n x = true) (hk : light k)
    (u v : Fin n → ℕ) (D : Fin n → Fin (n+1) → ℕ) {l r d : ℕ}
    (hl : (l:ℤ) = addressCode (stripe width n) u) (hr : (r:ℤ) = addressCode width v)
    (hd : (d:ℤ) = table (fun i j => (D i j:ℤ)))
    (hu : ∀ i, u i < 2^61) (hv : ∀ i, v i < 2^61) (hf : ∀ i j, D i j < 2^61)
    (f : ℕ → ℂ) :
    (extraBatch n x k l r d).eval f =
      (k:ℂ) * ∑ i, ∑ j, (reduced n x i j:ℂ) * f (u i+v j + D i j.castSucc) := by
  obtain ⟨he,hb⟩ := reduced_span h
  let A := planar (reduced n x)
  have ha : k * ((removeScale n x:ℤ) - stencil width n shade) =
      table (fun i j => k*A i j) := by rw [table_scale,← he];exact congrArg _ (planar_table _).symm
  have hp (i : Fin n) (j : Fin (n+1)) : |k*A i j| < (origin:ℤ) := by
    apply light_bound hk
    cases j using Fin.lastCases with
    | last => simp [A,planar,extend]
    | cast i' => simpa only [A,planar,extend,Fin.snoc_castSucc] using hb i i'
  have hq (i : Fin n) (j : Fin (n+1)) : extraCells u v D i j < alphabet := by
    have hb' : extendLabel v j < 2^61 := by
      cases j using Fin.lastCases with
      | last => simp [extendLabel]
      | cast j' => simpa only [extendLabel,Fin.snoc_castSucc] using hv j'
    exact (Nat.add_lt_add (Nat.add_lt_add (hu i) hb') (hf i j)).trans_le (by decide +kernel)
  have hx : (r:ℤ) = addressCode width (extendLabel v) := hr.trans (address_extend _).symm
  have h2 : ((across n (n+1) l r + d:ℕ):ℤ) = table (fun i j => (extraCells u v D i j:ℤ)) := by
    rw [Int.natCast_add,address_table (Nat.succ_pos _) u (extendLabel v) hl hx,hd,← table_add]
    simp only [extraCells,Int.natCast_add]
  simp only [extraBatch,Batch.eval]
  rw [emit_correct _ (extraCells u v D) hp hq ha h2,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_castSucc]
  simp only [A,planar,extend,extendLabel,extraCells,Fin.snoc_castSucc,Fin.snoc_last,mul_zero,
    Int.cast_zero,zero_mul,add_zero,mul_sum,Int.cast_mul,mul_assoc]

end CQC.Cover.Packed
end

/-! Cyclic label differences for a spectral localizing factor. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

def band (t : List Atom) := (charge t).2

def supplement (t : B → List Atom) (i : B) (b : List Atom) :=
  key (t (i-band b))

def bandData (z : Words) (t : B → List Atom) (i : B) :=
  collect (stripe width z.length) (z.map (fun a => if i = band a then 1 else 0)) *
    collect width (z.map (supplement t i))

def bandTable (z : Words) (t : B → List Atom) :=
  bandData z t 0 + bandData z t 1 + bandData z t 2

def additions (z : Words) (t : B → List Atom) (i : Fin z.length) :=
  extendLabel (fun j => supplement t (band (z.get i)) (z.get j))

theorem bandData_eq (z : Words) (t : B → List Atom) (i : B) :
    (bandData z t i:ℤ) = table (fun j k =>
      if i = band (z.get j) then (extendLabel (fun p => supplement t i (z.get p)) k:ℤ)
      else 0) := by
  rw [bandData,Int.natCast_mul,map_code,map_code,← address_extend]
  unfold addressCode stripe
  rw [← table_outer]
  simp only [apply_ite (fun x : ℕ => (x:ℤ)),Int.natCast_one,Int.natCast_zero,ite_mul,one_mul,zero_mul]

theorem bandTable_eq (z : Words) (t : B → List Atom) :
    (bandTable z t:ℤ) = table (fun i j => (additions z t i j:ℤ)) := by
  simp only [bandTable,Int.natCast_add,bandData_eq,← table_add]
  apply congrArg (table (m := z.length) (n := z.length+1))
  funext i j
  unfold additions
  rcases digits (band (z.get i)) with ha|ha|ha <;> simp only [ha] <;> simp [show (2:B) ≠ 0 by decide,show (2:B) ≠ 1 by decide,show (0:B) ≠ 2 by decide,
      show (1:B) ≠ 2 by decide]

def marked (t : B → List Atom) (z : Words) (x : ℕ) (k : ℤ) :=
  extraBatch z.length x k (collect (stripe width z.length) (z.map leftCode))
    (collect width (z.map key)) (bandTable z t)

def plusLabel (a b : List Atom) (t : B → List Atom) :=
  pairLabel a b + key (t (band a - band b))

def brief (z : Words) := z.all (fun a => decide (a.length ≤ 6))

theorem marked_eval {z : Words} {t : B → List Atom} (hz : brief z = true)
    (ht : ∀ i, (t i).length ≤ 2) {x : ℕ} (h : reduceOK z.length x = true)
    {k : ℤ} (hk : light k) (f : ℕ → ℂ) :
    (marked t z x k).eval f = (k:ℂ) *
      ∑ i, ∑ j, (reduced z.length x i j:ℂ) * f (plusLabel (z.get i) (z.get j) t) := by
  simp only [brief,List.all_eq_true,decide_eq_true_eq] at hz
  have hs (i : Fin z.length) : (z.get i).length ≤ 6 := hz _ (List.get_mem _ _)
  have ha (i : Fin z.length) : leftCode (z.get i) < 2^61 :=
    (key_digits (t := (z.get i).map Atom.negate) (by rw [List.length_map]; exact (hs i).trans (by decide))).1.trans_le (by decide +kernel)
  have hb (i : Fin z.length) : key (z.get i) < 2^61 :=
    (key_digits ((hs i).trans (by decide))).1.trans_le (by decide +kernel)
  have hc (i : Fin z.length) (j : Fin (z.length+1)) : additions z t i j < 2^61 := by
    cases j using Fin.lastCases with
    | last => simp [additions,extendLabel]
    | cast j' =>
      rw [additions,extendLabel,Fin.snoc_castSucc,supplement]
      exact (key_digits ((ht _).trans (by decide))).1.trans_le (by decide +kernel)
  rw [marked,extra_eval h hk _ _ _ (map_code _ z leftCode) (map_code _ z key)
    (bandTable_eq z t) ha hb hc]
  simp only [additions,extendLabel,Fin.snoc_castSucc,supplement,plusLabel,pairLabel,leftCode]

end CQC.Cover.Weyl
end

/-! Only one linear frequency and two unordered pairs of quadratic frequencies survive. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

variable {δ : B}

theorem cycle_single (f : B → ℂ) (h : ∀ i, i ≠ δ → f i = 0) :
    ∑ i, f i = f δ :=
  sum_eq_single _ (fun i _ e => h i e) (fun e => (e (mem_univ _)).elim)

theorem cycle_twice (f : B → B → ℂ) (h : ∀ i j, i+j ≠ δ → f i j = 0)
    (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = f (-δ) (-δ) + 2*f (1-δ) (-1-δ) := by
  have h1 (i : B) : ∑ j, f i j = f i (δ-i) := by
    apply cycle_single
    intro j hj
    exact h i j (fun a => hj (eq_sub_iff_add_eq.mpr ((add_comm j i).trans a)))
  have h2 : (∑ i : B, f i (δ-i)) = ∑ i : B, f (i-δ) (δ-(i-δ)) := by
    symm
    apply sum_bij' (fun i _ => i-δ) (fun i _ => i+δ) (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (fun _ _ => sub_add_cancel _ _) (fun _ _ => add_sub_cancel_right _ _)
    exact fun _ _ => rfl
  have h3 (i : B) : δ-(i-δ) = -i-δ := by
    calc
      _ = -i-δ + 3*δ := by ring
      _ = _ := by rw [show (3:B) = 0 by decide,zero_mul,add_zero]
  simp_rw [h1]
  rw [h2,Fin.sum_univ_three,h3 0,h3 1,h3 2]
  simp only [show (2:B) = -1 by decide,neg_zero,neg_neg,zero_sub]
  rw [hs (-1-δ) (1-δ)]
  ring

theorem Atom.neg_charge (x : Atom) : x.negate.loc = -x.loc := by
  cases x <;> simp only [Atom.negate,Atom.loc]
  · exact Prod.ext rfl neg_zero.symm
  · exact Prod.ext neg_zero.symm rfl

theorem charge_negate (l : List Atom) : charge (l.map Atom.negate) = -charge l := by
  induction l with
  | nil => simp [charge]
  | cons u t ih =>
    simp only [charge,List.map_cons,List.sum_cons] at ih ⊢
    rw [Atom.neg_charge,ih,neg_add]

theorem charge_append (l t : List Atom) : charge (l++t) = charge l + charge t :=
  by simp [charge]

def item (a b : List Atom) := a.map Atom.negate ++ b

theorem charge_item (a b l : List Atom) (h : band l ≠ band a-band b) :
    charge (item a b ++ l) ≠ 0 := by
  intro he
  have hg := congrArg Prod.snd he
  simp only [charge_append,item,charge_negate,Prod.snd_add,Prod.snd_neg,Prod.snd_zero] at hg
  apply h
  unfold band
  calc
    _ = (charge a).2 - (charge b).2 + (-(charge a).2 + (charge b).2 + (charge l).2) := by ring
    _ = _ := by rw [hg,add_zero]

theorem vanish (u : Units) (w : Coeffs) (a b t : List Atom) (h : band t ≠ band a-band b) :
    orbitSum (fun v => u.monomial v (item a b) * u.monomial v t) w = 0 := by
  simp_rw [← u.mul_monomial]
  rw [Units.monomial_orbit,Units.orbit,if_neg (charge_item a b t h),mul_zero]

end CQC.Cover.Weyl
end

/-! The four coefficients of the cap interval factor, including the unordered off-diagonal pair. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

def capUnits : Units := ⟨5/9,20/7⟩

def scalarG (w : Coeffs) (j : B) := capUnits.atAtom w (.g j)

def loc0 (_ : B) : List Atom := []
def loc1 (i : B) : List Atom := [.g i]
def loc2 (i : B) : List Atom := [.g (-i),.g (-i)]
def loc3 (i : B) : List Atom := [.g (1-i),.g (-1-i)]

def common (a b : List Atom) (w : Coeffs) := capUnits.monomial w (item a b)

def single (a b : List Atom) (w : Coeffs) (j : B) :=
  orbitSum (fun v => common a b v * scalarG v j) w

def double (a b : List Atom) (w : Coeffs) (i j : B) :=
  orbitSum (fun v => common a b v * (scalarG v i * scalarG v j)) w

theorem only_single (a b : List Atom) (w : Coeffs) :
    ∑ j, single a b w j = single a b w (band a-band b) := by
  apply cycle_single
  intro j hj
  have e := vanish capUnits w a b [.g j] (by simpa [band,charge,Atom.loc] using hj)
  simpa only [Units.monomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    single,common,scalarG] using e

theorem only_double (a b : List Atom) (w : Coeffs) :
    let d := band a-band b
    ∑ i, ∑ j, double a b w i j =
      double a b w (-d) (-d) + 2*double a b w (1-d) (-1-d) := by
  apply cycle_twice
  · intro i j hij
    have e := vanish capUnits w a b [.g i,.g j] (by simpa [band,charge,Atom.loc] using hij)
    simpa only [Units.monomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      double,common,scalarG] using e
  intro i j
  unfold double
  simp only [mul_comm (scalarG _ j) (scalarG _ i)]

theorem scalar_factor (v : Coeffs) :
    34000 * localizer (-2) (1/100) v.g =
      680 + (-23681) * (∑ i, scalarG v i) + (-4165) * (∑ i, ∑ j, scalarG v i * scalarG v j) := by
  have e (i : B) : scalarG v i = (20/7:ℂ)*v.g i := by
    simp [scalarG,capUnits,Units.atAtom]
  simp only [← mul_sum,← sum_mul,e,localizer]
  push_cast
  ring

theorem spectral_factor (a b : List Atom) (v : Coeffs) :
    common a b v * (34000 * localizer (-2) (1/100) v.g) =
      680*common a b v +
      (-23681) * (∑ i, common a b v * scalarG v i) +
      (-4165) * (∑ i, ∑ j, common a b v * (scalarG v i * scalarG v j)) := by
  rw [scalar_factor]
  simp only [← mul_sum]
  ring

theorem averaged_factor (a b : List Atom) (w : Coeffs) :
    let d := band a-band b
    orbitSum (fun v => common a b v * (34000 * localizer (-2) (1/100) v.g)) w =
      680*orbitSum (common a b) w + (-23681)*single a b w d +
      (-4165)*double a b w (-d) (-d) + (-8330)*double a b w (1-d) (-1-d) := by
  have h1 : orbitSum (fun v => ∑ i, common a b v * scalarG v i) w =
      ∑ i, single a b w i :=
    orbit_sum (fun i v => common a b v * scalarG v i) w
  have h2 : orbitSum (fun v => ∑ i, ∑ j, common a b v * (scalarG v i * scalarG v j)) w =
      ∑ i, ∑ j, double a b w i j := by
    rw [orbit_sum (fun i v => ∑ j, common a b v * (scalarG v i * scalarG v j))]
    exact sum_congr rfl (fun i _ =>
      orbit_sum (fun j v => common a b v * (scalarG v i * scalarG v j)) w)
  simp only [spectral_factor,orbit_add,orbit_mul,h1,h2,only_single,only_double]
  ring

end CQC.Cover.Weyl
end

/-! Combining the four frequency contributions in one matrix cell. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

variable {a b : List Atom}

theorem plus_formula (w : Coeffs) (ha : a.length ≤ 6) (hb : b.length ≤ 6)
    (t : B → List Atom) (hs : ∀ i, (t i).length ≤ 2) :
    capUnits.functional w (plusLabel a b t) =
      orbitSum (fun v => common a b v * capUnits.monomial v (t (band a-band b))) w := by
  rw [plusLabel,pairLabel,← key_append,← key_append]
  have h : (item a b ++ t (band a-band b)).length ≤ 15 := by
    simp only [item,List.length_map,List.length_append]
    have := hs (band a-band b)
    omega
  change capUnits.functional w (key (item a b ++ t (band a-band b))) = _
  unfold Units.functional
  apply congrArg (fun g => orbitSum g w)
  funext v
  rw [capUnits.read_key v h,capUnits.mul_monomial]
  rfl

theorem first_formula (w : Coeffs) (ha : a.length ≤ 6) (hb : b.length ≤ 6) :
    capUnits.functional w (pairLabel a b) = orbitSum (common a b) w := by
  rw [capUnits.key_product w a b (by omega)]
  apply congrArg (fun g => orbitSum g w)
  funext v
  exact (capUnits.mul_monomial v (a.map Atom.negate) b).symm

theorem residue_formula (w : Coeffs) (ha : a.length ≤ 6) (hb : b.length ≤ 6) :
    680*capUnits.functional w (pairLabel a b) +
      (-23681)*capUnits.functional w (plusLabel a b loc1) +
      (-4165)*capUnits.functional w (plusLabel a b loc2) +
      (-8330)*capUnits.functional w (plusLabel a b loc3) =
    orbitSum (fun v => common a b v * (34000 * localizer (-2) (1/100) v.g)) w := by
  rw [averaged_factor,first_formula w ha hb,plus_formula w ha hb loc1 (by decide),
    plus_formula w ha hb loc2 (by decide),plus_formula w ha hb loc3 (by decide)]
  simp only [loc1,loc2,loc3,Units.monomial,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,single,double,scalarG]

def select (i : B) : List Atom := if i = 0 then [.p 0] else []

theorem select_value (i : B) : key (select i) = if i = 0 then 1 else 0 := by
  revert i;decide +kernel

theorem select_entry (z : Words) (i j : Fin z.length) :
    additions z select i j.castSucc = if band (z.get i) = band (z.get j) then 1 else 0 := by
  rw [additions,extendLabel,Fin.snoc_castSucc,supplement,select_value]
  simp only [sub_eq_zero]

theorem ignore_cross (w : Coeffs) (ha : a.length ≤ 6) (hb : b.length ≤ 6)
    (hne : band a ≠ band b) :
    capUnits.functional w (pairLabel a b) = 0 := by
  rw [first_formula w ha hb]
  have h : band [] ≠ band a - band b := by
    change 0 ≠ _
    exact Ne.symm (sub_ne_zero.mpr hne)
  have e := vanish capUnits w a b [] h
  simpa only [Units.monomial,List.map_nil,List.prod_nil,mul_one,common] using e

end CQC.Cover.Weyl
end

/-! Selecting the cells that survive a fixed Fourier projection. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {m n x : ℕ}

theorem table_word (A : Rect m n)
    (h : ∀ i j, 0 ≤ A i j ∧ A i j < 2^width)
    (e : (x:ℤ) = table A) (i : Fin m) (j : Fin n) :
    word width x (n*i+j) = (A i j).toNat := by
  have hi := (read_back (table_bound A h) e).2 i
  have hj := (read_back (h i) hi).2 j
  rw [eval_slice n x i j j.isLt,← hj]
  rfl

def Batch.keep (p : Batch) (mask : ℕ) : Batch :=
  ⟨p.length,pick p.length mask p.data (repeatWord width p.length center)⟩

theorem kept (a b i : ℕ) (hi : i < n) :
    word width (pick n b a (repeatWord width n center)) i =
      if word width b i &&& 1 = 1 then word width a i else center := by
  rw [pick_word,mark,Nat.sub_zero,word_and,repeating (by decide +kernel) hi,
    repeating (by decide +kernel) hi]

theorem keep_eval (A : Rect m n) (L : Fin m → Fin n → ℕ) (D : Fin m → Fin n → ℕ)
    (ha : ∀ i j, |A i j| < (origin:ℤ)) (hl : ∀ i j, L i j < alphabet)
    (hd : ∀ i j, D i j = 0 ∨ D i j = 1)
    {a l d : ℤ} (h1 : a = table A) (h2 : l = table (fun i j => (L i j:ℤ)))
    (h3 : d = table (fun i j => (D i j:ℤ))) (f : ℕ → ℂ) :
    (Batch.keep ⟨m*n,emit (m*n) a l⟩ d.toNat).eval f =
      ∑ i, ∑ j, if D i j = 1 then (A i j:ℂ)*f (L i j) else 0 := by
  have hz (i j) : 0 ≤ (D i j:ℤ) ∧ (D i j:ℤ) < 2^width := by
    rcases hd i j with e|e <;> rw [e] <;> decide +kernel
  have he : (emit (m*n) a l:ℤ) = table (fun i j => cell (A i j) (L i j)) := by
    rw [emit,h1,h2,← table_cells]
    exact Int.toNat_of_nonneg (packed_bound (pos_base _) (table_bound _
      (fun i j => cell_bounds (ha i j) (hl i j)))).1
  have hg : (d.toNat:ℤ) = table (fun i j => (D i j:ℤ)) := by
    rw [h3];exact Int.toNat_of_nonneg (packed_bound (pos_base _) (table_bound _ hz)).1
  simp only [Batch.keep,Batch.eval,evaluate,sum_table]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hq : n*i.val+j.val < m*n := by
    rw [mul_comm m]
    exact (Nat.add_lt_add_left j.isLt _).trans_le (by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ i.isLt)
  rw [kept _ _ _ hq,table_word _ hz hg i j,
    table_word _ (fun i j => cell_bounds (ha i j) (hl i j)) he i j,Int.toNat_natCast]
  have hc : amount center = 0 := by decide +kernel
  rcases hd i j with e|e
  · simp [e,contribution,hc]
  rw [e,Nat.and_self,if_pos rfl,if_pos rfl,cell_contribution (ha i j) (hl i j)]

end CQC.Cover.Packed
end

/-! Removing exactly those matrix cells on which the functional vanishes. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

variable {n x : ℕ}

theorem keep_matrix {k : ℤ} (h : reduceOK n x = true) (hk : light k)
    (u v : Fin n → ℕ) {l r : ℕ}
    (hl : (l:ℤ) = addressCode (stripe width n) u) (hr : (r:ℤ) = addressCode width v)
    (hu : ∀ i, u i < 2^63) (hv : ∀ i, v i < 2^63) (f : ℕ → ℂ)
    (D : Fin n → Fin (n+1) → ℕ) {d : ℕ} (h3 : (d:ℤ) = table (fun i j => (D i j:ℤ)))
    (hd : ∀ i j, D i j = 0 ∨ D i j = 1)
    (hzero : ∀ i (j : Fin n), D i j.castSucc ≠ 1 → f (u i+v j) = 0) :
    ((matrixBatch n x k l r).keep d).eval f =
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
  have hs := keep_eval _ (fun i j => u i + extendLabel v j) D hp hq hd ha
    (address_table (Nat.succ_pos _) u (extendLabel v) hl hx) h3 f
  rw [Int.toNat_natCast] at hs
  refine hs.trans ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_castSucc]
  simp only [A,planar,extend,extendLabel,Fin.snoc_castSucc,Fin.snoc_last,mul_zero,Int.cast_zero,
    zero_mul,add_zero,mul_sum,Int.cast_mul,mul_assoc,ite_self]
  apply sum_congr rfl
  intro j _
  split
  · rfl
  next he => rw [hzero _ _ he,mul_zero,mul_zero]

end CQC.Cover.Packed
end

/-! The checked cell table is the averaged matrix form multiplied by the interval polynomial. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

def gated (z : Words) (x : ℕ) := (ordinary z x 680).keep (bandTable z select)

def localForm (z : Words) (x : ℕ) :=
  (((gated z x).merge (marked loc1 z x (-23681))).merge
    (marked loc2 z x (-4165))).merge (marked loc3 z x (-8330))

theorem gated_eval (w : Coeffs) {z : Words} (hz : brief z = true)
    {x : ℕ} (h : reduceOK z.length x = true) :
    (gated z x).eval (capUnits.functional w) =
      (680:ℂ)*∑ i, ∑ j, (reduced z.length x i j:ℂ) *
        capUnits.functional w (pairLabel (z.get i) (z.get j)) := by
  simp only [brief,List.all_eq_true,decide_eq_true_eq] at hz
  have ht (i : Fin z.length) : (z.get i).length ≤ 6 := hz _ (List.get_mem _ _)
  have ha (i : Fin z.length) : leftCode (z.get i) < 2^63 :=
    (key_digits (t := (z.get i).map Atom.negate)
      (by rw [List.length_map];exact (ht i).trans (by decide))).1.trans_le (by decide +kernel)
  have hb (i : Fin z.length) : key (z.get i) < 2^63 :=
    (key_digits ((ht i).trans (by decide))).1.trans_le (by decide +kernel)
  have hs (i : Fin z.length) (j : Fin (z.length+1)) :
      additions z select i j = 0 ∨ additions z select i j = 1 := by
    cases j using Fin.lastCases with
    | last => simp [additions,extendLabel]
    | cast j' => rw [select_entry];split <;> simp
  have hv (i j : Fin z.length) (he : additions z select i j.castSucc ≠ 1) :
      capUnits.functional w (pairLabel (z.get i) (z.get j)) = 0 := by
    apply ignore_cross w (ht i) (ht j)
    intro hx
    exact he ((select_entry z i j).trans (if_pos hx))
  have hm := keep_matrix h (show light 680 by unfold light;decide +kernel)
    _ _ (map_code _ z leftCode) (map_code _ z key) ha hb (capUnits.functional w)
    _ (bandTable_eq z select) hs hv
  rw [Int.cast_ofNat] at hm
  exact hm

def resultEntry (a b : List Atom) (v : Coeffs) :=
  common a b v * (34000 * localizer (-2) (1/100) v.g)

def expression (z : Words) (x : ℕ) (v : Coeffs) :=
  ∑ i, ∑ j, (reduced z.length x i j:ℂ) * resultEntry (z.get i) (z.get j) v

theorem local_eval (w : Coeffs) {z : Words} (hz : brief z = true)
    {x : ℕ} (h : reduceOK z.length x = true) :
    (localForm z x).eval (capUnits.functional w) = orbitSum (expression z x) w := by
  have e1 := marked_eval (t := loc1) hz (by decide) h
    (show light (-23681) by unfold light;decide +kernel) (capUnits.functional w)
  have e2 := marked_eval (t := loc2) hz (by decide) h
    (show light (-4165) by unfold light;decide +kernel) (capUnits.functional w)
  have e3 := marked_eval (t := loc3) hz (by decide) h
    (show light (-8330) by unfold light;decide +kernel) (capUnits.functional w)
  have g := gated_eval w hz h
  simp only [brief,List.all_eq_true,decide_eq_true_eq] at hz
  have ht (i : Fin z.length) : (z.get i).length ≤ 6 := hz _ (List.get_mem _ _)
  simp only [localForm,Batch.eval_merge,e1,e2,e3,g,mul_sum,← sum_add_distrib]
  unfold expression
  rw [orbit_sum (fun i v => ∑ j, (reduced z.length x i j:ℂ) *
    resultEntry (z.get i) (z.get j) v)]
  apply sum_congr rfl
  intro i _
  rw [orbit_sum (fun j v => (reduced z.length x i j:ℂ) *
    resultEntry (z.get i) (z.get j) v)]
  apply sum_congr rfl
  intro j _
  rw [orbit_mul]
  unfold resultEntry
  simp only [Int.cast_neg,Int.cast_ofNat]
  linear_combination (reduced z.length x i j:ℂ) * residue_formula w (ht i) (ht j)

end CQC.Cover.Weyl
end

/-! The signed remainder for a localizing matrix is nonpositive for every admissible choice of coefficients. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

theorem expression_factor {z : Words} {x : ℕ} {v : Coeffs} (hv : Hypotheses v) :
    expression z x v =
      (∑ i, ∑ j, (reduced z.length x i j:ℂ) *
        (conj (capUnits.monomial v (z.get i)) * capUnits.monomial v (z.get j))) *
      (34000 * localizer (-2) (1/100) v.g) := by
  simp only [expression,resultEntry,common,item,Units.mul_monomial,
    Units.star_monomial capUnits hv.1,sum_mul,mul_assoc]

theorem expression_nonneg {z : Words} {x : ℕ} (h : reduceOK z.length x = true)
    (p : ∀ y, 0 ≤ value (decoded z.length x) y)
    {v : Coeffs} (hv : Hypotheses v) : 0 ≤ (expression z x v).re := by
  have hp := reduced_positive h p (fun i => capUnits.monomial v (z.get i))
  rw [value_complex] at hp
  obtain ⟨r,hr,e⟩ := hv.2.1.localize
  rw [expression_factor hv,e,show (34000:ℂ) = ((34000:ℝ):ℂ) by norm_num,
    ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg hp (mul_nonneg (by norm_num) hr)

theorem local_nonnegative {z : Words} (hz : brief z = true) {x : ℕ}
    (h : reduceOK z.length x = true) (p : ∀ y, 0 ≤ value (decoded z.length x) y) :
    Nonnegative capUnits (localForm z x) := by
  intro w hw
  rw [local_eval w hz h]
  exact orbit_real _ hw (fun _ hv => expression_nonneg h p hv)

theorem negative_local {z : Words} (hz : brief z = true) {x : ℕ}
    (h : reduceOK z.length x = true) (p : ∀ y, 0 ≤ value (decoded z.length x) y)
    {q : Plan} {r : Batch} {n : ℕ} (hat : q.proves (localForm z x) r n = true) :
    Nonpositive capUnits r :=
  (local_nonnegative hz h p).transfer hat

end CQC.Cover.Weyl
end
