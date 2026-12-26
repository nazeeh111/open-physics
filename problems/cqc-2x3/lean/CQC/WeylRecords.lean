import CQC.GramTables
import CQC.WeylInterval

/-! Exact Cartesian products of two finite lists of weighted monomials. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

abbrev Nodes := List (ℕ × ℤ)

def factor (s : ℕ) : Nodes → ℤ
  | [] => 0
  | (_,a)::t => a + fastBase s * factor s t

def indexes (s : ℕ) : Nodes → ℕ
  | [] => 0
  | (k,_)::t => k + (indexes s t <<< s)

def array (l r : Nodes) : Batch :=
  let s := width*r.length
  outerBatch l.length r.length (factor s l * factor width r) (indexes s l) (indexes width r)

def sane (k : ℕ) (l : Nodes) :=
  l.all (fun z => decide (z.1 < 2^63 ∧ |z.2| < (2:ℤ)^k))

def arrayOK (l r : Nodes) := decide (0 < r.length) && sane 135 l && sane 23 r

theorem factor_code (s : ℕ) (l : Nodes) :
    factor s l = code (2^s) (fun i => (l.get i).2) := by
  induction l with
  | nil => simp [factor,code]
  | cons u l ih =>
    obtain ⟨k,a⟩ := u
    rw [factor,ih,fastBase_eq]
    exact (code_succ (2^s) (fun i => (((k,a)::l).get i).2)).symm

theorem indexes_code (s : ℕ) (l : Nodes) :
    (indexes s l:ℤ) = addressCode s (fun i => (l.get i).1) := by
  induction l with
  | nil => simp [indexes,addressCode,code]
  | cons u l ih =>
    obtain ⟨k,a⟩ := u
    rw [indexes,Nat.shiftLeft_eq,Int.natCast_add,Int.natCast_mul,ih,
      Int.natCast_pow,show ((2:ℕ):ℤ) = 2 by rfl,mul_comm]
    exact (code_succ (2^s) (fun i => ((((k,a)::l).get i).1:ℤ))).symm

theorem sane_get {d : ℕ} {l : Nodes} (h : sane d l = true) (i : Fin l.length) :
    (l.get i).1 < 2^63 ∧ |(l.get i).2| < (2:ℤ)^d := by
  simp only [sane,List.all_eq_true,decide_eq_true_eq] at h
  exact h _ (List.get_mem _ _)

theorem array_eval {l r : Nodes} (h : arrayOK l r = true) (f : ℕ → ℂ) :
    (array l r).eval f =
      ∑ i : Fin l.length, ∑ j : Fin r.length,
        (((l.get i).2*(r.get j).2:ℤ):ℂ)*f ((l.get i).1+(r.get j).1) := by
  simp only [arrayOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl := sane_get h.1.2
  have hr := sane_get h.2
  refine outer_eval h.1.1 (fun i j => (l.get i).2*(r.get j).2) _ _ ?_
    (indexes_code _ l) (indexes_code _ r) ?_ ?_ f
  · rw [factor_code,factor_code,table_outer]
  · intro i j
    rw [abs_mul]
    have ha := mul_le_mul (hl i).2.le (hr j).2.le (abs_nonneg _) (by positivity)
    exact ha.trans_lt (by decide +kernel)
  · exact fun i j => (Nat.add_lt_add (hl i).1 (hr j).1).trans_le (by decide +kernel)

def nodesEval (l : Nodes) (f : ℕ → ℂ) : ℂ :=
  ∑ i : Fin l.length, ((l.get i).2:ℂ) * f (l.get i).1

theorem nodes_cons (z : ℕ × ℤ) (l : Nodes) (f : ℕ → ℂ) :
    nodesEval (z::l) f = (z.2:ℂ) * f z.1 + nodesEval l f := by
  exact Fin.sum_univ_succ (n := l.length)
    (fun i => (((z::l).get i).2:ℂ)*f ((z::l).get i).1)

theorem nodes_append (l r : Nodes) (f : ℕ → ℂ) :
    nodesEval (l++r) f = nodesEval l f + nodesEval r f := by
  induction l with
  | nil => simp [nodesEval]
  | cons v l ih => rw [List.cons_append,nodes_cons,ih,nodes_cons,add_assoc]

theorem array_expand {l r : Nodes} (h : arrayOK l r = true) (f : ℕ → ℂ) :
    (array l r).eval f = nodesEval l (fun k => nodesEval r (fun j => f (k+j))) := by
  rw [array_eval h]
  simp only [nodesEval,Int.cast_mul,mul_sum,mul_assoc]

end CQC.Cover.Packed
end

/-! Evaluation of products of two short polynomial lists with arbitrary integer weights. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed

abbrev MultisetTerms := List (List Atom × ℤ)

def program (s : MultisetTerms) : Nodes := s.map (fun t => (key t.1,t.2))

def smallTerms (s : MultisetTerms) := s.all (fun t => decide (t.1.length ≤ 7))

def evaluateTerms (u : Units) (w : Coeffs) (s : MultisetTerms) :=
  (s.map (fun t => (t.2:ℂ) * u.monomial w t.1)).sum

def rectangle (l r : MultisetTerms) := array (program l) (program r)

def feasible (l r : MultisetTerms) :=
  smallTerms l && smallTerms r && arrayOK (program l) (program r)

theorem orbit_congr {f g : Coeffs → ℂ} (w : Coeffs) (e : ∀ v, f v = g v) :
    orbitSum f w = orbitSum g w := by rw [funext e]

theorem evaluate_cons (u : Units) (w : Coeffs) (l : MultisetTerms) (t : List Atom) (a : ℤ) :
    evaluateTerms u w ((t,a)::l) = (a:ℂ) * u.monomial w t + evaluateTerms u w l := by
  simp only [evaluateTerms,List.map_cons,List.sum_cons]

theorem weighted_right (u : Units) (w : Coeffs) {a : List Atom} (ha : a.length ≤ 7)
    {r : MultisetTerms} (hr : smallTerms r = true) :
    nodesEval (program r) (fun j => u.functional w (key a+j)) =
      orbitSum (fun v => u.monomial v a * evaluateTerms u v r) w := by
  induction r with
  | nil => simp [nodesEval,program,orbitSum,evaluateTerms]
  | cons t l ih =>
    obtain ⟨b,k⟩ := t
    have h : b.length ≤ 7 ∧ smallTerms l = true := by
      simpa only [smallTerms,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using hr
    have e : (a++b).length ≤ 15 := by rw [List.length_append];omega
    rw [show program ((b,k)::l) = (key b,k)::program l by rfl,nodes_cons,ih h.2]
    rw [← key_append,Units.functional]
    simp only [u.read_key _ e,u.mul_monomial,← orbit_mul,← orbit_add]
    apply orbit_congr
    intro v
    rw [evaluate_cons]
    ring

theorem weighted_left (u : Units) (w : Coeffs) {l r : MultisetTerms}
    (hl : smallTerms l = true) (hr : smallTerms r = true) :
    nodesEval (program l) (fun k => nodesEval (program r) (fun j => u.functional w (k+j))) =
      orbitSum (fun v => evaluateTerms u v l * evaluateTerms u v r) w := by
  induction l with
  | nil => simp [nodesEval,program,orbitSum,evaluateTerms]
  | cons t l ih =>
    obtain ⟨a,k⟩ := t
    have h : a.length ≤ 7 ∧ smallTerms l = true := by
      simpa only [smallTerms,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using hl
    rw [show program ((a,k)::l) = (key a,k)::program l by rfl,nodes_cons,ih h.2]
    rw [weighted_right u w h.1 hr,← orbit_mul,← orbit_add]
    apply orbit_congr
    intro v
    rw [evaluate_cons]
    ring

theorem rectangle_value (u : Units) (w : Coeffs) {l r : MultisetTerms}
    (h : feasible l r = true) :
    (rectangle l r).eval (u.functional w) =
      orbitSum (fun v => evaluateTerms u v l * evaluateTerms u v r) w := by
  simp only [feasible,Bool.and_eq_true] at h
  rw [rectangle,array_expand h.2,weighted_left u w h.1.1 h.1.2]

end CQC.Cover.Weyl
end

/-! Enumerating all assignments of the letters of a trace with the correct two spectral scales. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open Letter CQC.Cover.Packed

def token : ∀ t, Slot t → Atom
  | T, j => .p j
  | U, j => .f j
  | V, j => .g j

def modes : List Index :=
  [(0,0),(1,0),(2,0),(0,1),(1,1),(2,1),(0,2),(1,2),(2,2)]

def trits : List B := [0,1,2]

def symbols : Letter → List Atom
  | T => modes.map Atom.p
  | U => trits.map Atom.f
  | V => trits.map Atom.g

def prices : Letter → ℂ
  | T => 1
  | U => 9/5
  | V => 7/20

def price (l : List Letter) := (l.map prices).prod

def packets : List Letter → List (List Atom)
  | [] => [[]]
  | t::l => (symbols t).flatMap (fun a => (packets l).map (fun r => a::r))

theorem token_loc (t : Letter) (j : Slot t) : (token t j).loc = address t j := by
  cases t <;> rfl

theorem get_price (w : Coeffs) (t : Letter) (j : Slot t) :
    w.get t j = prices t * capUnits.atAtom w (token t j) := by
  cases t <;> simp [Coeffs.get,prices,capUnits,Units.atAtom,token] <;> ring

theorem sum_modes (f : Index → ℂ) : (modes.map f).sum = ∑ i, f i := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [Fin.sum_univ_three,modes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem sum_trits (f : B → ℂ) : (trits.map f).sum = ∑ i, f i := by
  simp only [Fin.sum_univ_three,trits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem symbols_sum (t : Letter) (f : Atom → ℂ) :
    ((symbols t).map f).sum = ∑ j, f (token t j) := by
  cases t with
  | T => rw [symbols,List.map_map];exact sum_modes (f ∘ Atom.p)
  | U => rw [symbols,List.map_map];exact sum_trits (f ∘ Atom.f)
  | V => rw [symbols,List.map_map];exact sum_trits (f ∘ Atom.g)

theorem sum_bind {α β : Type} (l : List α) (f : α → List β) (g : β → ℂ) :
    ((l.flatMap f).map g).sum = (l.map (fun i => ((f i).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

theorem sum_packets (t : Letter) (l : List Letter) (g : List Atom → ℂ) :
    ((packets (t::l)).map g).sum =
      ∑ j, ((packets l).map (fun v => g (token t j::v))).sum := by
  rw [packets,sum_bind,symbols_sum]
  simp only [List.map_map,Function.comp_def]

theorem price_step (t : Letter) (l : List Letter) : price (t::l) = prices t*price l :=
  by simp only [price,List.map_cons,List.prod_cons]

theorem value_step (w : Coeffs) (a : Atom) (l : List Atom) :
    capUnits.monomial w (a::l) = capUnits.atAtom w a * capUnits.monomial w l :=
  by simp only [Units.monomial,List.map_cons,List.prod_cons]

theorem word_expand (w : Coeffs) (t : List Letter) (f : List Index → ℂ) :
    sumWords address w.get t f =
      price t*((packets t).map (fun v => capUnits.monomial w v * f (v.map Atom.loc))).sum := by
  induction t generalizing f with
  | nil => simp [packets,price,sumWords,Units.monomial]
  | cons a t ih =>
    rw [sumWords,price_step,sum_packets,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [ih,get_price]
    simp only [value_step,List.map_cons,token_loc,mul_assoc,List.sum_map_mul_left]
    ring

end CQC.Cover.Weyl
end

/-! Eliminating the first qutrit mode using the total index, before generating the trace table. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open Letter CQC.Cover.Packed

def closedWord (l : List Atom) := Atom.p (-charge l)::l

def closeWeight (l : List Atom) : ℤ :=
  doubleCos (-charge l::l.map Atom.loc)

def traceTerms (t : List Letter) (m : ℤ) : MultisetTerms :=
  (packets t).map (fun l => (closedWord l,m*closeWeight l))

theorem close_one (w : Coeffs) (l : List Atom) :
    ∑ i, w.p i * (capUnits.monomial w l * (doubleCos (i::l.map Atom.loc):ℂ)) =
      capUnits.monomial w (closedWord l) * (closeWeight l:ℂ) := by
  rw [sum_eq_single (-charge l)]
  · rw [closedWord,value_step]
    change w.p _ * (_ * _) = (w.p _ * _) * _
    rw [mul_assoc]
    rfl
  · intro j _ he
    have h : j + (l.map Atom.loc).sum ≠ 0 := mt eq_neg_iff_add_eq_zero.mpr he
    rw [doubleCos,List.sum_cons,if_neg h,Int.cast_zero,mul_zero,mul_zero]
  simp

theorem close_sum (w : Coeffs) (s : List (List Atom)) :
    (∑ i, w.p i * (s.map (fun l =>
      capUnits.monomial w l * (doubleCos (i::l.map Atom.loc):ℂ))).sum) =
      (s.map (fun l => capUnits.monomial w (closedWord l) * (closeWeight l:ℂ))).sum := by
  induction s with
  | nil => simp
  | cons l t ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,close_one,ih]

theorem trace_expansion (w : Coeffs) (t : List Letter) :
    w.value (T::t) = price t *
      ((packets t).map (fun l => capUnits.monomial w (closedWord l) * (closeWeight l:ℂ))).sum := by
  rw [Coeffs.value,sumWords]
  change ∑ i : Index, w.p i * sumWords address w.get t
    (fun l => (doubleCos (i::l):ℂ)) = _
  rw [← close_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [word_expand,mul_left_comm]

theorem price_ne (t : List Letter) : price t ≠ 0 := by
  induction t with
  | nil => simp [price]
  | cons a t ih =>
    rw [price_step]
    refine mul_ne_zero ?_ ih
    cases a <;> norm_num [prices]

theorem trace_eval (w : Coeffs) (t : List Letter) (m : ℤ) :
    evaluateTerms capUnits w (traceTerms t m) =
      ((m:ℂ)/price t) * w.value (T::t) := by
  have h : (m:ℂ)/price t * price t = m := div_mul_cancel₀ _ (price_ne t)
  rw [trace_expansion,← mul_assoc,h]
  simp only [evaluateTerms,traceTerms,List.map_map,Function.comp_def,Int.cast_mul]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left ?_
  intro l _
  ring

end CQC.Cover.Weyl
end

/-! The separate trace factors in the homogeneous polynomial, with the normalization of both constant modes. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open Letter CQC.Cover.Packed

def pPair (i : Index) : List Atom := [.p i,.p (-i)]
def fPair (i : B) : List Atom := [.f i,.f (-i)]

def pairedList (flag : Bool) : MultisetTerms :=
  if flag then modes.flatMap (fun i => trits.map (fun j => (pPair i ++ fPair j,(1:ℤ))))
  else modes.map (fun i => (pPair i,(1:ℤ)))

theorem pp_eval (w : Coeffs) :
    ∑ i, capUnits.monomial w (pPair i) = w.value [T,T]/2 := by
  rw [w.tt]
  simp only [pPair,Units.monomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Units.atAtom]
  ring

theorem ff_eval (w : Coeffs) :
    ∑ i, capUnits.monomial w (fPair i) = 25/81*(w.value [U,U]/2) := by
  rw [w.uu]
  have h (i : B) : capUnits.monomial w (fPair i) = (25/81:ℂ) * (w.f i*w.f (-i)) := by
    simp [fPair,Units.monomial,Units.atAtom,capUnits]
    ring
  simp only [h,← mul_sum]
  ring

theorem front_eval (w : Coeffs) (flag : Bool) :
    evaluateTerms capUnits w (pairedList flag) =
      w.value [T,T]/2 * (if flag then 25/81*(w.value [U,U]/2) else 1) := by
  cases flag
  · simp only [evaluateTerms,pairedList,Bool.false_eq_true,if_false,List.map_map,
      Function.comp_def,Int.cast_one,one_mul,mul_one,sum_modes,pp_eval]
  simp only [evaluateTerms,pairedList,if_true,sum_bind,List.map_map,Function.comp_def,
    Int.cast_one,one_mul,Units.mul_monomial,List.sum_map_mul_left,sum_trits,sum_modes,
    ← sum_mul,pp_eval,ff_eval]

structure Row where
  tail : List Letter
  extra : Bool
  multiplier : ℤ

def Row.repr (p : Row) := rectangle (traceTerms p.tail p.multiplier) (pairedList p.extra)

def Row.ok (p : Row) := feasible (traceTerms p.tail p.multiplier) (pairedList p.extra)

def Row.cost (p : Row) (w : Coeffs) : ℂ :=
  ((p.multiplier:ℂ)/price p.tail) * w.value (T::p.tail) *
    (w.value [T,T]/2 * (if p.extra then 25/81*(w.value [U,U]/2) else 1))

theorem Row.eval {p : Row} (h : p.ok = true) (w : Coeffs) :
    p.repr.eval (capUnits.functional w) = orbitSum p.cost w := by
  rw [Row.repr,rectangle_value capUnits w h]
  apply orbit_congr
  intro v
  rw [trace_eval,front_eval]
  rfl

end CQC.Cover.Weyl
end

/-! Combining checked trace sums, centering equations and matrix remainders. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Cover.Packed Letter

def rowBatch : List Row → Batch
  | [] => .void 0
  | p::t => p.repr.merge (rowBatch t)

def rowTotal : List Row → Coeffs → ℂ
  | [], _ => 0
  | p::t, v => p.cost v + rowTotal t v

def rowCheck (l : List Row) (r : Batch) (q : Plan) :=
  l.all Row.ok && q.proves (rowBatch l) r 0

theorem rows_eval (w : Coeffs) {l : List Row} (h : l.all Row.ok = true) :
    (rowBatch l).eval (capUnits.functional w) = orbitSum (rowTotal l) w := by
  induction l with
  | nil => simp [rowBatch,void_eval,orbitSum,rowTotal]
  | cons p l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [rowBatch,Batch.eval_merge,Row.eval h.1,ih h.2,← orbit_add]
    rfl

/-- Each stored total has the opposite sign to the list being checked. -/
def Recorded (l : List Row) (r : Batch) :=
  ∀ w, r.eval (capUnits.functional w) = -orbitSum (rowTotal l) w

theorem recorded {l : List Row} {r : Batch} {q : Plan} (h : rowCheck l r q = true) :
    Recorded l r := by
  intro w
  simp only [rowCheck,Bool.and_eq_true] at h
  have e := Plan.agreement h.2 (capUnits.respects w)
  rw [rows_eval w h.1] at e
  exact eq_neg_of_add_eq_zero_right e

theorem rowTotal_append (a b : List Row) (v : Coeffs) :
    rowTotal (a++b) v = rowTotal a v + rowTotal b v := by
  induction a with
  | nil => simp [rowTotal]
  | cons r a ih => rw [List.cons_append,rowTotal,ih,rowTotal,add_assoc]

theorem Recorded.join {l m : List Row} {p q : Batch} (hl : Recorded l p) (hm : Recorded m q) :
    Recorded (l++m) (p.merge q) := by
  intro w
  rw [Batch.eval_merge,hl w,hm w,← neg_add,← orbit_add]
  congr 1
  exact orbit_congr w (fun v => (rowTotal_append _ _ _).symm)

/-- The multipliers of the centering equations are arbitrary. -/
def vanishing (s : MultisetTerms) (b : Letter) :=
  rectangle s (traceTerms [T,b] 1)

def zeroCheck (s : MultisetTerms) (b : Letter) (r : Batch) (q : Plan) :=
  feasible s (traceTerms [T,b] 1) && q.proves (vanishing s b) r 0

theorem center_rule {s : MultisetTerms} {b : Letter} {r : Batch} {q : Plan}
    (hb : b = U ∨ b = V) (h : zeroCheck s b r q = true) :
    Nonpositive capUnits r := by
  simp only [zeroCheck,Bool.and_eq_true] at h
  apply Nonnegative.transfer _ h.2
  intro w hw
  rw [vanishing,rectangle_value capUnits w h.1]
  apply orbit_real _ hw
  intro v hv
  have hc : v.value [T,T,b] = 0 := by
    rcases hb with h1|h2
    · rw [h1,hv.2.2.1]
    · rw [h2,hv.2.2.2]
  simp only [trace_eval,hc,mul_zero,Complex.zero_re,le_refl]

theorem settle {d : ℝ} {m : ℝ} (hm : 0 < m) {r b : Batch} {l : List Row}
    (hpoly : ∀ v : Coeffs, rowTotal l v = -(m:ℂ) * polynomial d v)
    (hl : Recorded l r) (hb : Nonpositive capUnits b)
    {q : Plan} (hq : q.accepts (r.merge b) = true) : Test d := by
  apply from_orbit
  intro w hw
  have hx := q.balance hq (capUnits.respects w)
  have hh : orbitSum (rowTotal l) w = -(m:ℂ)*orbitSum (polynomial d) w := by
    rw [← orbit_mul]
    exact orbit_congr _ hpoly
  rw [Batch.eval_merge,hl w,hh,neg_mul,neg_neg] at hx
  have ha := congrArg Complex.re hx
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.zero_re] at ha
  apply nonneg_of_mul_nonneg_right _ hm
  linarith only [ha,hb w hw]

end CQC.Cover.Weyl
end
