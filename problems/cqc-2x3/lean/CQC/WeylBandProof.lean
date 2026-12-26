import CQC.WeylRectangles

/-! The two frequency projections used by the rectangle forms. -/

noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed CQC.Cover.Boxes CQC.Cover.Weyl.Square
inductive Direction | left | right

namespace Direction

def component : Direction → Index → B
  | left => Prod.fst
  | right => Prod.snd

def mode : Direction → B → Atom
  | left => Atom.f
  | right => Atom.g

def score : Direction → Coeffs → B → ℂ
  | left => Coeffs.f
  | right => Coeffs.g

def bound : Direction → Limit → Limit → Limit
  | left, l, _ => l
  | right, _, r => r

variable (s : Direction)

theorem allowed {L R : Limit} {w : Coeffs} (hw : LegalCoefficients L R w) :
    (s.bound L R).bounds (s.score w) := by
  cases s
  · exact hw.first
  · exact hw.second

def sector (t : List Atom) := s.component (charge t)
def supplement (t : B → List Atom) (i : B) (b : List Atom) :=
  key (t (i-s.sector b))

def bandData (z : Words) (t : B → List Atom) (i : B) :=
  collect (stripe width z.length) (z.map (fun a => if i = s.sector a then 1 else 0)) *
    collect width (z.map (s.supplement t i))

def bandTable (z : Words) (t : B → List Atom) :=
  s.bandData z t 0 + s.bandData z t 1 + s.bandData z t 2

def additions (z : Words) (t : B → List Atom) (i : Fin z.length) :=
  extendLabel (fun j => s.supplement t (s.sector (z.get i)) (z.get j))

theorem bandData_eq (z : Words) (t : B → List Atom) (i : B) :
    (s.bandData z t i:ℤ) = table (fun j k =>
      if i = s.sector (z.get j) then (extendLabel (fun p => s.supplement t i (z.get p)) k:ℤ)
      else 0) := by
  rw [bandData,Int.natCast_mul,map_code,map_code,← address_extend]
  unfold addressCode stripe
  rw [← table_outer]
  simp only [apply_ite (fun x : ℕ => (x:ℤ)),Int.natCast_one,Int.natCast_zero,ite_mul,one_mul,zero_mul]

theorem bandTable_eq (z : Words) (t : B → List Atom) :
    (s.bandTable z t:ℤ) = table (fun i j => (s.additions z t i j:ℤ)) := by
  simp only [bandTable,Int.natCast_add,bandData_eq,← table_add]
  apply congrArg (table (m := z.length) (n := z.length+1))
  funext i j
  unfold additions
  rcases digits (s.sector (z.get i)) with ha|ha|ha <;> simp only [ha] <;>
    simp [show (2:B) ≠ 0 by decide,show (2:B) ≠ 1 by decide,show (0:B) ≠ 2 by decide,
      show (1:B) ≠ 2 by decide]

def marked (t : B → List Atom) (z : Words) (x : ℕ) (k : ℤ) :=
  extraBatch z.length x k (collect (stripe width z.length) (z.map leftCode))
    (collect width (z.map key)) (s.bandTable z t)

def plusLabel (a b : List Atom) (t : B → List Atom) :=
  pairLabel a b + key (t (s.sector a - s.sector b))

theorem marked_eval {z : Words} {t : B → List Atom} (hz : brief z = true)
    (ht : ∀ i, (t i).length ≤ 2) {x : ℕ} (h : reduceOK z.length x = true)
    {k : ℤ} (hk : light k) (f : ℕ → ℂ) :
    (s.marked t z x k).eval f = (k:ℂ) *
      ∑ i, ∑ j, (reduced z.length x i j:ℂ) * f (s.plusLabel (z.get i) (z.get j) t) := by
  simp only [brief,List.all_eq_true,decide_eq_true_eq] at hz
  have hs (i : Fin z.length) : (z.get i).length ≤ 6 := hz _ (List.get_mem _ _)
  have ha (i : Fin z.length) : leftCode (z.get i) < 2^61 :=
    (key_digits (t := (z.get i).map Atom.negate) (by rw [List.length_map]; exact (hs i).trans (by decide))).1.trans_le (by decide +kernel)
  have hb (i : Fin z.length) : key (z.get i) < 2^61 :=
    (key_digits ((hs i).trans (by decide))).1.trans_le (by decide +kernel)
  have hc (i : Fin z.length) (j : Fin (z.length+1)) : s.additions z t i j < 2^61 := by
    cases j using Fin.lastCases with
    | last => simp [additions,extendLabel]
    | cast j' =>
      rw [additions,extendLabel,Fin.snoc_castSucc,supplement]
      exact (key_digits ((ht _).trans (by decide))).1.trans_le (by decide +kernel)
  rw [marked,extra_eval h hk _ _ _ (map_code _ z leftCode) (map_code _ z key)
    (s.bandTable_eq z t) ha hb hc]
  simp only [additions,extendLabel,Fin.snoc_castSucc,supplement,plusLabel,pairLabel,leftCode]


theorem charge_item (a b l : List Atom) (h : s.sector l ≠ s.sector a-s.sector b) :
    charge (item a b ++ l) ≠ 0 := by
  intro he
  have hg := congrArg s.component he
  have h1 (x y : Index) : s.component (x+y) = s.component x + s.component y := by
    cases s <;> rfl
  have h2 (x : Index) : s.component (-x) = -s.component x := by cases s <;> rfl
  have h3 : s.component 0 = 0 := by cases s <;> rfl
  simp only [charge_append,item,charge_negate,h1,h2,h3] at hg
  apply h
  unfold sector
  linear_combination hg

theorem vanish (w : Coeffs) (a b t : List Atom) (h : s.sector t ≠ s.sector a-s.sector b) :
    orbitSum (fun v => capUnits.monomial v (item a b) * capUnits.monomial v t) w = 0 := by
  simp_rw [← Units.mul_monomial]
  rw [Units.monomial_orbit,Units.orbit,if_neg (s.charge_item a b t h),mul_zero]

def scalar (w : Coeffs) (j : B) := capUnits.atAtom w (s.mode j)
def loc1 (i : B) : List Atom := [s.mode i]
def loc2 (i : B) : List Atom := [s.mode (-i),s.mode (-i)]
def loc3 (i : B) : List Atom := [s.mode (1-i),s.mode (-1-i)]

theorem scalar_lift (w : Coeffs) (j : B) : s.scalar (lift w) j = s.score w j := by
  cases s <;> rw [scalar,one_atom] <;> rfl

def single (a b : List Atom) (w : Coeffs) (j : B) :=
  orbitSum (fun v => common a b v * s.scalar v j) w

def double (a b : List Atom) (w : Coeffs) (i j : B) :=
  orbitSum (fun v => common a b v * (s.scalar v i * s.scalar v j)) w

theorem only_single (a b : List Atom) (w : Coeffs) :
    ∑ j, s.single a b w j = s.single a b w (s.sector a-s.sector b) := by
  apply cycle_single
  intro j hj
  have e := s.vanish w a b [s.mode j] (by cases s <;> simpa [sector,component,charge,mode,Atom.loc] using hj)
  simpa only [Units.monomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    single,common,scalar] using e

theorem only_double (a b : List Atom) (w : Coeffs) :
    let d := s.sector a-s.sector b
    ∑ i, ∑ j, s.double a b w i j =
      s.double a b w (-d) (-d) + 2*s.double a b w (1-d) (-1-d) := by
  apply cycle_twice
  · intro i j hij
    have e := s.vanish w a b [s.mode i,s.mode j]
      (by cases s <;> simpa [sector,component,charge,mode,Atom.loc] using hij)
    simpa only [Units.monomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      double,common,scalar] using e
  intro i j
  unfold double
  simp only [mul_comm (s.scalar _ j) (s.scalar _ i)]

end Direction

end CQC.Cover.Weyl.Rectangle
end

/-! An integral quadratic weight selects an arbitrary finite band. -/

noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed CQC.Cover.Boxes CQC.Cover.Weyl.Square
structure Weights where
  a : ℤ
  b : ℤ
  c : ℤ

def Weights.small (q : Weights) : Prop :=
  light q.a ∧ light q.b ∧ light q.c ∧ light (2*q.c)

def Weights.fits (q : Weights) : Limit → Prop
  | .unbounded => False
  | .interval l h => (q.c:ℝ) ≤ 0 ∧ (q.a:ℝ) = q.c*l*h ∧ (q.b:ℝ) = -q.c*(h+l)

namespace Direction
variable (s : Direction) (q : Weights)

def factor (w : Coeffs) : ℂ :=
  q.a + q.b * (∑ i, s.scalar w i) + q.c * (∑ i, ∑ j, s.scalar w i * s.scalar w j)

theorem factor_pos {L R : Limit} (hf : q.fits (s.bound L R)) {w : Coeffs}
    (hw : LegalCoefficients L R w) :
    ∃ y : ℝ, 0 ≤ y ∧ s.factor q (lift w) = (y:ℂ) := by
  have h := s.allowed hw
  cases he : s.bound L R with
  | unbounded => rw [he] at hf; exact False.elim hf
  | interval l r =>
    rw [he] at h hf
    obtain ⟨hc,ha,hb⟩ := hf
    obtain ⟨y,hy,hy'⟩ := inside.localize (show inside l r (s.score w) from h)
    refine ⟨-(q.c:ℝ)*y,mul_nonneg (neg_nonneg.mpr hc) hy,?_⟩
    have ha' := congrArg Complex.ofReal ha
    have hb' := congrArg Complex.ofReal hb
    push_cast at ha' hb'
    simp only [factor,scalar_lift,← mul_sum,← sum_mul,Complex.ofReal_mul,← hy',localizer]
    push_cast
    rw [ha',hb']
    ring

theorem spectral_factor (a b : List Atom) (v : Coeffs) :
    common a b v * s.factor q v =
      q.a*common a b v +
      q.b * (∑ i, common a b v * s.scalar v i) +
      q.c * (∑ i, ∑ j, common a b v * (s.scalar v i * s.scalar v j)) := by
  simp only [factor,← mul_sum]
  ring

theorem averaged_factor (a b : List Atom) (w : Coeffs) :
    let d := s.sector a-s.sector b
    orbitSum (fun v => common a b v * s.factor q v) w =
      q.a*orbitSum (common a b) w + q.b*s.single a b w d +
      q.c*s.double a b w (-d) (-d) + ((2*q.c:ℤ):ℂ)*s.double a b w (1-d) (-1-d) := by
  have h1 : orbitSum (fun v => ∑ i, common a b v * s.scalar v i) w =
      ∑ i, s.single a b w i :=
    orbit_sum (fun i v => common a b v * s.scalar v i) w
  have h2 : orbitSum (fun v => ∑ i, ∑ j, common a b v * (s.scalar v i * s.scalar v j)) w =
      ∑ i, ∑ j, s.double a b w i j := by
    rw [orbit_sum (fun i v => ∑ j, common a b v * (s.scalar v i * s.scalar v j))]
    exact sum_congr rfl (fun i _ =>
      orbit_sum (fun j v => common a b v * (s.scalar v i * s.scalar v j)) w)
  simp only [spectral_factor,orbit_add,orbit_mul,h1,h2,only_single,only_double,Int.cast_mul,
    Int.cast_ofNat]
  ring

variable {a b : List Atom}

theorem plus_formula (w : Coeffs) (ha : a.length ≤ 6) (hb : b.length ≤ 6)
    (t : B → List Atom) (hs : ∀ i, (t i).length ≤ 2) :
    capUnits.functional w (s.plusLabel a b t) =
      orbitSum (fun v => common a b v * capUnits.monomial v (t (s.sector a-s.sector b))) w := by
  rw [plusLabel,pairLabel,← key_append,← key_append]
  have h : (item a b ++ t (s.sector a-s.sector b)).length ≤ 15 := by
    simp only [item,List.length_map,List.length_append]
    have := hs (s.sector a-s.sector b)
    omega
  change capUnits.functional w (key (item a b ++ t (s.sector a-s.sector b))) = _
  unfold Units.functional
  apply congrArg (fun g => orbitSum g w)
  funext v
  rw [capUnits.read_key v h,capUnits.mul_monomial]
  rfl

theorem residue_formula (w : Coeffs) (ha : a.length ≤ 6) (hb : b.length ≤ 6) :
    q.a*capUnits.functional w (pairLabel a b) +
      q.b*capUnits.functional w (s.plusLabel a b s.loc1) +
      q.c*capUnits.functional w (s.plusLabel a b s.loc2) +
      ((2*q.c:ℤ):ℂ)*capUnits.functional w (s.plusLabel a b s.loc3) =
    orbitSum (fun v => common a b v * s.factor q v) w := by
  rw [averaged_factor,first_formula w ha hb,s.plus_formula w ha hb s.loc1 (fun _ => by simp [loc1]),
    s.plus_formula w ha hb s.loc2 (fun _ => by simp [loc2]),
    s.plus_formula w ha hb s.loc3 (fun _ => by simp [loc3])]
  simp only [loc1,loc2,loc3,Units.monomial,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,single,double,scalar]

end Direction

end CQC.Cover.Weyl.Rectangle
end

/-! Combining the four packed layers of each locally weighted Gram proof. -/

noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed CQC.Cover.Boxes CQC.Cover.Weyl.Square
namespace Direction
variable (s : Direction) (q : Weights)

theorem select_entry (z : Words) (i j : Fin z.length) :
    s.additions z select i j.castSucc =
      if s.sector (z.get i) = s.sector (z.get j) then 1 else 0 := by
  rw [additions,extendLabel,Fin.snoc_castSucc,supplement,select_value]
  simp only [sub_eq_zero]

theorem ignore_cross {a b : List Atom} (w : Coeffs) (ha : a.length ≤ 6) (hb : b.length ≤ 6)
    (hne : s.sector a ≠ s.sector b) :
    capUnits.functional w (pairLabel a b) = 0 := by
  rw [first_formula w ha hb]
  have h : s.sector [] ≠ s.sector a - s.sector b := by
    have e : s.sector [] = 0 := by cases s <;> rfl
    rw [e]
    exact Ne.symm (sub_ne_zero.mpr hne)
  have e := s.vanish w a b [] h
  simpa only [Units.monomial,List.map_nil,List.prod_nil,mul_one,common] using e

def gated (z : Words) (x : ℕ) := (ordinary z x q.a).keep (s.bandTable z select)

def localForm (z : Words) (x : ℕ) :=
  (((s.gated q z x).merge (s.marked s.loc1 z x q.b)).merge
    (s.marked s.loc2 z x q.c)).merge (s.marked s.loc3 z x (2*q.c))

theorem gated_eval (w : Coeffs) (hq : q.small) {z : Words} (hz : brief z = true)
    {x : ℕ} (h : reduceOK z.length x = true) :
    (s.gated q z x).eval (capUnits.functional w) =
      (q.a:ℂ)*∑ i, ∑ j, (reduced z.length x i j:ℂ) *
        capUnits.functional w (pairLabel (z.get i) (z.get j)) := by
  simp only [brief,List.all_eq_true,decide_eq_true_eq] at hz
  have ht (i : Fin z.length) : (z.get i).length ≤ 6 := hz _ (List.get_mem _ _)
  have ha (i : Fin z.length) : leftCode (z.get i) < 2^63 :=
    (key_digits (t := (z.get i).map Atom.negate)
      (by rw [List.length_map];exact (ht i).trans (by decide))).1.trans_le (by decide +kernel)
  have hb (i : Fin z.length) : key (z.get i) < 2^63 :=
    (key_digits ((ht i).trans (by decide))).1.trans_le (by decide +kernel)
  have hs (i : Fin z.length) (j : Fin (z.length+1)) :
      s.additions z select i j = 0 ∨ s.additions z select i j = 1 := by
    cases j using Fin.lastCases with
    | last => simp [additions,extendLabel]
    | cast j' => rw [select_entry];split <;> simp
  have hv (i j : Fin z.length) (he : s.additions z select i j.castSucc ≠ 1) :
      capUnits.functional w (pairLabel (z.get i) (z.get j)) = 0 := by
    apply s.ignore_cross w (ht i) (ht j)
    intro hx
    exact he ((s.select_entry z i j).trans (if_pos hx))
  exact keep_matrix h hq.1 _ _ (map_code _ z leftCode) (map_code _ z key) ha hb
    (capUnits.functional w) _ (s.bandTable_eq z select) hs hv

def resultEntry (a b : List Atom) (v : Coeffs) :=
  common a b v * s.factor q v

def expression (z : Words) (x : ℕ) (v : Coeffs) :=
  ∑ i, ∑ j, (reduced z.length x i j:ℂ) * s.resultEntry q (z.get i) (z.get j) v

theorem local_eval (w : Coeffs) (hq : q.small) {z : Words} (hz : brief z = true)
    {x : ℕ} (h : reduceOK z.length x = true) :
    (s.localForm q z x).eval (capUnits.functional w) = orbitSum (s.expression q z x) w := by
  have e1 := s.marked_eval (t := s.loc1) hz (fun _ => by simp [loc1]) h
    hq.2.1 (capUnits.functional w)
  have e2 := s.marked_eval (t := s.loc2) hz (fun _ => by simp [loc2]) h
    hq.2.2.1 (capUnits.functional w)
  have e3 := s.marked_eval (t := s.loc3) hz (fun _ => by simp [loc3]) h
    hq.2.2.2 (capUnits.functional w)
  have g := s.gated_eval q w hq hz h
  simp only [brief,List.all_eq_true,decide_eq_true_eq] at hz
  have ht (i : Fin z.length) : (z.get i).length ≤ 6 := hz _ (List.get_mem _ _)
  simp only [localForm,Batch.eval_merge,e1,e2,e3,g,mul_sum,← sum_add_distrib]
  unfold expression
  rw [orbit_sum (fun i v => ∑ j, (reduced z.length x i j:ℂ) *
    s.resultEntry q (z.get i) (z.get j) v)]
  apply sum_congr rfl
  intro i _
  rw [orbit_sum (fun j v => (reduced z.length x i j:ℂ) *
    s.resultEntry q (z.get i) (z.get j) v)]
  apply sum_congr rfl
  intro j _
  rw [orbit_mul]
  unfold resultEntry
  linear_combination (reduced z.length x i j:ℂ) * s.residue_formula q w (ht i) (ht j)

theorem expression_nonneg {L R : Limit} (hf : q.fits (s.bound L R))
    {z : Words} {x : ℕ} (h : reduceOK z.length x = true)
    (p : ∀ y, 0 ≤ value (decoded z.length x) y)
    {v : Coeffs} (hv : LegalCoefficients L R v) :
    0 ≤ (s.expression q z x (lift v)).re := by
  have hp := reduced_positive h p (fun i => capUnits.monomial (lift v) (z.get i))
  rw [value_complex] at hp
  obtain ⟨r,hr,e⟩ := s.factor_pos q hf hv
  have he : s.expression q z x (lift v) =
      (∑ i, ∑ j, (reduced z.length x i j:ℂ) *
        (conj (capUnits.monomial (lift v) (z.get i)) * capUnits.monomial (lift v) (z.get j))) *
      (r:ℂ) := by
    simp only [expression,resultEntry,common,item,Units.mul_monomial,
      Units.star_monomial capUnits (lift_star hv.centered.1),sum_mul,mul_assoc,e]
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg hp hr

theorem signed {L R : Limit} (hf : q.fits (s.bound L R)) (hq : q.small)
    {z : Words} (hz : brief z = true) {x : ℕ}
    (h : reduceOK z.length x = true) (p : ∀ y, 0 ≤ value (decoded z.length x) y)
    {r : Batch} {plan : Plan} (he : plan.proves (s.localForm q z x) r 0 = true) :
    Negative L R r := by
  intro w hw
  have e := trace_transfer (u := capUnits) he (lift w)
  have goal : 0 ≤ ((s.localForm q z x).eval (capUnits.functional (lift w))).re := by
    rw [local_eval s q _ hq hz h,orbit_lift]
    simp only [orbitSum,Complex.re_sum]
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
      sum_nonneg (fun _ _ => s.expression_nonneg q hf h p (hw.move _ _))))
  linarith only [e,goal]

end Direction

end CQC.Cover.Weyl.Rectangle
end
