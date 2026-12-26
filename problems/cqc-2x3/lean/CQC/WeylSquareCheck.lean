import CQC.WeylSquare

/-! A separate normalized trace of either score is available in the mixed skew terms. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open Letter

def one (u : Coeffs) (t : List Atom) := capUnits.monomial (lift u) t

theorem one_atom (w : Coeffs) (a : Atom) : capUnits.atAtom (lift w) a =
    match a with
    | .p i => w.p i
    | .f j => w.f j
    | .g j => w.g j := by
  cases a <;> simp [capUnits,lift,Units.atAtom] <;> ring

def gPair (j : B) : List Atom := [.g j,.g (-j)]

def additionsList (a : Letter) : MultisetTerms :=
  match a with
  | T => pairedList false
  | U => pairedList true
  | V => modes.flatMap (fun i => trits.map (fun j => (pPair i ++ gPair j,(1:ℤ))))

def aux (a : Letter) (w : Coeffs) : ℂ :=
  match a with
  | T => 1
  | U => ent w [U,U]
  | V => ent w [V,V]

theorem gg_eval (w : Coeffs) : ent w [V,V] = ∑ i, w.g i*w.g (-i) := by
  have h0 (i j : B) : ((0,j) : Index) = -(0,i) ↔ j = -i := by simp
  have h : w.value [V,V] = 2 * ∑ i, w.g i*w.g (-i) := by
    change (∑ i : B, w.g i * ∑ j : B, w.g j * ((doubleCos [(0,i),(0,j)]:ℤ):ℂ)) = _
    simp only [pair_cos,h0,Int.cast_ite,Int.cast_ofNat,Int.cast_zero,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,if_true,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [ent,h]
  ring

theorem extra_t (w : Coeffs) :
    ∑ i, one w (pPair i) = ent w [T,T] := by
  simp only [pPair,one,Units.monomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    one_atom,mul_one,ent,w.tt]
  ring

theorem extra_u (w : Coeffs) :
    ∑ i, one w (fPair i) = ent w [U,U] := by
  simp only [fPair,one,Units.monomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    one_atom,mul_one,ent,w.uu]
  ring

theorem extra_v (w : Coeffs) :
    ∑ i, one w (gPair i) = ent w [V,V] := by
  simp only [gPair,one,Units.monomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    one_atom,mul_one,gg_eval]

theorem extension_eval (w : Coeffs) (a : Letter) :
    evaluateTerms capUnits (lift w) (additionsList a) = ent w [T,T]*aux a w := by
  have h (t : List Atom) : capUnits.monomial (lift w) t = one w t := rfl
  have g (s t : List Atom) : one w (s++t) = one w s * one w t :=
    capUnits.mul_monomial (lift w) _ _
  cases a <;> simp only [additionsList,pairedList,aux,evaluateTerms,Bool.false_eq_true,if_false,
    if_true,sum_bind,List.map_map,Function.comp_def,Int.cast_one,one_mul,h,g,
    List.sum_map_mul_left,sum_modes,sum_trits,← sum_mul,extra_t,extra_u,extra_v,mul_one]

structure TraceRow where
  tail : List Letter
  extra : Letter
  factor : ℤ

def TraceRow.repr (r : TraceRow) := rectangle (traceTerms r.tail r.factor) (additionsList r.extra)
def TraceRow.ok (r : TraceRow) := feasible (traceTerms r.tail r.factor) (additionsList r.extra)
def TraceRow.cost (r : TraceRow) (w : Coeffs) :=
  (r.factor:ℂ) * w.value (T::r.tail) * (ent w [T,T] * aux r.extra w)

theorem TraceRow.eval {r : TraceRow} (h : r.ok = true) (w : Coeffs) :
    r.repr.eval (capUnits.functional (lift w)) = orbitSum r.cost w := by
  rw [TraceRow.repr,rectangle_value capUnits (lift w) h,orbit_lift]
  apply orbit_congr
  intro v
  rw [scaled_trace,extension_eval]
  rfl

end CQC.Cover.Weyl.Square
end

/-! The matrix and centering conditions used by each of the ten checks. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open Letter

def Minus (p : Batch) :=
  ∀ w, Centered w → (p.eval (capUnits.functional (lift w))).re ≤ 0

theorem Minus.join {p r : Batch} (hp : Minus p) (hr : Minus r) : Minus (p.merge r) := by
  intro w hw
  rw [Batch.eval_merge,Complex.add_re]
  exact add_nonpos (hp w hw) (hr w hw)

theorem Minus.empty : Minus (.void 0) := by
  intro w _
  rw [void_eval,Complex.zero_re]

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

theorem center_sign {s : MultisetTerms} {b : Letter} {r : Batch} {q : Plan}
    (hb : b = U ∨ b = V) (h : zeroCheck s b r q = true) : Minus r := by
  simp only [zeroCheck,Bool.and_eq_true] at h
  intro w hw
  have e := trace_transfer (u := capUnits) h.2 (lift w)
  have goal : 0 ≤ ((vanishing s b).eval (capUnits.functional (lift w))).re := by
    rw [vanishing,rectangle_value capUnits (lift w) h.1,orbit_lift]
    apply orbit_pos _ hw
    intro v hv
    have hc : v.value [T,T,b] = 0 := by
      rcases hb with h1|h2
      · rw [h1,hv.2.1]
      · rw [h2,hv.2.2]
    simp only [scaled_trace,hc,mul_zero,Complex.zero_re,le_refl]
  linarith only [e,goal]

def pieces : List TraceRow → Batch
  | [] => .void 0
  | p::t => p.repr.merge (pieces t)

def total : List TraceRow → Coeffs → ℂ
  | [], _ => 0
  | p::t, v => p.cost v + total t v

def checkRows (l : List TraceRow) (r : Batch) (q : Plan) :=
  l.all TraceRow.ok && q.proves (pieces l) r 0

def Encoded (l : List TraceRow) (r : Batch) :=
  ∀ w, r.eval (capUnits.functional (lift w)) = -orbitSum (total l) w

theorem batch_eval (w : Coeffs) {l : List TraceRow} (h : l.all TraceRow.ok = true) :
    (pieces l).eval (capUnits.functional (lift w)) = orbitSum (total l) w := by
  induction l with
  | nil => simp [pieces,void_eval,orbitSum,total]
  | cons p l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [pieces,Batch.eval_merge,TraceRow.eval h.1,ih h.2,← orbit_add]
    rfl

theorem encode {l : List TraceRow} {r : Batch} {q : Plan} (h : checkRows l r q = true) :
    Encoded l r := by
  intro w
  simp only [checkRows,Bool.and_eq_true] at h
  have e := Plan.agreement h.2 (capUnits.respects (lift w))
  rw [batch_eval w h.1] at e
  exact eq_neg_of_add_eq_zero_right e

theorem total_append (a b : List TraceRow) (v : Coeffs) :
    total (a++b) v = total a v + total b v := by
  induction a with
  | nil => simp [total]
  | cons p a ih => rw [List.cons_append,total,ih,total,add_assoc]

theorem Encoded.join {l m : List TraceRow} {p q : Batch} (hl : Encoded l p) (hm : Encoded m q) :
    Encoded (l++m) (p.merge q) := by
  intro w
  rw [Batch.eval_merge,hl w,hm w,← neg_add,← orbit_add]
  congr 1
  exact orbit_congr w (fun v => (total_append _ _ _).symm)

theorem Encoded.empty : Encoded [] (.void 0) := by
  intro w
  rw [void_eval]
  simp [orbitSum,total]

end CQC.Cover.Weyl.Square
end

/-! Combining the checked summaries at an ordered pair of parameter vertices. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open Letter

theorem oriented_same {v w : Coeffs} (h : ∀ t, v.value t = w.value t)
    (a b : Expr) (l g : ℝ) : oriented v a b l g = oriented w a b l g := by
  have he : ent v = ent w := funext (fun t => by rw [ent,ent,h t])
  have hd : direct v = direct w := by unfold direct;rw [he]
  have hh : through v = through w := by unfold through;rw [he]
  have hp : paired v = paired w := by unfold paired;rw [hd,hh]
  simp only [oriented,simpson,reading,symmetric,hd,hp]

theorem target_same {v w : Coeffs} (h : ∀ t, v.value t = w.value t)
    (i j : Fin 4) : target i j v = target i j w := by
  simp only [target,oriented_same h,correction,skewTerm,direct,through,ent,h]

theorem target_sum (i j : Fin 4) (w : Coeffs) :
    orbitSum (target i j) w = 36*target i j w := by
  have he (s : Signs) (u : Index) :
      target i j ((s.act w).rotate u) = target i j w :=
    target_same (fun t => (Coeffs.rotate_value _ u t).trans (s.act_value w t)) i j
  simp only [orbitSum,he,sum_const,card_univ,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_fin,Index,B,nsmul_eq_mul]
  norm_num
  ring

theorem verified {i j : Fin 4} {m : ℝ} (hm : 0 < m) {b r : Batch} {l : List TraceRow}
    (he : ∀ v, total l v = -(m:ℂ)*target i j v)
    (hl : Encoded l r) (hb : Minus b)
    {q : Plan} (hq : q.accepts (r.merge b) = true) : Suffices i j := by
  intro w hw
  have hx := q.balance hq (capUnits.respects (lift w))
  have hh : orbitSum (total l) w = -(m:ℂ) * orbitSum (target i j) w := by
    rw [← orbit_mul]
    exact orbit_congr _ he
  rw [Batch.eval_merge,hl w,hh,neg_mul,neg_neg,target_sum] at hx
  have ho : (36:ℂ) = ((36:ℝ):ℂ) := by norm_num
  rw [ho,← mul_assoc,← Complex.ofReal_mul] at hx
  have ha := congrArg Complex.re hx
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.zero_re] at ha
  apply nonneg_of_mul_nonneg_right _ (mul_pos hm (show (0:ℝ)<36 by norm_num))
  linarith only [ha,hb w hw]

end CQC.Cover.Weyl.Square
end
