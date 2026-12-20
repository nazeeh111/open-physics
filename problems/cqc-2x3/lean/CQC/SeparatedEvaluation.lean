import CQC.SeparatedPolynomial
import CQC.SeparatedTransfer
import CQC.SeparatedBoxes
import Mathlib.Tactic.IntervalCases

/-! Interpretation of the fourteen integer tests. -/
noncomputable section
namespace CQC.Separated
open CQC.Packing

private theorem eadd (x y : Point) (a b : F) :
    (a+b).eval x y = a.eval x y + b.eval x y := rfl
private theorem esub (x y : Point) (a b : F) :
    (a-b).eval x y = a.eval x y - b.eval x y := rfl
private theorem emul (x y : Point) (a b : F) :
    (a*b).eval x y = a.eval x y * b.eval x y := rfl
private theorem enum (x y : Point) (n : ℕ) :
    (OfNat.ofNat n : F).eval x y = (n:ℝ) := rfl
private theorem ec (x y : Point) (n : ℕ) :
    (Formula.const n).eval x y = (n:ℝ) := rfl

def readRow (x y : Point) (r : Row) : Coeff :=
  ⟨r.m.eval x y, r.p.eval x y, r.q.eval x y, r.s.eval x y⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

theorem row_eval (x y : Point) (D T₀ T U W H e E₀ f F₀ : F) :
    readRow x y (row D T₀ T U W H e E₀ f F₀) =
    intRow (D.eval x y) (T₀.eval x y) (T.eval x y) (U.eval x y)
      (W.eval x y) (H.eval x y) (e.eval x y) (E₀.eval x y) (f.eval x y) (F₀.eval x y) := by
  simp only [readRow,row,intRow,eadd,esub,emul,enum]
  rfl

private theorem reading (x y : Point) (w₀ w₁ t₀ t₁ z i u : ℕ)
    (hz : z ≤ 8) (hi : i ≤ 2) (hu : u ≤ 1) :
    (form w₀ w₁ t₀ t₁ z i u).eval x y =
    intForm (50*(x.w+y.w)) (w₀*x.w+w₁*y.w)
      (500*(x.e+y.e)) (93*y.e) (500*(x.f+y.f)) (93*y.f)
      (80*(x.t+y.t)) (t₀*x.t+t₁*y.t) z i u := by
  have g (D T₀ T U W H e E₀ f F₀ : F) :
      let r := row D T₀ T U W H e E₀ f F₀
      let R := intRow (D.eval x y) (T₀.eval x y) (T.eval x y) (U.eval x y)
        (W.eval x y) (H.eval x y) (e.eval x y) (E₀.eval x y) (f.eval x y) (F₀.eval x y)
      r.m.eval x y = R.m ∧ r.p.eval x y = R.p ∧ r.q.eval x y = R.q ∧ r.s.eval x y = R.s := by
    have a := row_eval x y D T₀ T U W H e E₀ f F₀
    exact ⟨congrArg Coeff.m a, congrArg Coeff.p a, congrArg Coeff.q a, congrArg Coeff.s a⟩
  have h₁ D T₀ T U W H e E₀ f F₀ := (g D T₀ T U W H e E₀ f F₀).1
  have h₂ D T₀ T U W H e E₀ f F₀ := (g D T₀ T U W H e E₀ f F₀).2.1
  have h₃ D T₀ T U W H e E₀ f F₀ := (g D T₀ T U W H e E₀ f F₀).2.2.1
  have h₄ D T₀ T U W H e E₀ f F₀ := (g D T₀ T U W H e E₀ f F₀).2.2.2
  have atom (a b : Vec) : (Formula.atom a b).eval x y = values x y (a,b) := rfl
  simp only [form,intForm,intFinish,eadd,esub,emul,enum,ec,h₁,h₂,h₃,h₄,atom,
    values,power,zero,pow_zero,pow_one,mul_one,one_mul,intH]
  push_cast [Nat.cast_sub hz, Nat.cast_sub hi, Nat.cast_sub hu]
  rfl

private theorem coordinate {a b c : ℝ} (hab : a < b) (hl : a ≤ c) (hu : c ≤ b) :
    ∃ l r : ℝ, 0 ≤ l ∧ 0 ≤ r ∧ l+r = 1 ∧ a*l+b*r = c := by
  have h := sub_pos.mpr hab
  refine ⟨(b-c)/(b-a),(c-a)/(b-a),div_nonneg (sub_nonneg.mpr hu) h.le,
    div_nonneg (sub_nonneg.mpr hl) h.le,?_,?_⟩ <;> field_simp
  ring

theorem on_box {w₀ w₁ t₀ t₁ z i u : ℕ}
    (cert : (form w₀ w₁ t₀ t₁ z i u).pass = true)
    (hw : w₀ < w₁) (ht : t₀ < t₁) (hz : z ≤ 8) (hi : i ≤ 2) (hu : u ≤ 1)
    {w e f t : ℝ} (wl : (w₀:ℝ) ≤ 50*w) (wh : 50*w ≤ w₁)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap)
    (tl : (t₀:ℝ) ≤ 80*t) (th : 80*t ≤ t₁) :
    0 ≤ bound w e f t (z/8) i u := by
  unfold cap at eh fh
  obtain ⟨a,b,ha,hb,ab,w'⟩ := coordinate (by exact_mod_cast hw) wl wh
  obtain ⟨c,d,hc,hd,cd,e'⟩ := coordinate (show (0:ℝ)<93 by norm_num)
      (show 0≤500*e by linarith) (by linarith)
  obtain ⟨p,q,hp,hq,pq,f'⟩ := coordinate (show (0:ℝ)<93 by norm_num)
      (show 0≤500*f by linarith) (by linarith)
  obtain ⟨r,s,hr,hs,rs,t'⟩ := coordinate (by exact_mod_cast ht) tl th
  let x : Point := ⟨a,c,p,r⟩
  let y : Point := ⟨b,d,q,s⟩
  have h := sign_of_pass cert x y ⟨ha,hc,hp,hr⟩ ⟨hb,hd,hq,hs⟩
  rw [reading _ _ _ _ _ _ _ _ _ hz hi hu] at h
  simp only [zero_mul,zero_add] at e' f'
  simp only [x,y,ab,cd,pq,rs,w',e',f',t',mul_one,intForm_eq] at h
  exact nonneg_of_mul_nonneg_right h denEnd_pos

end CQC.Separated
