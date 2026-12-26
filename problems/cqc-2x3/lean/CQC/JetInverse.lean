import CQC.JetDivide

/-! A reciprocal from the exact degree-two identity. The branch
condition on the residual range is also a certificate of a nonzero
denominator at the evaluation point. -/
namespace CQC.Cover.Grid.J

def variation (p : J) := (p-point p.poly.a).divide (I.point p.poly.a)
def SafePos (p : J) : Bool :=
  decide (0 < p.poly.a ∧ -unit < p.variation.range.lo)
def Safe (p : J) : Bool := if p.poly.a < 0 then (-p).SafePos else p.SafePos
def inversePos (p : J) : J :=
  let v := p.variation
  let h := v.range
  let r := integer 1-v+v*v
  (r.attach (-(h*h*h/(I.point unit+h)))).divide (I.point p.poly.a)
def inverse (p : J) : J := if p.poly.a < 0 then -(-p).inversePos else p.inversePos
instance : Div J := ⟨fun p q => p*q.inverse⟩

noncomputable section

theorem reciprocal (x a : ℝ) (ha : 0 < a)
    (h : 0 < 1+(x-a)/a) :
    let v := (x-a)/a
    (1-v+v*v-v*v*v/(1+v))/a = x⁻¹ := by
  dsimp only
  have he : 1+(x-a)/a=x/a := by field_simp
  rw [he] at h
  have hx : 0 < x := by simpa using (lt_div_iff₀ ha).mp h
  rw [he]
  field_simp
  ring

variable {p q : J} {x y : ℝ} {w : Point}

theorem Has.inversePos (h : p.Has w x) (hw : w.Inside) (hc : p.SafePos = true) :
    0 < x ∧ p.inversePos.Has w x⁻¹ := by
  rw [SafePos,decide_eq_true_eq] at hc
  have ha := val_pos hc.1
  have hp := exact_point p.poly.a w
  have hv : p.variation.Has w ((x-val p.poly.a)/val p.poly.a) :=
    (h.sub hp).divide (I.exact_point _) hc.1 hw
  have hr := hv.range hw
  have h₀ := I.has_one.add hr
  have h₁ : 0 < (I.point unit+p.variation.range).lo := by
    change 0 < unit+p.variation.range.lo
    linarith only [hc.2]
  have h₂ := (val_pos h₁).trans_le h₀.1
  have hx := mul_pos ha h₂
  rw [mul_add,mul_one,mul_div_cancel₀ _ ha.ne'] at hx
  have ho : (integer 1).Has w 1 := by simpa using integer_ok w 1
  have he := ((ho.sub hv).add (hv.mul hw hv)).attach_sub (((hr.mul hr).mul hr).div h₀ h₁)
  have hj := he.divide (I.exact_point p.poly.a) hc.1 hw
  rw [reciprocal x (val p.poly.a) ha h₂] at hj
  exact ⟨by linarith only [hx],hj⟩

theorem Has.inverse (h : p.Has w x) (hw : w.Inside) (hc : p.Safe = true) :
    x ≠ 0 ∧ p.inverse.Has w x⁻¹ := by
  rw [Safe] at hc
  rw [J.inverse]
  split
  next ha =>
    rw [if_pos ha] at hc
    obtain ⟨hx,he⟩ := h.neg.inversePos hw hc
    have hi := he.neg
    rw [inv_neg,neg_neg] at hi
    exact ⟨ne_of_lt (by linarith only [hx]),hi⟩
  next ha =>
    rw [if_neg ha] at hc
    obtain ⟨hx,he⟩ := h.inversePos hw hc
    exact ⟨hx.ne',he⟩

theorem Has.div (h : p.Has w x) (k : q.Has w y) (hw : w.Inside) (hc : q.Safe = true) :
    (p/q).Has w (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul hw (k.inverse hw hc).2

end
end CQC.Cover.Grid.J
